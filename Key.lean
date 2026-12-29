import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/- A sweep certificate for the directed fan. All curves are extended
   constantly beyond their relevant intervals; no polygonal assumption. -/
namespace Fan
abbrev Curve := C(ℝ, ℝ)
abbrev Idx := ℕ × ℕ

def Apart (p q : Curve) (a b : ℝ) :=
  ∀ t, a ≤ t → t ≤ b → p t ≠ q t

theorem stays {p q : Curve} {a b : ℝ} (ab : a ≤ b) (h : p a < q a)
    (d : Apart p q a b) : p b < q b := by
  by_contra! bad
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc ab
    (p.continuous.sub q.continuous).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p a - q a) (p b - q b) from
      ⟨sub_nonpos.mpr h.le, sub_nonneg.mpr bad⟩)
  exact d t ht.1 ht.2 (sub_eq_zero.mp eq)

theorem Apart.rev {p q : Curve} {a b : ℝ} (d : Apart p q a b) :
    Apart q p a b := fun t u v => (d t u v).symm

structure Wire where
  e : Curve
  s : Curve
  h : ℝ
  pos : 0 < h
  root : s 0 = 0
  join : e h = s h

def Clear (w : Wire) (p q : Curve) (t : ℝ) :=
  ∀ y, 0 ≤ y → y ≤ w.h → y ≤ t →
    w.e y ≠ p y ∧ w.e y ≠ q y ∧ w.s y ≠ p y ∧ w.s y ≠ q y

-- One of the two strands starts inside, the other starts outside.
theorem trap (u v l r : Curve) {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t)
    (join : u h = v h) (tip : l t = r t)
    (inL : l 0 < u 0) (inR : u 0 < r 0) (outV : v 0 < l 0 ∨ r 0 < v 0)
    (free : ∀ y, 0 ≤ y → y ≤ h → y ≤ t →
      u y ≠ l y ∧ u y ≠ r y ∧ v y ≠ l y ∧ v y ≠ r y) : False := by
  have low := stays (le_min hh ht) inL (fun y a b =>
    (free y a (le_min_iff.mp b).1 (le_min_iff.mp b).2).1.symm)
  have high := stays (le_min hh ht) inR (fun y a b =>
    (free y a (le_min_iff.mp b).1 (le_min_iff.mp b).2).2.1)
  rcases le_total t h with z | z
  · rw [min_eq_right z] at low high
    exact (lt_trans low high).ne tip
  · rw [min_eq_left z, join] at low high
    rcases outV with x | x
    · exact (stays hh x (fun y a b => (free y a b (b.trans z)).2.2.1)).not_ge low.le
    · exact (stays hh x (fun y a b => (free y a b (b.trans z)).2.2.2.symm)).not_ge high.le

structure Scene where
  live : Finset Idx
  side : Idx → Bool
  rank : Idx → ℕ
  mate : Idx → Idx
  inj : ∀ i ∈ live, ∀ j ∈ live, side i = side j → rank i = rank j → i = j
  dense : ∀ j ∈ live, ∀ k < rank j, ∃ i ∈ live, side i = side j ∧ rank i = k

-- An edge can meet at most one partner. Only the following
-- distinctions between possible partners are needed.
inductive Tag where
  | wire (i : Idx)
  | firstSpoke | secondSpoke | middle | mutual | unused

def Tag.index : Tag → Idx
  | .wire i => i
  | _ => (0,0)

-- One run viewed with its near wire n on the positive side.
-- L follows n then the two rim edges; R is f. P,Q are the first
-- two spokes. The budget clauses are local consequences of one
-- crossing per edge, before any order constraints have been derived.
structure Run (S : Scene) (n f : Idx) where
  distinct : n ≠ f
  hn : n ∈ S.live
  hf : f ∈ S.live
  w : Idx → Wire
  pos : ∀ i ∈ S.live, S.side i = S.side n → 0 < (w i).e 0
  neg : ∀ i ∈ S.live, S.side i ≠ S.side n → (w i).e 0 < 0
  ord : ∀ i ∈ S.live, ∀ j ∈ S.live, S.side i = S.side j →
    S.rank i < S.rank j →
    if S.side i = S.side n then (w i).e 0 < (w j).e 0 else (w j).e 0 < (w i).e 0
  L : Curve
  R : Curve
  P : Curve
  Q : Curve
  a : ℝ
  b : ℝ
  t : ℝ
  ha : 0 < a
  ab : a < b
  bt : b < t
  l0 : L 0 = (w n).e 0
  r0 : R 0 = (w f).e 0
  tip : L t = R t
  p0 : P 0 = 0
  q0 : Q 0 = 0
  pa : P a = L a
  qb : Q b = L b
  nearTag : Tag
  midTag : Tag
  lastTag : Tag
  farTag : Tag
  hP : ∀ y, 0 ≤ y → y ≤ a → P y = R y → farTag = .firstSpoke
  hQ : ∀ y, 0 ≤ y → y ≤ b → Q y = R y → farTag = .secondSpoke
  hM : ∀ y, a ≤ y → y ≤ b → L y = R y → farTag = .middle
  hN : ∀ y, 0 ≤ y → y ≤ a → L y = R y →
    nearTag = .mutual ∧ farTag = .mutual ∧ S.mate n = f ∧ S.mate f = n
  other : ∀ i ∈ S.live, i ≠ n → i ≠ f → ∀ y, 0 ≤ y → y ≤ (w i).h → y ≤ t →
    (((w i).e y = R y ∨ (w i).s y = R y) → farTag = .wire i) ∧
    (((w i).e y = L y ∨ (w i).s y = L y) →
      (y ≤ a → nearTag = .wire i) ∧ (a ≤ y → y ≤ b → midTag = .wire i) ∧
      (b ≤ y → lastTag = .wire i))

namespace Run
variable {S : Scene} {n f : Idx} (D : Run S n f)

def cost : Finset Idx :=
  {D.nearTag.index, D.midTag.index, D.lastTag.index, D.farTag.index}

theorem budget : D.cost.card ≤ 4 := by
  unfold cost
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)))))

theorem spare : Apart D.P D.R 0 D.a ∨ (Apart D.Q D.R 0 D.b ∧ Apart D.L D.R D.a D.b) := by
  by_cases h : D.farTag = .firstSpoke
  · right
    constructor
    · intro y a b e
      cases h.symm.trans (D.hQ y a b e)
    · intro y a b e
      cases h.symm.trans (D.hM y a b e)
  · exact .inl (fun y a b e => h (D.hP y a b e))

theorem disj (i : Idx) (hi : i ∈ S.live) (hn : i ≠ n) (hf : i ≠ f)
    (no : i ∉ D.cost) : Clear (D.w i) D.L D.R D.t := by
  intro y a b c
  obtain ⟨r,l⟩ := D.other i hi hn hf y a b c
  have nr : ¬ ((D.w i).e y = D.R y ∨ (D.w i).s y = D.R y) := by
    intro e; apply no; simp [cost, r e, Tag.index]
  have nl : ¬ ((D.w i).e y = D.L y ∨ (D.w i).s y = D.L y) := by
    intro e; apply no
    rcases le_total y D.a with u|u
    · simp [cost, (l e).1 u, Tag.index]
    rcases le_total y D.b with v|v
    · simp [cost, (l e).2.1 u v, Tag.index]
    · simp [cost, (l e).2.2 v, Tag.index]
  exact ⟨fun h => nl (.inl h),fun h => nr (.inl h),fun h => nl (.inr h),fun h => nr (.inr h)⟩

theorem paired (y : ℝ) (hy : 0 ≤ y) (ya : y ≤ D.a) (e : D.L y = D.R y) :
    S.mate n = f ∧ S.mate f = n ∧
      ∀ i ∈ S.live, i ≠ n → i ≠ f → Clear (D.w i) D.R D.L y := by
  obtain ⟨x,z,p,q⟩ := D.hN y hy ya e
  refine ⟨p,q,?_⟩
  intro i hi hn hf w a b c
  have wa := c.trans ya
  obtain ⟨r,l⟩ := D.other i hi hn hf w a b (wa.trans (D.ab.trans D.bt).le)
  have nr : ¬ ((D.w i).e w = D.R w ∨ (D.w i).s w = D.R w) := by
    intro h; cases z.symm.trans (r h)
  have nl : ¬ ((D.w i).e w = D.L w ∨ (D.w i).s w = D.L w) := by
    intro h; cases x.symm.trans ((l h).1 wa)
  exact ⟨fun h => nr (.inl h),fun h => nl (.inl h),fun h => nr (.inr h),fun h => nl (.inr h)⟩

theorem swap (same : S.side f = S.side n) (bad : S.rank f < S.rank n) :
    ∃ y, 0 ≤ y ∧ y ≤ D.a ∧ D.L y = D.R y := by
  have pr : 0 < D.R 0 := D.r0.symm ▸ D.pos f D.hf same
  have rl : D.R 0 < D.L 0 := by
    rw [D.l0, D.r0]
    simpa only [same, ↓reduceIte] using D.ord f D.hf n D.hn same bad
  by_contra! hh
  have above := stays D.ha.le rl (Apart.rev (show Apart D.L D.R 0 D.a from hh))
  rcases D.spare with h | ⟨h,k⟩
  · have a := stays D.ha.le (D.p0.symm ▸ pr : D.P 0 < D.R 0) h
    rw [D.pa] at a
    exact a.not_ge above.le
  · have b := stays (D.ha.trans D.ab).le (D.q0.symm ▸ pr : D.Q 0 < D.R 0) h
    rw [D.qb] at b
    exact b.not_ge (stays D.ab.le above k.rev).le

include D

theorem dropOne (same : S.side f = S.side n) (bad : S.rank f < S.rank n) :
    S.rank n = S.rank f + 1 ∧ S.mate n = f ∧ S.mate f = n := by
  obtain ⟨y, hy, ya, hit⟩ := D.swap same bad
  obtain ⟨mn, mf, free⟩ := D.paired y hy ya hit
  refine ⟨?_, mn, mf⟩
  by_contra ne
  obtain ⟨i, hi, si, ri⟩ := S.dense n D.hn (S.rank f + 1) (by omega)
  have q := free i hi (by rintro rfl; omega) (by rintro rfl; omega)
  have l : D.R 0 < (D.w i).e 0 := by
    rw [D.r0]
    simpa only [same, ↓reduceIte] using
      D.ord f D.hf i hi (same.trans si.symm) (by omega)
  have r : (D.w i).e 0 < D.L 0 := by
    rw [D.l0]
    simpa only [si, ↓reduceIte] using D.ord i hi n D.hn si (by omega)
  exact trap _ _ _ _ (D.w i).pos.le hy (D.w i).join hit.symm l r
    (.inl (by rw [(D.w i).root,D.r0]; exact D.pos f D.hf same)) q

theorem riseBound (same : S.side f = S.side n) : S.rank f ≤ S.rank n + 5 := by
  let I := Finset.Ico (S.rank n + 1) (S.rank f)
  have cover : I ⊆ D.cost.image S.rank := by
    intro k hk
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
    obtain ⟨i, h, si, ri⟩ := S.dense f D.hf k hi
    have eq := si.trans same
    refine Finset.mem_image.mpr ⟨i, ?_, ri⟩
    by_contra no
    have q := D.disj i h (by rintro rfl; omega) (by rintro rfl; omega) no
    have l : D.L 0 < (D.w i).e 0 := by
      rw [D.l0]
      simpa only [↓reduceIte] using D.ord n D.hn i h eq.symm (by omega)
    have r : (D.w i).e 0 < D.R 0 := by
      rw [D.r0]
      simpa only [eq, ↓reduceIte] using D.ord i h f D.hf si (by omega)
    exact trap _ _ _ _ (D.w i).pos.le (D.ha.trans (D.ab.trans D.bt)).le
      (D.w i).join D.tip l r
      (.inl (by rw [(D.w i).root,D.l0]; exact D.pos n D.hn rfl)) q
  have h := (Finset.card_le_card cover).trans (Finset.card_image_le.trans D.budget)
  unfold I at h
  rw [Nat.card_Ico] at h
  omega

theorem outside (diff : S.side f ≠ S.side n) {i : Idx} (hi : i ∈ S.live)
    (hn : i ≠ n) (hf : i ≠ f)
    (far : (S.side i = S.side n ∧ S.rank n < S.rank i) ∨
           (S.side i = S.side f ∧ S.rank f < S.rank i)) : i ∈ D.cost := by
  by_contra no
  have q := D.disj i hi hn hf no
  have l : D.R 0 < (D.w i).s 0 := by
    rw [D.r0, (D.w i).root]; exact D.neg f D.hf diff
  have r : (D.w i).s 0 < D.L 0 := by
    rw [D.l0, (D.w i).root]; exact D.pos n D.hn rfl
  apply trap (D.w i).s (D.w i).e D.R D.L (D.w i).pos.le (D.ha.trans (D.ab.trans D.bt)).le
    (D.w i).join.symm D.tip.symm l r
  · rw [D.l0,D.r0]
    rcases far with ⟨x,z⟩ | ⟨x,z⟩
    · right; simpa only [↓reduceIte] using D.ord n D.hn i hi x.symm z
    · left; simpa only [diff, ↓reduceIte] using D.ord f D.hf i hi x.symm z
  · intro y a b c
    obtain ⟨u,v,w,z⟩ := q y a b c
    exact ⟨z,w,v,u⟩
end Run

def Edge (S : Scene) (i j : Idx) := Nonempty (Run S i j)
def MonoBlock (S : Scene) (m : ℕ) :=
  ∀ n f : Idx, n.1 = m → f.1 = m → Edge S n f → S.side f = S.side n

theorem findBlock (S : Scene) : ∃ m < 6, MonoBlock S m := by
  by_contra! h
  have cases' : ∀ m : ℕ, ∃ n f : Idx, m < 6 →
      n.1 = m ∧ f.1 = m ∧ Edge S n f ∧ S.side f ≠ S.side n := by
    intro m
    by_cases a : m < 6
    · have b := h m a
      unfold MonoBlock at b
      push Not at b
      obtain ⟨n,f,u,v,e,d⟩ := b
      exact ⟨n,f,fun _ => ⟨u,v,e,d⟩⟩
    · exact ⟨(0,0),(0,0),fun l => False.elim (a l)⟩
  choose n f spec using cases'
  let x (i : ℕ) := if S.side (n i) then n i else f i
  have hx (i : ℕ) (l : i < 6) :
      (x i).1 = i ∧ x i ∈ S.live ∧ S.side (x i) = true := by
    obtain ⟨u,v,⟨e⟩,d⟩ := spec i l
    unfold x
    split
    · exact ⟨u,e.hn,by assumption⟩
    · exact ⟨v,e.hf,by cases a : S.side (n i) <;> cases b : S.side (f i) <;> simp_all⟩
  let B := Finset.range 6
  obtain ⟨m,hm,mini⟩ := B.exists_min_image (fun i => S.rank (x i))
    ⟨0,Finset.mem_range.mpr (by decide)⟩
  have lm := Finset.mem_range.mp hm
  obtain ⟨u,v,⟨D⟩,d⟩ := spec m lm
  have sub : B ⊆ insert m (D.cost.image Prod.fst) := by
    intro i hi
    rcases eq_or_ne i m with rfl | ne
    · exact Finset.mem_insert_self _ _
    obtain ⟨a,b,c⟩ := hx i (Finset.mem_range.mp hi)
    obtain ⟨g,k,l⟩ := hx m lm
    have sn : S.side (x m) = S.side (x i) := l.trans c.symm
    have small : S.rank (x m) < S.rank (x i) :=
      lt_of_le_of_ne (mini i hi) (fun r => ne
        (a.symm.trans ((congrArg Prod.fst (S.inj _ b _ k sn.symm r.symm)).trans g)))
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨x i, ?_, a⟩
    apply D.outside d b (fun r => ne (a.symm.trans ((congrArg Prod.fst r).trans u)))
      (fun r => ne (a.symm.trans ((congrArg Prod.fst r).trans v)))
    unfold x at small sn ⊢
    by_cases t : S.side (n m) = true
    · rw [ite_eq_left t] at small sn
      exact .inl ⟨sn.symm,small⟩
    · rw [ite_eq_right t] at small sn
      exact .inr ⟨sn.symm,small⟩
  have hc := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have hz : (D.cost.image Prod.fst).card ≤ 4 := Finset.card_image_le.trans D.budget
  unfold B at hc
  rw [Finset.card_range] at hc
  omega

def Local (S : Scene) (i j : Idx) := Edge S i j ∧ S.side j = S.side i

theorem gainTwo {S : Scene} {i j k : Idx} (a : Local S i j) (b : Local S j k)
    (ne : i ≠ k) : S.rank i < S.rank k := by
  obtain ⟨⟨p⟩,x⟩ := a
  obtain ⟨⟨q⟩,y⟩ := b
  have ij := p.distinct
  have jk := q.distinct
  have a' : S.rank i ≠ S.rank j := fun e => ij (S.inj _ p.hn _ p.hf x.symm e)
  have b' : S.rank j ≠ S.rank k := fun e => jk (S.inj _ q.hn _ q.hf y.symm e)
  have c' : S.rank i ≠ S.rank k := fun e => ne (S.inj _ p.hn _ q.hf (y.trans x).symm e)
  by_cases l : S.rank j < S.rank i
  · obtain ⟨s,_,t⟩ := p.dropOne x l
    by_cases r : S.rank k < S.rank j
    · exact False.elim (ne (t.symm.trans (q.dropOne y r).2.1))
    · omega
  · by_cases r : S.rank k < S.rank j
    · have g := (q.dropOne y r).1
      omega
    · omega

def stop : ℕ → ℕ
  | 0 => 0
  | k + 1 => 11 * stop k + 2
def halfLen (k : ℕ) := 5 * stop k + 1
theorem len (k : ℕ) : stop (k+1) = stop k + 2 * halfLen k := by
  rw [stop]; unfold halfLen; omega

theorem monoStop : StrictMono stop :=
  strictMono_nat_of_lt_succ (fun n => by rw [stop]; omega)

def point (m k j : ℕ) : Idx :=
  (m, if k % 2 = 0 then stop k + j else stop (k+1) - j)

def Pattern (S : Scene) (m : ℕ) :=
  ∀ k < 12, ∀ j < 2 * halfLen k, Edge S (point m k j) (point m k (j+1))

section
variable {S : Scene} {m : ℕ} (H : MonoBlock S m) (D : Pattern S m)
include H D

theorem leg (k : ℕ) (hk : k < 12) :
    let v := point m k
    S.rank (v 0) + halfLen k ≤ S.rank (v (2 * halfLen k)) ∧
    S.rank (v (2 * halfLen k)) ≤ S.rank (v 0) + 10 * halfLen k := by
  let v := point m k
  have step (i : ℕ) (hi : i < 2 * halfLen k) : Local S (v i) (v (i+1)) :=
    ⟨D k hk i hi,H _ _ rfl rfl (D k hk i hi)⟩
  have lo (j : ℕ) (hj : j ≤ halfLen k) :
      S.rank (v 0) + j ≤ S.rank (v (2*j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := ih (by omega)
      have a := len k
      have z : v (2*j) ≠ v (2*j+1+1) := by
        simp only [v,point,ne_eq,Prod.mk.injEq]
        split <;> omega
      have inc := gainTwo (step (2*j) (by omega)) (step (2*j+1) (by omega)) z
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      omega
  have up (i : ℕ) (hi : i ≤ 2 * halfLen k) :
      S.rank (v i) ≤ S.rank (v 0) + 5*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := ih (by omega)
      obtain ⟨⟨p⟩,q⟩ := step i (by omega)
      have h := p.riseBound q
      omega
  have h := up _ (le_refl _)
  rw [show 5*(2*halfLen k) = 10*halfLen k by omega] at h
  exact ⟨lo _ (le_refl _),h⟩

theorem ends (k : ℕ) (hk : k < 12) :
    let x := S.rank (m,stop k)
    let y := S.rank (m,stop (k+1))
    if k % 2 = 0 then x + halfLen k ≤ y ∧ y ≤ x + 10*halfLen k
    else y + halfLen k ≤ x ∧ x ≤ y + 10*halfLen k := by
  have z := leg H D k hk
  dsimp only [point] at z
  dsimp only
  have he := len k
  split
  · rename_i h
    simp only [h, ↓reduceIte, Nat.add_zero, ← he] at z
    exact z
  · rename_i h
    simp only [h, ↓reduceIte, Nat.sub_zero, show stop (k+1) - 2*halfLen k = stop k by omega] at z
    exact z

theorem radius (k : ℕ) (hk : k ≤ 12) :
    S.rank (m,stop k) ≤ S.rank (m,0) + 5*stop k ∧
    S.rank (m,0) ≤ S.rank (m,stop k) + 5*stop k := by
  induction k with
  | zero => simp [stop]
  | succ k ih =>
    have a := ih (by omega)
    have b := ends H D k (by omega)
    have c := len k
    dsimp only at b
    split at b <;> omega

theorem hit (i : ℕ) (hi : i < 6) :
    ∃ j, stop (2*i) < j ∧ j ≤ stop (2*i+1) ∧ (m,j) ∈ S.live ∧
      S.rank (m,0) < S.rank (m,j) ∧ S.rank (m,j) ≤ S.rank (m,0)+5 := by
  let k := 2*i
  have hk : k < 12 := by unfold k; omega
  have even : k % 2 = 0 := by unfold k; omega
  have start : S.rank (m,stop k) ≤ S.rank (m,0) := by
    cases k' : k with
    | zero => simp [stop]
    | succ p =>
      have z := ends H D p (by omega)
      have a := radius H D p (by omega)
      dsimp only at z
      rw [ite_eq_right (show ¬ p % 2 = 0 by omega)] at z
      unfold halfLen at z
      omega
  have finish : S.rank (m,0) < S.rank (m,stop (k+1)) := by
    have z := ends H D k hk
    have a := radius H D k (by omega)
    dsimp only at z
    rw [ite_eq_left even] at z
    unfold halfLen at z
    omega
  have cross (p : ℕ) (l : stop k ≤ p) (u : p ≤ stop (k+1))
      (above : S.rank (m,0) < S.rank (m,p)) :
      ∃ j, stop k ≤ j ∧ j < p ∧ S.rank (m,j) ≤ S.rank (m,0) ∧
        S.rank (m,0) < S.rank (m,j+1) := by
    induction p with
    | zero =>
      rw [show stop k = 0 by omega] at start
      omega
    | succ p ih =>
      have g : stop k ≤ p := by
        by_contra bad
        rw [show stop k = p+1 by omega] at start
        omega
      by_cases c : S.rank (m,0) < S.rank (m,p)
      · obtain ⟨j,a,b,d,e⟩ := ih g (by omega) c
        exact ⟨j,a,by omega,d,e⟩
      · exact ⟨p,g,by omega,by omega,above⟩
  obtain ⟨j,l,u,a,b⟩ := cross _ (le_of_lt (monoStop (Nat.lt_succ_self k))) (le_refl _) finish
  change j < stop (k+1) at u
  have length := len k
  have E := D k hk (j-stop k) (by omega)
  simp only [point,even, ↓reduceIte, Nat.add_sub_of_le l, ← Nat.add_assoc] at E
  obtain ⟨r⟩ := E
  have e := r.riseBound (H _ _ rfl rfl ⟨r⟩)
  exact ⟨j+1, by change stop k < _; omega, u,r.hf,b,by omega⟩
end

theorem blockSide {S : Scene} {m : ℕ} (H : MonoBlock S m) (D : Pattern S m)
    (k : ℕ) (hk : k ≤ 12) (j : ℕ) (hj : j ≤ stop k) :
    S.side (m,j) = S.side (m,0) := by
  induction k generalizing j with
  | zero =>
    rw [stop] at hj; rw [show j = 0 by omega]
  | succ k ih =>
    by_cases b : j ≤ stop k
    · exact ih (by omega) j b
    have a := ih (by omega) (stop k) (le_refl _)
    suffices z : ∀ p, stop k ≤ p → p ≤ stop (k+1) → S.side (m,p) = S.side (m,0) from
      z j (by omega) hj
    intro p hp
    induction p, hp using Nat.le_induction with
    | base => exact fun _ => a
    | succ p l rec =>
      intro u
      have h := rec (by omega)
      have len' := len k
      by_cases t : k % 2 = 0
      · have e := D k (by omega) (p-stop k) (by omega)
        simp only [point,t, ↓reduceIte, ← Nat.add_assoc, Nat.add_sub_of_le l] at e
        exact (H _ _ rfl rfl e).trans h
      · have e := D k (by omega) (stop (k+1) - (p+1)) (by omega)
        simp only [point,t, ↓reduceIte, show stop (k+1) - (stop (k+1) - (p+1)) = p+1 by omega,
          show stop (k+1) - (stop (k+1) - (p+1) + 1) = p by omega] at e
        exact (H _ _ rfl rfl e).symm.trans h

theorem noSweep (S : Scene) (allRuns : ∀ m < 6, Pattern S m) : False := by
  obtain ⟨m,l,H⟩ := findBlock S
  have D := allRuns m l
  choose! j spec using hit H D
  have sep (i k : ℕ) (hi : i < 6) (hk : k < 6) (lt : i < k) : j i < j k :=
    lt_of_le_of_lt ((spec i hi).2.1.trans (monoStop.monotone (show 2*i+1 ≤ 2*k by omega)))
      (spec k hk).1
  have side (i : ℕ) (hi : i < 6) := blockSide H D (2*i+1) (by omega) _ (spec i hi).2.1
  have card : (Finset.range 6).card ≤
      (Finset.Ico (S.rank (m,0) + 1) (S.rank (m,0) + 6)).card := by
    apply Finset.card_le_card_of_injOn (fun i => S.rank (m,j i))
    · intro i hi
      obtain ⟨_,_,_,a,b⟩ := spec i (Finset.mem_range.mp hi)
      exact Finset.mem_Ico.mpr ⟨a, by dsimp only; omega⟩
    · intro i hi k hk e
      have u := Finset.mem_range.mp hi
      have v := Finset.mem_range.mp hk
      have eq := S.inj _ (spec i u).2.2.1 _ (spec k v).2.2.1
        ((side i u).trans (side k v).symm) e
      have jk : j i = j k := congrArg Prod.snd eq
      rcases lt_trichotomy i k with a|a|a
      · exact False.elim ((sep i k u v a).ne jk)
      · exact a
      · exact False.elim ((sep k i v u a).ne jk.symm)
  rw [Finset.card_range, Nat.card_Ico] at card
  omega

#print axioms trap
#print axioms Run.budget
#print axioms Run.spare
#print axioms Run.disj
#print axioms Run.paired
#print axioms Run.swap
#print axioms Run.dropOne
#print axioms Run.riseBound
#print axioms Run.outside
#print axioms findBlock
#print axioms gainTwo
#print axioms leg
#print axioms hit
#print axioms blockSide
#print axioms noSweep
end Fan
