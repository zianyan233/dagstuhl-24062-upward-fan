# An acyclic fan that is not upward 1-planar

[Zenodo DOI](https://doi.org/10.5281/zenodo.25741050)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Dagstuhl 24062, §4.6.2, Question 1](https://doi.org/10.4230/DagRep.14.2.71). A six-block acyclic fan forces upward local crossing number at least two, matching the known upper bound. The continuous sweep obstruction is formalized; the drawing-to-sweep reduction and graph construction are on paper.

[Dagstuhl 24062，§4.6.2 第 1 问](https://doi.org/10.4230/DagRep.14.2.71)。构造向上局部交叉数恰为二的无环定向扇图，达到已知上界。连续扫线障碍已形式化；图构造和从绘图抽取扫线数据在纸面完成。

## Verification

Lean 4.36.0 with the existing local Mathlib, one module and 15 standard-axiom checks. Fan.noSweep rules out continuous traces with per-edge partner tags and global wire mates for the specified pattern. The graph, its orientation, the geometric normalization and extraction, and the literature upper bound are not formalized. Cached Tectonic compiled five pages.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Angelini et al., Dagstuhl Seminar 24062, Dagstuhl Reports 14(2), §4.6.2, Question 1, p. 93](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume14/issue02/24062/DagRep.14.2.71/DagRep.14.2.71.pdf#page=23)
- [Angelini et al., The Price of Upwardness, DMTCS 27(3) #5 (2025), Theorem 4 and concluding question 1](https://doi.org/10.46298/dmtcs.15222)
- [Pupyrev, OOPS, JGAA 30(2) (2026), Problem 3, p. 193](https://jgaa.info/index.php/jgaa/article/download/3114/3041#page=19)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
