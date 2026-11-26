# The sharp worst-prior factor four in Brownian search with renewal resetting

A Brownian searcher starts at the origin. A target is drawn once and stays in place. After a failed attempt the searcher returns to the origin and draws a fresh, independent deadline from the same law. On the line, if the target distance has a finite second moment, the best mean search time is at most four times that moment divided by the diffusion coefficient. Smooth Lomax target distributions show that the factor four is sharp. If the clock must be fixed before the target law is specified, the worst normalized cost is infinite.

The note also treats absorbing spheres in dimensions two and higher. The one-dimensional conjugate-law theorem and its prior public proofs are credited in the manuscript. This is a research note awaiting peer review. [Paper (PDF)](resetting-note.pdf) · [LaTeX source](resetting-note.tex) · [中文查新与验证记录](verification.txt)

## Verify the proofs

With elan and Lake installed, run these commands from the repository root. The project pins Lean 4.27.0 and a specific mathlib revision.

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true ResetOptimality.lean
lake env lean -DwarningAsError=true BrownianKernel.lean
lake env lean -DwarningAsError=true SharpConstant.lean
```

- [ResetOptimality.lean](ResetOptimality.lean) proves the symmetric-kernel integral identity, nonnegative remainder and finite-cost equality condition.
- [BrownianKernel.lean](BrownianKernel.lean) evaluates the half-line exponential kernel integral and its three-dimensional radial counterpart.
- [SharpConstant.lean](SharpConstant.lean) verifies the supremum of the explicit witness ratios and the limit used in the upper bound.

The manuscript supplies the probabilistic identification of the kernels, the construction of the clocks, and the passage to arbitrary target laws. Each Lean file prints the axioms used by its main theorems. To build the PDF locally, run `latexmk -pdf resetting-note.tex`.

## Research provenance and licensing

OpenAI Codex assisted with literature searches, developing the proofs, writing the manuscript and implementing the Lean formalizations. The cited sources, derivations and machine-checkable statements are available for independent review.

The Lean source and build configuration are available under the [MIT License](LICENSE). The manuscript, PDF, README and verification notes are licensed under [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt). For attribution, use the project name **Brownian Renewal Resetting**. Cited third-party works retain their own terms.
