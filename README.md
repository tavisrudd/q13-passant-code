# Reconstructing PG(2,13), Its Conic, and Polarity from the Minimum Words of a Binary Conic Code

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.21783970-blue.svg)](https://doi.org/10.5281/zenodo.21783970) · Originally published 2026-08-04 ([10.5281/zenodo.21783971](https://doi.org/10.5281/zenodo.21783971))

[Read the paper (PDF).](https://tavisrudd.github.io/q13-passant-code/passant_code_q13.pdf) · [Visual companion (PDF)](https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf)

Let C be a nonsingular conic in PG(2,13), and form the binary incidence code on
its 78 internal points using the 78 passant lines.  The paper proves that this
code has parameters [78,36,12]_2 and exactly 364 minimum words.  Their weighted
pair concurrences alone reconstruct the passant incidence matrix, the code, and
the six-class elliptic association scheme; the resulting group action then
reconstructs every point and line of PG(2,13), the distinguished conic, and its
polarity, with no coordinates and no triple concurrence.  Equivalently, the
weighted 2-section of the minimum-support hypergraph is a complete invariant of
this marked conic-plane presentation.

The four minimum-word families are one octahedral family and three
chord-indexed punctured-conic families, and each one spans the code.
Structurally the code is 12-dimensional over a canonical operator field F_8.
The marked scalar action is recovered from pair data, and the orbit-Gram
operators give direct certificates that every minimum-word family spans.
Exact positive-semidefinite and line-moment certificates exclude weights
eight and ten, replacing the corresponding subset and syndrome searches.

The theorem is a standalone coding result, developed from the computational
companion of *Reconstructing the Clebsch Code from Its Deep-Hole Syndrome
Locus* ([`tavisrudd/clebsch-rigidity`](https://github.com/tavisrudd/clebsch-rigidity)).  Reading
that paper is not needed here.

## Visual companion

Reconstructing the conic plane from pair counts of minimum codewords. Read the [print guide](https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf).

[![Cover. Internal points and selected pairs in the conic plane over F₁₃.](visual_proof/pages/page-1.png)](https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf)

<p>
<a id="proof-thumbnails" name="proof-thumbnails"></a><a name="user-content-proof-thumbnails"></a>
<a href="https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf#page=2"><img src="visual_proof/pages/page-2.png" width="150" alt="Go to proof plate 1"></a>
<a href="https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf#page=3"><img src="visual_proof/pages/page-3.png" width="150" alt="Go to proof plate 2"></a>
<a href="https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf#page=4"><img src="visual_proof/pages/page-4.png" width="150" alt="Go to proof plate 3"></a>
<a href="https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf#page=5"><img src="visual_proof/pages/page-5.png" width="150" alt="Go to proof plate 4"></a>
</p>

<details>
<summary><strong>Show or hide all 4 plates</strong></summary>

<a id="proof-plate-1" name="proof-plate-1"></a><a name="user-content-proof-plate-1"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 1. The binary conic code on 78 internal points and passant lines.](visual_proof/pages/page-2.png)](https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf#page=2)

<a id="proof-plate-2" name="proof-plate-2"></a><a name="user-content-proof-plate-2"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 2. Pair concurrences recover the polar-line relation.](visual_proof/pages/page-3.png)](https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf#page=3)

<a id="proof-plate-3" name="proof-plate-3"></a><a name="user-content-proof-plate-3"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 3. Parity of pair counts recovers the code while full counts recover geometry.](visual_proof/pages/page-4.png)](https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf#page=4)

<a id="proof-plate-4" name="proof-plate-4"></a><a name="user-content-proof-plate-4"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 4. The recovered symmetry group reconstructs the remaining plane points.](visual_proof/pages/page-5.png)](https://tavisrudd.github.io/q13-passant-code/visual_proof/guide.pdf#page=5)

</details>

## Building and checking

The manuscript is `passant_code_q13.tex`.  From this directory:

    make check

This runs the evidence verifier, builds the PDF, and fails on any LaTeX
warning.  The evidence programs use only the Python standard library; the PDF
build uses a Nix-pinned TeX environment.

## Verification surface

The proof is human and structural.  The weight-eight and weight-ten bounds used
by the proof come from exact theta and moment certificates; the weight-eight
subset and weight-ten syndrome searches are kept as independent replays.  Everything
under `verification/` checks those certificates together with the minimum
layer, pair-only reconstruction, homogeneous geometry, the ambient plane, and
the hidden field; `verification/README.md` describes each program and states
which claims rest on exact execution rather than on a proof.

## Formal companion

The Lean development is deposited separately and is not part of this version.
The current release intentionally excludes the formal companion; a future
version will add it. Until then, the trust table in the
manuscript is the authority on which claims are kernel-checked Lean theorems,
compiled-evaluation leaves, exact executions, or explicit human transports.

## Clebsch: Rigidity from Sparse Shadows

This is Paper IV of the six-paper series *Clebsch: Rigidity from Sparse Shadows*. The order is expository: each paper is logically independent of the others.

- **I.** [*Reconstructing the Clebsch Code from Its Deep-Hole Syndrome Locus*](https://github.com/tavisrudd/clebsch-rigidity)
- **II.** [*Quadratic Trade Rigidity and Cubic Orientation in Conic Matching Quotients*](https://github.com/tavisrudd/clebsch-factorization)
- **III.** [*The Clebsch Cubic: Hitchin's Icosahedral Double Cover and Conference-Matrix Rigidity*](https://github.com/tavisrudd/clebsch-passages)
- **IV.** *Reconstructing PG(2,13), Its Conic, and Polarity from the Minimum Words of a Binary Conic Code* (this paper)
- **V.** [*Chordal and Conference Cubics: Golden Frame Determinants of the Icosahedral Pencil*](https://github.com/tavisrudd/chordal-conference-reconstruction)
- **VI.** [*Equivariant Pfaffian Presentations of the Icosahedral Cubic Pencil*](https://github.com/tavisrudd/icosahedral-cubic-pencil)

Related unnumbered companions: [*Exact Transversal Logical Groups of Quantum MDS–CSS Codes*](https://github.com/tavisrudd/mds-css-transversal-groups) and [*Balanced Cuts of Conference Matrices: Squared-Spectrum Rigidity and Hermitian Holonomy*](https://github.com/tavisrudd/conference-cut-spectra).

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with proof
exploration, literature research, symbolic and finite computation, code and
formal-proof development, verification, and manuscript drafting and revision.
The author checked the resulting arguments, computations, code, and cited
sources, reviewed and edited all AI-assisted material, and assumes
responsibility for all content.

## License

CC BY 4.0.  See `LICENSE`.
