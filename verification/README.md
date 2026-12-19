# Verification surface for the q=13 passant code

This directory is the paper-owned trust boundary for Paper IV. The human
structural proof is primary. Evidence records discovery and discharges only
finite terminal leaves that have not admitted useful conceptual compression.
Within that hierarchy, the release verifier distinguishes five modes:

1. human structural proof;
2. published theorem imported by pinpoint citation;
3. kernel-checked Lean theorem;
4. compact finite certificate checked by a proved or transparent checker; and
5. independent trusted exact execution.

The current `claim_map.json` records the structural source claims and their
present trust modes. `evidence_manifest.json` records both the original
Paper-I migration and the paper-owned structural certificates, including
paths, byte counts, hashes, commands, and replay relationships. The
paper-owned Lean package, distributed separately from the manuscript and
recorded in the manifest under `lean-certificates/`, together with the shared semantic library, checks the q=13 coordinate
semantics, transports the normalized weight-eight reduction to the cyclic tangent graph, checks
both weight-ten syndrome profiles, and checks four displayed minimum-word orbits.  Its fixed-point
weight-twelve leaf exhausts the four pencil-profile domains and identifies their 56 solutions with
the four disjoint 14-support orbit slices; the point stabilizer acts transitively on each slice.
Its association transport proves that every displayed orbit spans the rho-zero kernel.
Its formal scope is strictly smaller than the complete release theorem.
The normalized weight-eight terminal is an independent semantic
transport; the theorem-facing bound uses the exact theta certificate and its
kernel-checked quadratic-form implication. The weight-ten syndrome shards are
likewise an independent replay;
the theorem-facing proof uses the global moment and stabilizer certificates.
The normalized transport terminals remain
`TavisRuddFiniteGeom.Papers.Q13PassantCode.SemanticGate.weightEight_semantic_transport`.
The arbitrary-word weight-ten profile terminal is
`TavisRuddFiniteGeom.Papers.Q13PassantCode.SemanticGate.arbitrary_weightTen_profile_transport`.

## What each claim rests on

The human proof owns the reductions: tangent products produce the local
weight-eight graph, line moments produce the two weight-ten shapes, conic
pencils produce the toric words, weighted pairs produce the polarity rows, and
the adjoint representation produces the ambient plane. Exact execution enters
only after those reductions. The rows below are the parts of the main theorem
(`thm:main`).

| Claim                     | Proof mode                                                              | Exact boundary                                                                                                                                                                                                                       |
| ------------------------- | ----------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| dimension 36              | published theorem; Lean theorem                                         | Madison–Wu gives the formula; exact elimination and semantic recovery maps prove rank 42 at q=13.                                                                                                                                    |
| weight 8                  | human/classical reduction; exact PSD certificate; Lean implication      | Segre's lemma gives h=1; the saturated pencils and three cyclic 14-orbits give the 42-vertex graph. Exact Fourier traces and rational Schur elimination certify the rank-28 form; Lean proves the quadratic-form clique implication. |
| weight 10                 | human moment proof; finite certificates; Lean transport                 | Incidence and pair counts give the line moment `eq:weight-ten-moment`; four D₁₄ and thirty-three D₂₈ representatives close the two shapes.                                                                                           |
| minimum layer             | Lean native evaluation; trusted Python; human transport                 | Both executions exhaust the 56 fixed-point words; projective transitivity and the double count give all 364.                                                                                                                         |
| minimum geometry          | human conic proof; finite certificate; Lean parity checks               | The toric families have a discriminant proof. One octahedral matching profile and the four stabilizers are checked in standard form.                                                                                                 |
| pair reconstruction       | human polarity proof; finite certificate; Lean theorem                  | Pair counts and one common-neighbor count recover the scheme; color-eight neighborhoods recover the rows, and pair parity recovers the code.                                                                                         |
| automorphism group        | human concurrence transport; Lean finite classification; trusted replay | Human transport makes every support automorphism preserve the six-valued scheme; the formal finite leaves identify its automorphisms with the 2184 projective maps, and Python independently replays the four-anchor test.           |
| ambient plane             | human adjoint proof; finite certificate; Lean incidence gate            | The Sylow/involution rules are identified with trace polarity. Lean checks the 183-point plane axioms; the group-theoretic census is exact Python.                                                                                   |
| hidden field and spanning | human algebra; finite certificate; Lean theorem                         | The irreducible cubic makes K ≅ 𝔽₈¹²; checked Gram scalars and a kernel-checked image argument prove that every orbit spans.                                                                                                         |

"Lean theorem" means kernel-checked relative to its printed axioms. "Lean
native evaluation" and "trusted Python" are executions. Native evaluation
compiles and runs finite decision procedures rather than reducing them entirely
in the kernel. Under Lean 4.32.0-rc1 the tracked `#print axioms` audit exposes
each such use as a declaration-local axiom; the symbolic transport theorems
remain kernel-checked relative to those finite leaves. Hash checks identify the
executed sources and outputs but do not turn either execution into a
kernel-checked certificate, and no finite leaf in the table is described that
way.

The formal scope retains three explicit human transports:

1. projective transitivity and double counting carry the fixed-point exhaustion
   to all 364 minimum words;
2. weighted-pair equivariance carries support automorphisms to the
   polar-relation scheme;
3. the adjoint trace model identifies the abstract Sylow/involution incidence
   with the conic polarity.

Segre's lemma of tangents is the cited classical input to the weight-eight
transport.

## Replay

From the repository root, `make evidence` runs `verification/verify_evidence.py`.
It checks the byte counts and SHA-256 hashes in `evidence_manifest.json`, then
runs every program, and ends with `Paper-IV q=13 evidence: PASS`. `make check`
does the same and then builds the warning-free PDF. All arithmetic is exact and
deterministic. The Python evidence uses only the standard library, the
manuscript build uses a Nix-pinned TeX environment, and the formal package a
Nix-pinned Lean environment.

The formal package is not part of this release. Without it, the verifier skips
the manifest entries and commands that belong to it and prints how many it
skipped.

There are separate evidence artifacts and replay records for the theta matrix,
moment–stabilizer leaves, weighted-pair reconstruction, toric–octahedral
geometry, ambient plane and hidden operator field. The earlier clique and
syndrome programs remain as independent checks and are not used by the proof.
The minimum-word exhaustion and four-anchor rigidity retain their original
exact replays.

The paper prints the SHA-256 of `evidence_manifest.json`. The manifest lists
this file, the claim map, the programs, the certificates and the pins of the
formal package. It does not list the manuscript, its PDF or the manuscript
build check.

## Formal declarations

The shared Lean library formalizes the normalized conic and incidence code, the
theta inequality, moment compression, the pair-neighborhood interface, the
pencil discriminant identity and hidden-cubic cancellation. The paper-owned
package checks pair-only recovery, unary constancy, the three toric parities,
the hidden cubic on the relation-operator image, and both projective-plane
uniqueness axioms on the normalized 183-point model.

The terminals of the paper-owned aggregate namespace
`PassantCodeQ13.Gates.Main` are

- `incidenceRankAndCodeDimension`
- `fixedPointWeightTwelveExhaustion`
- `minimumOrbitsSpanRhoZeroKernel`
- `ellipticSchemeAutomorphismsAreProjective`
- `pairOnlyReconstruction`
- `toricMinimumSupports`
- `hiddenFieldCubicOnImage`
- `ambientPlaneIncidence`

The terminals of the shared low-weight namespace
`TavisRuddFiniteGeom.Papers.Q13PassantCode.SemanticGate` are

- `weightEight_semantic_transport`
- `arbitrary_weightTen_profile_transport`

## Derived evidence programs

Four programs here were copied from the computational companion of
[*Reconstructing the Clebsch Code from Its Deep-Hole Syndrome Locus*](https://github.com/tavisrudd/clebsch-rigidity)
and then adapted:

- `check_q13_tangent_code.py`, from that companion's q=13 tangent-code program;
- `generate_weight_ten_profiles.py`, from its q=13 weight-ten profile
  generator;
- `weight_ten_profiles.json`, from the corresponding weight-ten profile
  certificate;
- `replay_weight_ten_profiles.py`, from its independent weight-ten replay.

`evidence_manifest.json` records, for each of the four, the SHA-256 digest of
the exact antecedent it was copied from together with the digest of the file as
it now stands, so the derivation stays checkable against any published revision
of the companion. These files are regular files owned by this paper, and the
manifest preserves both their antecedent and current-file digests.

The current paper-local entry points are:

- `generate_weight_ten_profiles.py --check` for the canonical certificate;
- `replay_weight_ten_profiles.py` for the independent dynamic program; and
- `check_q13_tangent_code.py` for the full exact replay;
- `verify_weight_eight_theta.py --check weight_eight_theta.json` for the exact rank-28 PSD and
  equality-kernel certificate;
- `verify_weight_ten_moment.py --check weight_ten_moment.json` for the global moment and two
  stabilizer leaves;
- `verify_pair_reconstruction.py --check pair_reconstruction.json` for exact arity-two recovery;
- `generate_sparse_shadow_export.py --check sparse_shadow_export.json` for the complete
  78-coordinate weighted-pair section and generating `PGL(2,13)` action consumed by the sparse-shadow reconstruction tool;
- `verify_minimum_geometry.py --check minimum_geometry.json` for the toric--octahedral families;
- `verify_ambient_plane.py --check ambient_plane.json` for the Sylow/involution plane; and
- `verify_hidden_field.py --check hidden_field.json` for the compact operator-field theorem.

Inside the separately distributed formal package,
`generate_rank_transport.py --check` regenerates, byte-identically, the
recovery and expansion masks used by the semantic rank theorem.

Run them all together, after checking the manifest hashes and byte counts,
with `python3 verify_evidence.py`.

## Lean release layout

The shared Lean library contains these semantic, reusable modules:

```text
TavisRuddFiniteGeom/Foundation/Coding.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/IncidenceCode.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/Geometry.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/PencilIncidence.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/PencilJoins.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/Rank.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/WeightEight.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/WeightTen.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/AssociationAlgebra.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/Reconstruction.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/StructuralUpgrade.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/LogicalSpine.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/SemanticGate.lean
TavisRuddFiniteGeom/Papers/Q13PassantCode/SemanticAxiomAudit.lean
```

The paper-owned standalone Lake package contains the finite leaves.  Its
modules are partitioned by mathematical role rather than build chronology, and
the sharded families below are split so that each shard bounds one elaboration,
never to record the order in which they were produced.

These modules carry the semantic bridges, the generated data, the aggregate
terminals, and the leaves that are not sharded:

```text
PassantCodeQ13/Rank.lean
PassantCodeQ13/RankTransportData.lean
PassantCodeQ13/SemanticTransports.lean
PassantCodeQ13/IndexedIncidenceTable.lean
PassantCodeQ13/AssociationAlgebra.lean
PassantCodeQ13/AssociationAlgebraIdentities.lean
PassantCodeQ13/PlaneJoin.lean
PassantCodeQ13/StructuralUpgrade.lean
PassantCodeQ13/SymmetricSquareInvariance.lean
PassantCodeQ13/Equivariance/TransporterData.lean
PassantCodeQ13/WeightTen/Base.lean
PassantCodeQ13/WeightTen/SyndromeBits.lean
PassantCodeQ13/WeightTen/PencilTransport.lean
PassantCodeQ13/WeightTen/Reachability.lean
PassantCodeQ13/WeightTen/CycleExclusion.lean
PassantCodeQ13/WeightTen/Aggregate.lean
PassantCodeQ13/MinimumWords/Base.lean
PassantCodeQ13/MinimumWords/NormalizedIndexTable.lean
PassantCodeQ13/MinimumWords/OrbitData.lean
PassantCodeQ13/MinimumWords/OrbitCertificate.lean
PassantCodeQ13/MinimumWords/OrbitCertificates.lean
PassantCodeQ13/MinimumWords/OrbitS4.lean
PassantCodeQ13/MinimumWords/OrbitDihedralA.lean
PassantCodeQ13/MinimumWords/OrbitDihedralB.lean
PassantCodeQ13/MinimumWords/OrbitDihedralC.lean
PassantCodeQ13/MinimumWords/OrbitDihedral.lean
PassantCodeQ13/MinimumWords/FixedPointStabilizer.lean
PassantCodeQ13/MinimumWords/Exhaustion.lean
PassantCodeQ13/MinimumWords/ConcurrenceBase.lean
PassantCodeQ13/MinimumWords/Reconstruction.lean
PassantCodeQ13/AssociationTransport/Base.lean
PassantCodeQ13/AssociationTransport/PackedRows.lean
PassantCodeQ13/AssociationTransport/RelationData.lean
PassantCodeQ13/AssociationTransport/RelationMasks.lean
PassantCodeQ13/AssociationTransport/RelationSquares.lean
PassantCodeQ13/AssociationTransport/RelationCubic.lean
PassantCodeQ13/AssociationTransport/OrbitS4.lean
PassantCodeQ13/AssociationTransport/OrbitDihedralA.lean
PassantCodeQ13/AssociationTransport/OrbitDihedralB.lean
PassantCodeQ13/AssociationTransport/OrbitDihedralC.lean
PassantCodeQ13/AssociationTransport.lean
PassantCodeQ13/Automorphisms/Base.lean
PassantCodeQ13/Automorphisms/AnchorOrbit.lean
PassantCodeQ13/Automorphisms/TripleOrbit.lean
PassantCodeQ13/Automorphisms/FourthAnchor.lean
PassantCodeQ13/Automorphisms/Signatures.lean
PassantCodeQ13/Automorphisms/Transport.lean
PassantCodeQ13/Gates/Main.lean
PassantCodeQ13/Gates/AxiomAudit.lean
```

The remaining modules form sharded families, each indexed by the mathematical
partition named in its directory:

```text
PassantCodeQ13/AssociationTransport/RelationMasks/{RhoZero,Three,Nine,Ten,Twelve}.lean
    one shard per elliptic relation, identifying its row masks
PassantCodeQ13/AssociationTransport/RelationSquares/{RhoZero,Nine,Ten,Twelve}.lean
    one shard per elliptic relation, identifying its squaring identity
PassantCodeQ13/AssociationTransport/OrbitMasks/{Symmetric,DihedralA,DihedralB,DihedralC}.lean
    one shard per minimum-word orbit, identifying its column masks
PassantCodeQ13/MinimumWords/OrbitCertificates/Matrices{0000To0155,...,2028To2183}.lean
    fourteen consecutive blocks of 156 normalized projective matrices; each
    leaf checks all four generated matrix-to-orbit-position tables in
    independently kernel-reduced declarations
PassantCodeQ13/MinimumWords/Concurrence/PairBlock{One,Two,Three}.lean
    the pair concurrence table split into blocks of first points, each
    block checked in two halves
PassantCodeQ13/MinimumWords/SupportArc.lean
    the minimum-word supports are arcs: no three of their points are
    collinear, proved from the four representatives and the action
PassantCodeQ13/MinimumWords/RowUniqueness/
    {Base,GeometricRows,ConcurrenceTransport,PolarGram,
     PassantJoinInvariant,QuadrupleGram,NormalizedTrace,BitangentSupport,
     BitangentWitness,Transport,DecodeInjective}.lean
PassantCodeQ13/WeightTen/IsolatedReachability/Fibre{0..6}/*.lean
    per fibre, the reachability case split over left options, ordinary
    branches, the distinguished triple, and terminal disjointness
PassantCodeQ13/WeightTen/CycleExclusion/Residue{0..6}.lean
PassantCodeQ13/WeightTen/CycleExclusion/Aggregate.lean
    one shard per cycle residue, with their aggregator
PassantCodeQ13/WeightTen/ReachabilityData/IsolatedFibre{0..6}.lean
    the generated reachability tables, one per pencil fibre
```

The public aggregate transports its exact 42-column elimination certificate to semantic rank and
code dimension, transports every supported point of every weight-ten word to one of the two
exhaustive pencil profiles, and checks the fixed-point weight-twelve exhaustion against the four
projective orbit slices.  The fixed-point stabilizer acts transitively on each 14-support slice.
Eight bounded association leaves, joined by one generic parity-to-matrix theorem, identify the four
orbit Grams and prove that every orbit row space equals the kernel of the rho-zero relation matrix.
Polarity identifies that matrix with the incidence matrix up to row order.  The passage from the
fixed point to the global 364-support layer remains
the human projective-transitivity and double-count argument.  The aggregate also identifies every
automorphism of the six-valued polar-relation scheme with one of the 2184 normalized
symmetric-square projective maps.  The passage from support-hypergraph automorphisms to
polar-relation automorphisms remains the human concurrence transport.  Its axiom report comes
from the pinned toolchain's actual `#print axioms` output.

## Formal coverage and finite leaves

The formal surface is a partial semantic mirror of the human mechanisms,
with kernel checking at irreducibly finite leaves. The complete manuscript
chain additionally requires:

- the binary code has length 78, dimension 36, and minimum distance 12;
- its minimum layer has 364 words in the stated four orbits;
- each orbit spans the code;
- weighted pairs recover the six elliptic relations, 78 incidence rows, code,
  and full marked conic plane;
- the resulting coordinate-permutation automorphism group is
  `PGL(2,13)`.

This formal surface is supporting evidence, not the manuscript's narrative
spine. It formalizes the tangent-graph reduction and theta implication in weight eight,
the global moment compression in weight ten, pair-neighborhood reconstruction,
three toric parities, the hidden cubic, both normalized projective-plane
uniqueness axioms, the mod-two association-algebra spanning argument, and the
anchor proof of the elliptic-scheme automorphism group. Exact PSD positivity,
stabilizer tables, and the group-theoretic Sylow/involution census remain
named paper-owned trusted leaves. No exhaustive enumeration of
`2^78` words is part of the artifact.
