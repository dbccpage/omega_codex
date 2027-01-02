# SG0 Walk Ideas — Epistemic Immune System (`ANA-006-EIS`)

**AuthorityEffect:** `None` (`certified_implies_authorized: false`)  
**Source:** Deduplicated extraction from retired `experiments/sg0/walks/` files (`regge_walk_expedition_i/ii`, `plan_and_results.md`). All entries below are **candidate patterns / scoping checks**, not automatically promoted antibodies (`PROMOTED` requires human review).

## Candidate Antibody Families — Regge Walk I (`regge_walk_expedition_i`)

| Pattern Name | Rejected Inference / Failure Mode | Status in Walk |
|---|---|---|
| `Holonomy-Is-Not-Curvature` (`RW-001`) | Inferring local face curvature from nonzero closed-loop sums without face, transport, or metric structure. | Unverified proposal + finite countermodel |
| `Holonomy-Filling-Quotient-Not-Curvature` (`RW-002`) | Treating topological filling or mod-`3` reduction (which maps integer defect `3` to `0`) as metric curvature removal. | Unverified proposal + finite countermodel |
| `SmithForm-Does-Not-Determine-Augmented-Torsion` (`RW-018`, `RW-019`) | Retaining only base Smith Normal Form (`SNF`) invariants when newly appended columns quotient the cokernel torsion. | Unverified proposal |
| `Scalar-Gcd-Cannot-Detect-Noncyclic-Augmentation` (`RW-020`) | Assuming scalar `gcd` captures noncyclic abelian augmentation structure. | Unverified proposal |
| `SegmentLocalizedReversal-Is-Not-WholePath-Evaluation` (`RW-015`) | Treating a local segment reversal inside a subdivided path as equivalent to whole-path evaluation. | Unverified proposal |
| `RepeatedEqualSixthSplit-NotIntegral` (`RW-014`) | Assuming successive equal subdivisions preserve integrality on broken edge values (e.g., `12` or `18`). | Unverified proposal |

## Candidate Antibody Families — Regge Walk II (`regge_walk_expedition_ii`)

| Pattern Name | Rejected Inference / Failure Mode |
|---|---|
| `AB-BASIN` / `AB-ABELIAN-ORDER-BLIND` | Further scalar or homological refinement that cannot express ordered noncommuting transport. |
| `AB-IMPORT` | Treating an imported token carrier or action as derived from the base quotient `Q`. |
| `AB-FAKE-ESCAPE` | Claiming escape from a refinement basin without an explicit `Q`-equal separating pair yielding distinct demand answers. |
| `AB-NECESSITY` / `AB-UNDERDETERMINATION` | Asserting one specific carrier (e.g., 3-token permutations) is uniquely necessary when inequivalent realizations satisfy `D`. |
| `AB-NOVELTY` | Claiming novelty for a duplicate of an already-recorded ordered reversible witness (`RW-031`). |
| `AB-DEMAND-DRIFT` | Comparing sequences with mismatched generator multisets or scalar data. |
| `AB-SCALAR-AS-MAP` / `AB-DIRECTED-PATH-GLOBAL` | Inferring state-transport equality or global calibration from scalar/parallel-path agreement alone. |
| `AB-FACE-BASIS-DEPENDENCE` | Treating elementary-face residual lists as invariant without fixing the face presentation. |
| `AB-PRESENTATION` / `AB-RAWL-LABEL` / `AB-GAUGE-OVERREAD` | Equating bijective renaming with state quotienting, or promoting permutation/conjugacy structure to physical gauge symmetry. |
| `AB-MIN-AS-METRIC` / `AB-UNRECORDED-FILL` / `AB-PARTIAL-METRIC` | Promoting route-minimum quasi-pseudometrics or partial observations with one completion to a full determined metric. |

## Two Rules Walk Takeaways (`plan_and_results.md`)

- **Guard against silent term weakening (`TR-006`, `TR-017`):** Require fresh evidence matching unchanged terms before reusing a receipt.
- **Rotation alone does not prevent duplication (`plan_and_results.md`):** Rotating basin labels still yielded repeated versions of the same preservation/absence objection; deduplicate by *counterexample + targeted inference*, not label name.

