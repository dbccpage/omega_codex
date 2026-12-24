# FSP-WILSON-DIRAC-GAMMA5

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `IMPORTED_ASSUMPTION`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The Wilson-Dirac operator satisfies gamma5 D_W gamma5 = D_W^dagger, so its nonreal eigenvalues come in conjugate pairs and det D_W is real; for two degenerate flavors det(D_W)^2 \>= 0.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 5
- distinct cited Lean declarations covered by a current replay receipt: 5
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

- `receipt_names_uncited_module`: a replay receipt names this node for fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean, but the node's lean, rust and source fields do not cite it. A replay receipt names this node for a Lean module that the node does not cite itself (a citation gap; the module is counted as evidence).

## Imported structure

- Wilson-Dirac lattice fermion operator with r = 1 (standard lattice QCD)

## Bottleneck

A single-flavor det D_W can be negative; the JSONL claim that det D_W is nonnegative is only the two-flavor square. The gamma5 adjoint, reality of det D_W, and the two-flavor square for this operator are not Lean theorems in this checkout. Euclidean Clifford data in dimensions 2 and 4 are checked in Lean. An exact check on one periodic 2x2 lattice, mass -1, U(1), finds det = -3.

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-033 claims PROVED_LEAN; audited status IMPORTED_ASSUMPTION

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean`

- file: [fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean)
- sha256 (`bytes`): `ff846e497a572038d084022f188dfb1ec05affba46ff2c8c652a2c4f1cd3664e`
- cited in: receipt dag/derivations/evidence/lean_receipts/campaign_fsp-wilson-dirac-gamma5_lean_replay.json (FermionSignWilsonDiracGamma5)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fsp-wilson-dirac-gamma5_lean_replay.json](../../../../../../evidence/lean_receipts/campaign_fsp-wilson-dirac-gamma5_lean_replay.json) (module `FermionSignWilsonDiracGamma5`): recorded sha256 `ff846e497a572038d084022f188dfb1ec05affba46ff2c8c652a2c4f1cd3664e` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build FermionSignWilsonDiracGamma5`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `FermionSignWilsonDiracGamma5.charpoly_rootMultiplicity_conj` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignWilsonDiracGamma5.charpoly_rootMultiplicity_conj` |
| `FermionSignWilsonDiracGamma5.euclideanClifford2` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignWilsonDiracGamma5.euclideanClifford2` |
| `FermionSignWilsonDiracGamma5.euclideanClifford4` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignWilsonDiracGamma5.euclideanClifford4` |
| `FermionSignWilsonDiracGamma5.two_flavor_det_eq_sq` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignWilsonDiracGamma5.two_flavor_det_eq_sq` |
| `FermionSignWilsonDiracGamma5.two_flavor_det_real_nonneg` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignWilsonDiracGamma5.two_flavor_det_real_nonneg` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/fsp/theory_of_finite_fsp.md`

- file: [atlas/archive/papers/core/fsp/theory_of_finite_fsp.md](../../../../../../atlas/archive/papers/core/fsp/theory_of_finite_fsp.md)
- sha256 (`lf-normalised`): `7945c7b1530510f48a0acc7c484332febe5003b2f99b1e2755f4706d224b330f`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/26_fsp/tfq_1197_fsp_wilson_dirac_gamma5.md`

- file: [dag/derivations/26_fsp/tfq_1197_fsp_wilson_dirac_gamma5.md](../../../../../../26_fsp/tfq_1197_fsp_wilson_dirac_gamma5.md)
- sha256 (`lf-normalised`): `f45c5174f63488baa4e607baf279975137a75548d5e3cbeac523028c09b7b828`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1197
- counts toward the grade: no

### Documents and data: `dag/derivations/independent/fsp-wilson-dirac-gamma5.md`

- file: [dag/derivations/independent/fsp-wilson-dirac-gamma5.md](../../../../../../dag/derivations/independent/fsp-wilson-dirac-gamma5.md)
- sha256 (`lf-normalised`): `3744a5592d214ff82c64dd61216715e34dc952415b147002ddc7e71f7d2b9269`
- cited in: node.source
- counts toward the grade: yes

## Routes

Incoming (1):

- `APP-R-FSP-WILSON-DIRAC-GAMMA5` `CONDITIONAL_ON_IMPORT`: [FSP-U1-WILSON-ACTION](FSP-U1-WILSON-ACTION.md) (PROVED_LEAN), [FSP-CAR-EXTERIOR-FOCK](FSP-CAR-EXTERIOR-FOCK.md) (PROVED_PROSE)

Outgoing (3):

- `APP-R-FSP-LATTICE-ANOMALY-INFLOW` `GAP_NO_DERIVATION`: [FSP-LATTICE-ANOMALY-INFLOW](FSP-LATTICE-ANOMALY-INFLOW.md) (OPEN)
- `APP-R-FSP-SU2-ADJOINT-REAL-DET` `CONDITIONAL_ON_IMPORT`: [FSP-SU2-ADJOINT-REAL-DET](FSP-SU2-ADJOINT-REAL-DET.md) (IMPORTED_ASSUMPTION)
- `FQCD-R-WILSON-DIRAC-GAMMA5-HERMITICITY` `GAP_NO_DERIVATION`: [FQCD-WILSON-DIRAC-GAMMA5-HERMITICITY](FQCD-WILSON-DIRAC-GAMMA5-HERMITICITY.md) (OPEN)
