# FQ-PHASE-FIBER-QUOTIENT

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On Z\[i\]-valued report vectors the phase-blind weight |c_q|^2 is nonnegative and real; a global phase and (in the Lean example) a relative phase lie inside one phase-blind fiber; two vectors are zero-related under the phase-blind difference iff phasePD_zeroRel_iff. Fiber enumeration uses a declared finite unit group.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- Gaussian-integer/rational amplitude vectors (assumption)
- quadratic readout |.|^2 (assumption)
- finite phase group for fiber enumeration (assumption)

## Bottleneck

Not covered by the PFP review: Relate multi-report unit-group orbits to the intended quotient without identifying an orbit with the full norm fiber. A general finite-group action/quotient operad and coherence proof remain open.

## Source status

ledger: LEAN PROVED (RECEIPTED); H008/H009 headers: "Candidate only. Not PROVEN. Kind: LIFT RUNG"

## Review

- PFP review: [dag/derivations/evidence/results/FQ-PHASE-FIBER-QUOTIENT/reviews/20261019_scope_audit/review_result.json](../../../../../../dag/derivations/evidence/results/FQ-PHASE-FIBER-QUOTIENT/reviews/20261019_scope_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `caveat_added`; prior status `PROVED_LEAN`; qualifies for E4: yes.
  - narrowest claim: Source phase-equivalence and relative/global-phase kernel statements are rechecked; the full single-coordinate norm25 integer fiber has twelve points while the declared unit orbit has four.
  - does not support: Relate multi-report unit-group orbits to the intended quotient without identifying an orbit with the full norm fiber. A general finite-group action/quotient operad and coherence proof remain open.
  - next test: Relate multi-report unit-group orbits to the intended quotient without identifying an orbit with the full norm fiber. A general finite-group action/quotient operad and coherence proof remain open.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: record TFQ-0251 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`
- counts toward the grade: no

### Lean: `fm/lean/Math/QuantumInfo/HilbertWalkPhaseBlindPresentation.lean`

- file: [fm/lean/Math/QuantumInfo/HilbertWalkPhaseBlindPresentation.lean](../../../../../../../../fm/lean/Math/QuantumInfo/HilbertWalkPhaseBlindPresentation.lean)
- sha256 (`bytes`): `e7ca49b4ca6cd26239b024ee0f171bba8b978d4d0b3eebb8ab99f9068b8cee04`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `HilbertWalkPhaseBlindPresentation`): recorded sha256 `e7ca49b4ca6cd26239b024ee0f171bba8b978d4d0b3eebb8ab99f9068b8cee04` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build HilbertWalkPhaseBlindPresentation`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `weight_nonneg` | yes | yes | yes | Quot.sound, propext | `#print axioms weight_nonneg` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/QuantumInfo/PhaseFiber.lean`

- file: [fm/lean/Math/QuantumInfo/PhaseFiber.lean](../../../../../../../../fm/lean/Math/QuantumInfo/PhaseFiber.lean)
- sha256 (`bytes`): `ee7078faf56d9ea2aa0702383cefe2e9fbe1bf90097f60ecfaeb79a3170c6300`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `PhaseFiber`): recorded sha256 `ee7078faf56d9ea2aa0702383cefe2e9fbe1bf90097f60ecfaeb79a3170c6300` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build PhaseFiber`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `phasePD_zeroRel_iff` | yes | yes | yes | none | `#print axioms phasePD_zeroRel_iff` |
| `relative_phase_in_fiber` | yes | yes | yes | Quot.sound | `#print axioms relative_phase_in_fiber` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md`

- file: [atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md](../../../../../../atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md)
- sha256 (`lf-normalised`): `85ca7b22b1c1e360a4c17ad8a9e0bddae03433592585b01d23a74cd09c82929e`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/ANA-300-TFQM/docs/finite_quantum_mechanics_claim_ledger.md`

- file: [atlas/ANA-300-TFQM/docs/finite_quantum_mechanics_claim_ledger.md](../../../../../../../../atlas/ANA-300-TFQM/docs/finite_quantum_mechanics_claim_ledger.md)
- sha256 (`lf-normalised`): `0ec068458cb98411a43fd5ca8f50797bfcf3563185b7a1fbe8348b1a9616fa44`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/12_finite_qm_structure/tfq_0251_superposition_as_a_quotient_fiber.md`

- file: [dag/derivations/12_finite_qm_structure/tfq_0251_superposition_as_a_quotient_fiber.md](../../../../../../dag/derivations/12_finite_qm_structure/tfq_0251_superposition_as_a_quotient_fiber.md)
- sha256 (`lf-normalised`): `5a9f9248a7821649a6ccf71e190ac2140c6ddf5ffb84584c7f23695cbdc0b0e3`
- generated view: listed, not counted
- cited in: record TFQ-0251 (shared)
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness`
- `external:sha256:726fa8afa05803e040d092cf665b4a775fb5f3626f1631071aac9763510e15d5::averages_to_dephasing`
- `external:sha256:a2c0d7450948662c89ffb80f0ebcfa02f1f013179a207d3d24db3421e81e84c6::phase_blind_projection`

## Absences recorded by the TFQ records

- TFQ-0251 python: no local python twin located for atlas/archive/finite_quantum_mechanics/python/finite_qm

## Routes

Incoming (2):

- `FQ-R-PHASE-FIBER` `CONDITIONAL_ON_IMPORT`: [FQ-PRIMDIFF-QUOTIENT-KERNEL](FQ-PRIMDIFF-QUOTIENT-KERNEL.md) (PROVED_LEAN), [FQ-DECLARED-QUANTUM-INTERFACE](FQ-DECLARED-QUANTUM-INTERFACE.md) (IMPORTED_ASSUMPTION)
- `X-R-PHASE-BLIND-TO-FQ-FIBER` `DERIVED_LEAN`: [L1-QM122-PHASE-BLIND-FIBER-INTERFERENCE](L1-QM122-PHASE-BLIND-FIBER-INTERFERENCE.md) (PROVED_LEAN)

Outgoing (5):

- `FQ-R-BORN-REDUNDANCY` `CONDITIONAL_ON_IMPORT`: [FQ-BORN-NORMALIZATION-REDUNDANCY](FQ-BORN-NORMALIZATION-REDUNDANCY.md) (PROVED_LEAN)
- `FQ-R-DESCENT` `COMPUTED`: [FQ-PHASE-BLIND-DESCENT-ZERO-RETAINED](FQ-PHASE-BLIND-DESCENT-ZERO-RETAINED.md) (COMPUTATIONALLY_CHECKED)
- `FQ-R-NONDESCENT` `DERIVED_LEAN`: [FQ-INTERFERENCE-NONDESCENT](FQ-INTERFERENCE-NONDESCENT.md) (PROVED_LEAN)
- `FQ-R-SORKIN-CLASS` `COMPUTED`: [FQ-SORKIN-READOUT-CLASS-QM208](FQ-SORKIN-READOUT-CLASS-QM208.md) (COMPUTATIONALLY_CHECKED)
- `FQ-R-U1` `COMPUTED`: [FQ-U1-TRANSPORT-N-TORSION](FQ-U1-TRANSPORT-N-TORSION.md) (COMPUTATIONALLY_CHECKED)
