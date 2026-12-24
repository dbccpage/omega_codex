# DYN-ALGEBRAIC-HAMILTON

Stage: [FINITE_QM_DYNAMICS](../stages/FINITE_QM_DYNAMICS.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Every Q(i)-linear adjoint-preserving derivation of the full algebra M_d(Q(i)), for positive d, has the form delta(A)=-i\[H,A\] for a Hermitian H, unique modulo a rational scalar identity.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 5
- cited Lean, Rust or Python symbols found in their in-repo files: 6
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 3
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- full matrix algebra over Q(i)
- positive dimension
- Leibniz derivation
- adjoint preservation

## Bottleneck

Set S=sum_j delta(E_j1)E_1j. Leibniz on E_ab E_j1 shows \[S,E_ab\]=delta(E_ab). Adjoint preservation makes S+S adjoint central, so replace S by its anti-Hermitian part. H=iS works. The commutant of the full matrix algebra is scalar, and Hermitian scalars in Q(i) are rational. This gives no time parameter or flow. Independent proof review or Lean formalization is still required.

## Source status

Editorial proof sketch awaiting independent replay; no new Lean build.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/FiniteQM.lean`

- file: [fm/lean/Sciences/Physics/Quantum/FiniteQM.lean](../../../../../../lean4/FiniteQM.lean)
- sha256 (`bytes`): `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726`
- cited in: node.lean, record TFQ-2619
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qcd.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qcd.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build FiniteQM`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `FiniteQM.algebraic_commutator_derivation_leibniz_and_scalar_gauge` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FiniteQM.algebraic_commutator_derivation_leibniz_and_scalar_gauge` |
| `FiniteQM.weyl_heisenberg_finite_trace_obstruction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FiniteQM.weyl_heisenberg_finite_trace_obstruction` |

- counts toward the grade: yes

### Rust: `code/rust/math/finite_probability/dynamics_exact.rs`

- file: [code/rust/math/finite_probability/dynamics_exact.rs](../../../../../../../../code/rust/math/finite_probability/dynamics_exact.rs)
- sha256 (`bytes`): `1233798e9730295343d8f59a286b5d6e1d93e4fdf89df41cc19bf4ce574fd482`
- cited in: record TFQ-2619
- check: `cd code/rust && cargo test -p tfqm_finite_probability dynamics_path`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `dynamics_path` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_finite_probability dynamics_path` |
| `evaluate` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/heisenberg_unique.rs`

- file: [code/rust/src/qm/campaigns/heisenberg_unique.rs](../../../../../../code/rust/src/qm/campaigns/heisenberg_unique.rs)
- sha256 (`bytes`): `3179a6f83bacdbabf008544fd213a2eb282ca56918c4d2b7c4893e12f7519f71`
- cited in: node.rust, record TFQ-2619

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `check_schroedinger_representation_law` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-2619

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche3_emergence_dynamics_heisenberg_and_qec_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/11_finite_qm_dynamics/dynamics_hamilton_noether.md`

- file: [dag/derivations/11_finite_qm_dynamics/dynamics_hamilton_noether.md](../../../../../../dag/derivations/11_finite_qm_dynamics/dynamics_hamilton_noether.md)
- sha256 (`lf-normalised`): `dbf9dabde735db25dcce617953446b3ad22b700a1f8b94bf870387dcafb32448`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_2619_dyn_algebraic_hamilton.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_2619_dyn_algebraic_hamilton.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_2619_dyn_algebraic_hamilton.md)
- sha256 (`lf-normalised`): `5f3fd94a2970bda0a2794adef3ece033a724c1d5e7d1bba85db80c9d0b9d34c0`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2619
- counts toward the grade: no

## Routes

Incoming (1):

- `SCI-R-DYN-ALGEBRAIC-HAMILTON` `DERIVED_PROSE`: [L1-WDP-REALIFICATION-J](L1-WDP-REALIFICATION-J.md) (DEFINITION)

Outgoing (0):

