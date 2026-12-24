# FSP-U1-WILSON-ACTION

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> With link phases U_ij = exp(i A_ij) on ordered vertex pairs and oriented closed-path products U_p over a finite plaquette family, the Wilson action S = beta_g sum_p (1 - Re U_p) is invariant under local U(1) gauge transformations and is nonnegative for beta_g \>= 0.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 13
- distinct cited Lean declarations covered by a current replay receipt: 13
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Lean: FermionSignU1WilsonAction.fsp_u1_wilson_action states gauge invariance (for every g: V -\> U(1) and for every angle shift A_ij -\> A_ij + theta_i - theta_j) and nonnegativity for beta_g \>= 0, for any vertex type and any finite family of closed paths; the periodic hypercubic lattice (ZMod L)^d is one instance. beta_g \>= 0 is required: one self-link plaquette with phase -1 and beta_g = -1 gives S = -2. Links are functions of ordered vertex pairs, so for L \<= 2 the two parallel links between neighbours are identified. No fermion-sign consequence, continuum limit, reflection positivity, transfer matrix or non-abelian action is claimed. Audited PROVED_LEAN applies only to the narrowed DAG statement; the source record FSP-DERIV-032 claims strict positivity and a Haar-measure bound, neither established here.

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-032 claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignU1WilsonAction.lean`

- file: [fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignU1WilsonAction.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignU1WilsonAction.lean)
- sha256 (`bytes`): `32237d8b78a0e9602f1c161ab5cf769668891f4fbce58c6d426e632c998f9327`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fsp-u1-wilson-action_lean_replay.json (FermionSignU1WilsonAction), record TFQ-1196
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fsp-u1-wilson-action_lean_replay.json](../../../../../../evidence/lean_receipts/campaign_fsp-u1-wilson-action_lean_replay.json) (module `FermionSignU1WilsonAction`): recorded sha256 `32237d8b78a0e9602f1c161ab5cf769668891f4fbce58c6d426e632c998f9327` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build FermionSignU1WilsonAction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `FermionSignU1WilsonAction.fsp_u1_wilson_action` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignU1WilsonAction.fsp_u1_wilson_action` |
| `FermionSignU1WilsonAction.gaugeAct_gaugeAct` | yes | yes | yes | Quot.sound, propext | `#print axioms FermionSignU1WilsonAction.gaugeAct_gaugeAct` |
| `FermionSignU1WilsonAction.gaugeAct_reversal` | yes | yes | yes | propext | `#print axioms FermionSignU1WilsonAction.gaugeAct_reversal` |
| `FermionSignU1WilsonAction.holonomy_gaugeAct` | yes | yes | yes | propext | `#print axioms FermionSignU1WilsonAction.holonomy_gaugeAct` |
| `FermionSignU1WilsonAction.hypercubicWilson_gauge_invariant` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignU1WilsonAction.hypercubicWilson_gauge_invariant` |
| `FermionSignU1WilsonAction.hypercubicWilson_nonneg` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignU1WilsonAction.hypercubicWilson_nonneg` |
| `FermionSignU1WilsonAction.linkOfAngle_gaugeAngle` | yes | yes | yes | module-level | `#print axioms FermionSignU1WilsonAction.linkOfAngle_gaugeAngle` |
| `FermionSignU1WilsonAction.loopHolonomy_gaugeAct` | yes | yes | yes | propext | `#print axioms FermionSignU1WilsonAction.loopHolonomy_gaugeAct` |
| `FermionSignU1WilsonAction.wilsonAction_eq_zero_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignU1WilsonAction.wilsonAction_eq_zero_iff` |
| `FermionSignU1WilsonAction.wilsonAction_gauge_invariant` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignU1WilsonAction.wilsonAction_gauge_invariant` |
| `FermionSignU1WilsonAction.wilsonAction_linkOfAngle` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignU1WilsonAction.wilsonAction_linkOfAngle` |
| `FermionSignU1WilsonAction.wilsonAction_nonneg` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignU1WilsonAction.wilsonAction_nonneg` |
| `FermionSignU1WilsonAction.wilsonAction_nonneg_needs_beta` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FermionSignU1WilsonAction.wilsonAction_nonneg_needs_beta` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/fsp/theory_of_finite_fsp.md`

- file: [atlas/archive/papers/core/fsp/theory_of_finite_fsp.md](../../../../../../atlas/archive/papers/core/fsp/theory_of_finite_fsp.md)
- sha256 (`lf-normalised`): `7945c7b1530510f48a0acc7c484332febe5003b2f99b1e2755f4706d224b330f`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/26_fsp/tfq_1196_fsp_u1_wilson_action.md`

- file: [dag/derivations/26_fsp/tfq_1196_fsp_u1_wilson_action.md](../../../../../../26_fsp/tfq_1196_fsp_u1_wilson_action.md)
- sha256 (`lf-normalised`): `8b550b031495fbc3bd21afe930eb1a1a5dc8d3a0fd939fc3d476aec07f63ae80`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1196
- counts toward the grade: no

### Documents and data: `dag/derivations/independent/fsp-u1-wilson-action.md`

- file: [dag/derivations/independent/fsp-u1-wilson-action.md](../../../../../../dag/derivations/independent/fsp-u1-wilson-action.md)
- sha256 (`lf-normalised`): `844993a9e78ccd2e8da82091e739732a424b9b2091061a2114a8467ae9c359b6`
- cited in: node.source
- counts toward the grade: yes

## Routes

Incoming (1):

- `APP-R-FSP-U1-WILSON-ACTION` `DERIVED_LEAN`: [DS-QM063-HOLONOMY-COHERENT-INTENSITY](DS-QM063-HOLONOMY-COHERENT-INTENSITY.md) (COMPUTATIONALLY_CHECKED), [FSP-HUBBARD-PROTECTED-REPRESENTATIONS](FSP-HUBBARD-PROTECTED-REPRESENTATIONS.md) (CONDITIONAL)

Outgoing (4):

- `APP-R-FSP-SU2-ADJOINT-REAL-DET` `CONDITIONAL_ON_IMPORT`: [FSP-SU2-ADJOINT-REAL-DET](FSP-SU2-ADJOINT-REAL-DET.md) (IMPORTED_ASSUMPTION)
- `APP-R-FSP-THETA-TERM-COMPLEX-WEIGHT` `CONDITIONAL_ON_IMPORT`: [FSP-THETA-TERM-COMPLEX-WEIGHT](FSP-THETA-TERM-COMPLEX-WEIGHT.md) (IMPORTED_ASSUMPTION)
- `APP-R-FSP-WILSON-DIRAC-GAMMA5` `CONDITIONAL_ON_IMPORT`: [FSP-WILSON-DIRAC-GAMMA5](FSP-WILSON-DIRAC-GAMMA5.md) (IMPORTED_ASSUMPTION)
- `FQCD-R-FINITE-TRANSFER-MATRIX-GAP` `GAP_NO_DERIVATION`: [FQCD-FINITE-TRANSFER-MATRIX-GAP](FQCD-FINITE-TRANSFER-MATRIX-GAP.md) (OPEN)
