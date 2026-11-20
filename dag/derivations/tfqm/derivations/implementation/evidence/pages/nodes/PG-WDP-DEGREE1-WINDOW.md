# PG-WDP-DEGREE1-WINDOW

Stage: [WDP](../stages/WDP.md). Status: `DEFINITION`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> A degree-1 window is (C0,C1,C2,d0,d1) of finite-dimensional spaces with a norm J; Q1 = C1/im d0; kappa1(\[h\]) = d1 h is defined exactly when d1 d0 = 0 (the window hypothesis; otherwise no kappa1 exists on Q1), H1 = ker kappa1, Phi1 = quotient defect Phi_J, Gamma2 = L1 norm of d1 h, R_cl = Gamma2/Phi1 only when Phi1 \> 0; the diagnostic classes ExactClass (Phi1 = 0), ClosedResidual (Phi1 \> 0, Gamma2 = 0), ActiveClosureFailure (Phi1 \> 0, Gamma2 \> 0) partition the (Phi1, Gamma2) pairs. \[Kernel-checked over a field for the algebra and for the abstract defect; for weighted-L1 cost on graph windows with positive weights the cost is proved to be the IsPhi defect of a definite J, so Phi1 = 0 iff the class is zero; Phi1 values on 17 integer windows are certified by verified primal/dual pairs; norms other than weighted L1 and attainment for general windows are not covered.\]

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 20
- distinct cited Lean declarations covered by a current replay receipt: 20
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

- `receipt_names_uncited_module`: a replay receipt names this node for lean4/WdpDegree1Window.lean, but the node's lean, rust and source fields do not cite it. A replay receipt names this node for a Lean module that the node does not cite itself (a citation gap; the module is counted as evidence).

## Imported structure

- Finite-dimensional real/complex vector space and norm J (assumption: declared)
- Complex/chain structure d1 d0 = 0 (assumption: window hypothesis)

## Bottleneck

The window is declared, not derived from \<\> or Real_0 (PG-GAP-GENESIS-TO-WINDOW). Existence of the attained minimum for every weighted-L1 window (strong duality) is not a Lean theorem; per-window attainment rests on verified primal/dual witnesses.

## Source status

WDP-CH04-D01/D02: degree-1 window (C0,C1,C2,d0,d1), Q1, kappa1, Phi1, Gamma2, R_cl, diagnostic classes

## Review

- PFP review: [dag/derivations/evidence/results/PG-WDP-DEGREE1-WINDOW/reviews/20261021_batch01b_audit/delivery_review_result.json](../../../../../../dag/derivations/evidence/results/PG-WDP-DEGREE1-WINDOW/reviews/20261021_batch01b_audit/delivery_review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `statement_narrowed`; prior status `DEFINITION`; qualifies for E4: yes.
  - narrowest claim: For modules over a field (the graph windows tensored with Q), kappa1 exists on Q1 = C1/im d0 exactly when d1 d0 = 0 (kernel); for graph windows with positive weights the weighted-L1 cost is the IsPhi defect of a nonnegative definite J, so Phi1 = 0 iff the class is zero (kernel); on the 17 tabulated integer windows Phi1 is the weighted-L1 minimum over rational potentials with a verified primal potential and dual vector; each (Phi1, Gamma2) pair has exactly one class: ExactClass iff Phi1 = 0, ClosedResidual iff Phi1 \> 0 and Gamma2 = 0, ActiveClosureFailure iff both are positive (the Lean diag theorems state phi != 0, equivalent for Phi1 \>= 0).
  - does not support: Any derivation of the window from Genesis admission or Real_0 (it stays a declared datum); norms other than weighted L1; non-graph d0 beyond the module-level lemmas; existence of the attained minimum for the weighted-L1 cost as a Lean theorem (attainment is part of IsPhi and is witnessed natively by x and y, but LP strong duality / minimiser existence is not formalised); complex coefficients; any meaning of Gamma2 for a non-window (representative dependent); that R_cl = Gamma2/Phi1 mixes the weighted Phi1 with the unweighted Gamma2 and so depends on the weight scale; any physical reading of the three classes.
  - next test: Prove in Lean that the weighted-L1 quotient defect of every graph window is attained (existence of a minimising potential, or strong duality for the pair of linear programs), so that the attainment clause of IsPhi becomes a theorem for the windows instead of resting on the verified primal and dual witnesses tabulated here.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean`

- file: [lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean](../../../../../../lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean)
- sha256 (`bytes`): `b5adb85d12297d203151348422a0400482d6cac0397e8fcc5381c9c8a54c9885`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_wdp.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_wdp.json) (module `Imported.WitnessedDifference.WitnessedDifference.Obstruction`): recorded sha256 `b5adb85d12297d203151348422a0400482d6cac0397e8fcc5381c9c8a54c9885` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `Repair` | yes | yes | yes | none | `#print axioms Repair` |
| `kappa` | yes | yes | yes | none | `#print axioms kappa` |

- counts toward the grade: yes

### Lean: `lean4/WdpDegree1Window.lean`

- file: [lean4/WdpDegree1Window.lean](../../../../../../lean4/WdpDegree1Window.lean)
- sha256 (`bytes`): `9da1d559e69e39b4235df28e9739536481b06944e90981b4b975683ddef5db42`
- cited in: receipt dag/derivations/evidence/lean_receipts/pfp_batch01_lean_replay.json (WdpDegree1Window)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/pfp_batch01_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pfp_batch01_lean_replay.json) (module `WdpDegree1Window`): recorded sha256 `9da1d559e69e39b4235df28e9739536481b06944e90981b4b975683ddef5db42` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build WdpDegree1Window`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `WdpDegree1Window.cost_eq` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.cost_eq` |
| `WdpDegree1Window.diag_unique` | yes | yes | yes | Quot.sound, propext | `#print axioms WdpDegree1Window.diag_unique` |
| `WdpDegree1Window.graph_phi_zero_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.graph_phi_zero_iff` |
| `WdpDegree1Window.isPhi_graph_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.isPhi_graph_iff` |
| `WdpDegree1Window.isPhi_nonneg` | yes | yes | yes | Quot.sound, propext | `#print axioms WdpDegree1Window.isPhi_nonneg` |
| `WdpDegree1Window.isPhi_of_certificate` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.isPhi_of_certificate` |
| `WdpDegree1Window.isPhi_shift` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.isPhi_shift` |
| `WdpDegree1Window.isPhi_zero_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.isPhi_zero_iff` |
| `WdpDegree1Window.kappa_descends_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.kappa_descends_iff` |
| `WdpDegree1Window.kappa_eq_zero_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.kappa_eq_zero_iff` |
| `WdpDegree1Window.kappa_not_defined_instance` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.kappa_not_defined_instance` |
| `WdpDegree1Window.ker_kappa_eq_map` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.ker_kappa_eq_map` |
| `WdpDegree1Window.ne_zero_iff_pos` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.ne_zero_iff_pos` |
| `WdpDegree1Window.ratio_class` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.ratio_class` |
| `WdpDegree1Window.tri_gamma2` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.tri_gamma2` |
| `WdpDegree1Window.tri_phi` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.tri_phi` |
| `WdpDegree1Window.weak_duality` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.weak_duality` |
| `WdpDegree1Window.wl1_definite` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms WdpDegree1Window.wl1_definite` |

- counts toward the grade: yes

### Rust: `code/rust/src/wdp/obstruction.rs`

- file: [code/rust/src/wdp/obstruction.rs](../../../../../../code/rust/src/wdp/obstruction.rs)
- sha256 (`bytes`): `30b2b590d0fb59ab9f01eb5f5ee924651ae5c2d391628a48ec57b88f3620fc29`
- cited in: record TFQ-0344 (shared), record TFQ-0349 (shared)
- note: no test is cited for this symbol; its crate is tfqm_wdp
- counts toward the grade: no

### Rust: `code/rust/src/wdp/phi1_coda_adapter.rs`

- file: [code/rust/src/wdp/phi1_coda_adapter.rs](../../../../../../code/rust/src/wdp/phi1_coda_adapter.rs)
- sha256 (`bytes`): `ccc1c500c1576faa441829e4f09d2e0787b11a61e3b5ac634e3c7defb36213b8`
- cited in: record TFQ-0349 (shared)
- note: no test is cited for this symbol; its crate is tfqm_wdp
- counts toward the grade: no

### Rust: `code/rust/src/wdp/primitive_axiomatics.rs`

- file: [code/rust/src/wdp/primitive_axiomatics.rs](../../../../../../code/rust/src/wdp/primitive_axiomatics.rs)
- sha256 (`bytes`): `2fad605eb6cc691902ba12c5a96867b669a9dc6218924b616a470283db6e076d`
- cited in: record TFQ-0344 (shared), record TFQ-0349 (shared)
- note: no test is cited for this symbol; its crate is tfqm_wdp
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0004_witnessed_difference_degree_1_window.md`

- file: [dag/derivations/06_wdp/tfq_0004_witnessed_difference_degree_1_window.md](../../../../../../dag/derivations/06_wdp/tfq_0004_witnessed_difference_degree_1_window.md)
- sha256 (`lf-normalised`): `90b898ec5d46ea81720c8342d231e26cd2161538c7d2bf7b4119fb856255fa39`
- generated view: listed, not counted
- cited in: record TFQ-0004
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0344_do_not_derive_the_degree_1_window_c0_c1_c2_d0_d1_from.md`

- file: [dag/derivations/06_wdp/tfq_0344_do_not_derive_the_degree_1_window_c0_c1_c2_d0_d1_from.md](../../../../../../dag/derivations/06_wdp/tfq_0344_do_not_derive_the_degree_1_window_c0_c1_c2_d0_d1_from.md)
- sha256 (`lf-normalised`): `11f5b3f60dbb0a3c3f4e9e14fcba8c669d29d8f1a7b8dcedb8f9b3ea0dc1c0e2`
- generated view: listed, not counted
- cited in: record TFQ-0344 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/07_l1_emergence/tfq_0349_compute_declared_phi1_and_gamma2_on_a_finite_window_and_do_not.md`

- file: [dag/derivations/07_l1_emergence/tfq_0349_compute_declared_phi1_and_gamma2_on_a_finite_window_and_do_not.md](../../../../../../dag/derivations/07_l1_emergence/tfq_0349_compute_declared_phi1_and_gamma2_on_a_finite_window_and_do_not.md)
- sha256 (`lf-normalised`): `4262832d9ac6331e38b41270b454fa615c987880a601f6b787bd3b66a1446c36`
- generated view: listed, not counted
- cited in: record TFQ-0349 (shared)
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:3301e36106cfe1fb4415d4f6218951cd83516f0a714d773fcb477ea3dce63814::TriadSignature`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- `external:sha256:67f95afb329218e2db037b98e7b7d632e0ee073156f58a6c3b03ff9a386b4702::Cochain1`

## Routes

Incoming (1):

- `PG-R-GAP-GENESIS-TO-WINDOW` `DERIVED_LEAN`: [PG-WDP-GENESIS-BRIDGE-OBLIGATIONS](PG-WDP-GENESIS-BRIDGE-OBLIGATIONS.md) (PROVED_LEAN), [PG-PRIMDIFF-AXIOMS](PG-PRIMDIFF-AXIOMS.md) (DEFINITION)

Outgoing (6):

- `OPS-R-CECH-COBOUNDARY-2` `GAP_NO_DERIVATION`: [OPS-CECH-COBOUNDARY](OPS-CECH-COBOUNDARY.md) (PROVED_PROSE)
- `PG-R-WINDOW-SEQUENCE` `DERIVED_LEAN`: [PG-WDP-QUOTIENT-EXACT-SEQUENCE](PG-WDP-QUOTIENT-EXACT-SEQUENCE.md) (PROVED_LEAN)
- `PGW-R-WDP-DEGREE-K-TORSION-BALANCE` `DERIVED_LEAN`: [PGW-WDP-DEGREE-K-TORSION-BALANCE](PGW-WDP-DEGREE-K-TORSION-BALANCE.md) (PROVED_LEAN)
- `PGW-R-WDP-DURATION-EXACTNESS-PERIOD-WITNESS` `DERIVED_PROSE`: [PGW-WDP-DURATION-EXACTNESS-PERIOD-WITNESS](PGW-WDP-DURATION-EXACTNESS-PERIOD-WITNESS.md) (DEFINITION)
- `PGW-R-WDP-EXACT-SEQUENCE-H1-Q1` `DERIVED_LEAN`: [PGW-WDP-EXACT-SEQUENCE-H1-Q1](PGW-WDP-EXACT-SEQUENCE-H1-Q1.md) (PROVED_LEAN)
- `X-R-WDP-WINDOW-TO-L1-WINDOW` `DERIVED_LEAN`: [L1-WDP-WINDOW-PHI1-GAMMA2](L1-WDP-WINDOW-PHI1-GAMMA2.md) (DEFINITION)
