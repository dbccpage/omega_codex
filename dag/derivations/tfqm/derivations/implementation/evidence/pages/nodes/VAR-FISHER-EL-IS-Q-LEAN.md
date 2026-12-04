# VAR-FISHER-EL-IS-Q-LEAN

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> In any commutative ring with derivations (Lean core only, the setting of fm/lean/Math/Analysis/ClassicalActionWave.lean), let rho = a*a with a*ai = 1 (so rhoi = ai*ai is 1/rho) and let k be a constant (D k = 0 for each derivation D). The Euler-Lagrange expression of the Fisher density k (D rho)^2 / rho, written fisherEL D k rho rhoi = -(k (D rho)^2 rhoi^2) - D(2 k (D rho) rhoi) and summed over the derivations in two and three dimensions, equals -4 k Lap(a) ai, where Lap(a) is D D a, Dx Dx a + Dy Dy a, or Dx Dx a + Dy Dy a + Dz Dz a. With k = hbar^2/8m (Smolin eq. 31) the right side reads -(hbar^2/2m) Lap(sqrt rho)/sqrt rho, Bohm's Q of eq. 52; that reading (4 * 1/8 = 1/2) is arithmetic over the reals and is not stated in Lean, where 2 need not be invertible and Q is not defined.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 4
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

F-EL (open, layer CS): fisherEL is the formula dL/drho - sum_c D_c(dL/d(D_c rho)) written out by hand; that it is the functional derivative of the integral, with boundary terms dropped, is admitted, not proved. The identification of -4 k Lap(a) ai with Q is not a Lean statement: fisher_el_eq_q, fisher_el_eq_q2, fisher_el_eq_q3 and fisher_variation_is_bohm_potential carry no hypothesis 8 k = h^2 mi, and Q needs 1/2 in the ring. F-RING (open, layer CS): sqrt(rho) and 1/rho are ring elements with supplied laws, and a*ai = 1 means rho has no zeros, so nodal states are not covered. Nothing here touches the passage from the finite variety of eq. 9 to eq. 31, which is VAR-SMOLIN-LARGE-N-ADMISSIONS. Ledger: dag/derivations/evidence/least_action/variety_fisher/admissions.json.

## Source status

lean4/VarietyFisher.lean compiled with Lean 4.35.0 (Lean core only); fisher_variation_is_bohm_potential, fisher_el_eq_q, fisher_el_eq_q2 and fisher_el_eq_q3 report only propext, Classical.choice and Quot.sound. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json. Six false variants are rejected (dag/derivations/evidence/least_action/variety_fisher/mutations).

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/VarietyFisher.lean`

- file: [lean4/VarietyFisher.lean](../../../../../../lean4/VarietyFisher.lean)
- sha256 (`bytes`): `61bef10822a5ba91973da47fa96abc069a75fa416bcdd77d12e6039d6c1a1bd6`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/least_action_lean_replay.json (VarietyFisher), record TFQ-2648
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `VarietyFisher`): recorded sha256 `61bef10822a5ba91973da47fa96abc069a75fa416bcdd77d12e6039d6c1a1bd6` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `VarietyFisher`): recorded sha256 `61bef10822a5ba91973da47fa96abc069a75fa416bcdd77d12e6039d6c1a1bd6` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build VarietyFisher`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `VarietyFisher.fisher_el_eq_q` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyFisher.fisher_el_eq_q` |
| `VarietyFisher.fisher_el_eq_q2` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyFisher.fisher_el_eq_q2` |
| `VarietyFisher.fisher_el_eq_q3` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyFisher.fisher_el_eq_q3` |
| `VarietyFisher.fisher_variation_is_bohm_potential` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyFisher.fisher_variation_is_bohm_potential` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2648_var_fisher_el_is_q_lean.md`

- file: [dag/derivations/20_continuum_interface/tfq_2648_var_fisher_el_is_q_lean.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2648_var_fisher_el_is_q_lean.md)
- sha256 (`lf-normalised`): `3f297160c05ea77972c169c77ab7abd06175f260ae8fa87814533c8f6340968e`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2648
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/lean_receipts/least_action_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json)
- sha256 (`lf-normalised`): `b6756a2ddbb905122d7b48aac6c6795689055af955801f89c1e3b0e87993413a`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/variety_fisher/admissions.json`

- file: [dag/derivations/evidence/least_action/variety_fisher/admissions.json](../../../../../../dag/derivations/evidence/least_action/variety_fisher/admissions.json)
- sha256 (`lf-normalised`): `f52ac164ce8717fcb4ea2ffdc58ade5801b4f715498e42482395195a160564e7`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:1506.02938`

## Routes

Incoming (1):

- `VAR-R-FISHER-EL-IS-Q-LEAN` `DERIVED_LEAN`: [VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL](VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):

