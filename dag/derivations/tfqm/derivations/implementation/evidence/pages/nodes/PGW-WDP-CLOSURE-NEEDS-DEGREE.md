# PGW-WDP-CLOSURE-NEEDS-DEGREE

Stage: [WDP](../stages/WDP.md). Status: `DEFINITION`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Given d₁: C¹ → C² from a finite 2-cell structure, the closure diagnostic Γ(δ) = J₂(d₁δ) descends to Q¹ exactly when d₁d₀ = 0 on the admissible repairs if J₂ is a norm (for a seminorm, exactly when im(d₁d₀) ⊆ ker J₂): necessity by comparing a repair with the zero representative, sufficiency by linearity. Otherwise K = d₁d₀ is itself a typed curvature or composition defect, calling Q¹ cohomology while K ≠ 0 is an error, and none of the window results of §§4.8–4.11 applies. WDP-CH04-D01 makes the d₁d₀ = 0 certificate part of the degree-1 window: automatic on the simplicial nerve route, verified for any hand-declared pair; degree_one_window multiplies the exact matrices and refuses a nonzero product with CERTIFICATE_MISMATCH.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 1
- distinct cited Lean declarations covered by a current replay receipt: 1
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- Declared d₁ from a finite 2-cell structure and closure norm J₂ (assumption)

## Bottleneck

A typing rule for the window; it does not select which d₁ to declare, and a zero K does not derive the window from Genesis admission (TFQ-0344).

## Source status

WDP monograph §4.4 closure requires another degree; §4.7 WDP-CH04-D01 certificate

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean`

- file: [lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean](../../../../../../lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean)
- sha256 (`bytes`): `b5adb85d12297d203151348422a0400482d6cac0397e8fcc5381c9c8a54c9885`
- cited in: node.lean, record TFQ-0545
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_wdp.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_wdp.json) (module `Imported.WitnessedDifference.WitnessedDifference.Obstruction`): recorded sha256 `b5adb85d12297d203151348422a0400482d6cac0397e8fcc5381c9c8a54c9885` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `kappa_well_defined` | yes | yes | yes | none | `#print axioms kappa_well_defined` |

- counts toward the grade: yes

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/obstruction.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/obstruction.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0545
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0545_wdp_closure_needs_degree.md`

- file: [dag/derivations/06_wdp/tfq_0545_wdp_closure_needs_degree.md](../../../../../../dag/derivations/06_wdp/tfq_0545_wdp_closure_needs_degree.md)
- sha256 (`lf-normalised`): `6d40fea471b84f8979cbe779ae6a0f62bdfcdaafbe124477368438e2d301d1db`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0545
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:f444bcaa3ae162d185a3a8a21cf0b59606958107ac5510e84015090750d5c3cc:330-337`

## Absences recorded by the TFQ records

- TFQ-0545 rust: no tfqm_wdp Rust check of the window-level composition defect K = d1 d0; the Python degree_one_window carries it

## Routes

Incoming (1):

- `PGW-R-WDP-CLOSURE-NEEDS-DEGREE` `DERIVED_PROSE`: [PGW-WDP-GRAPH-COCHAIN-HOST](PGW-WDP-GRAPH-COCHAIN-HOST.md) (DEFINITION)

Outgoing (0):

