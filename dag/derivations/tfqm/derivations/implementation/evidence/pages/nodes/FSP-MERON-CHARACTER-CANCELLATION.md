# FSP-MERON-CHARACTER-CANCELLATION

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The finite flip-orbit sign sum is zero when at least one meron flag is true, and is 2^k when all k flags are false. Weighted partition and observable reductions require additional orbit hypotheses.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- supplied Boolean flip-orbit model; not derived from graph switching

## Bottleneck

Supply invariant weight magnitudes, valid flip action and compatible observables before using the sign identity as a model reduction.

## Source status

Source record or explicit branch obligation; status scoped to the statement.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/FermionSign/MeronCharacter.lean`

- file: [fm/lean/Sciences/Physics/Quantum/FermionSign/MeronCharacter.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/MeronCharacter.lean)
- sha256 (`bytes`): `bde7f9bade1d62d06e66a2671dfefdbac25c1f32011d32732169bc575e168c9d`
- cited in: node.lean, record TFQ-0407
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/tensor_measurement_validation.json](../../../../../../evidence/lean_receipts/tensor_measurement_validation.json) (module `MeronCharacter`): recorded sha256 `bde7f9bade1d62d06e66a2671dfefdbac25c1f32011d32732169bc575e168c9d` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build MeronCharacter`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `compression_preserves_partition` | yes | yes | yes | Quot.sound, propext | `#print axioms compression_preserves_partition` |
| `meron_orbit_cancels` | yes | yes | yes | Quot.sound, propext | `#print axioms meron_orbit_cancels` |
| `zero_meron_orbit_positive` | yes | yes | yes | Quot.sound, propext | `#print axioms zero_meron_orbit_positive` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/fsp/README.md`

- file: [atlas/archive/papers/core/fsp/README.md](../../../../../../atlas/archive/papers/core/fsp/README.md)
- sha256 (`lf-normalised`): `9ca453eb9c1585bb7fa750b056b73593076ccabc0f676d6af721a56ed00f6c4a`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/26_fsp/tfq_0407_fsp_meron_character_cancellation.md`

- file: [dag/derivations/26_fsp/tfq_0407_fsp_meron_character_cancellation.md](../../../../../../26_fsp/tfq_0407_fsp_meron_character_cancellation.md)
- sha256 (`lf-normalised`): `367c7c35c833a44fcd588aa6774b1731b5a3653ab25f14eab3bd7b334dc9e6ec`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0407
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-FSP-MERON-CHARACTER-CANCELLATION` `DERIVED_LEAN`: [FSP-SWITCHING-NORMAL-FORM](FSP-SWITCHING-NORMAL-FORM.md) (PROVED_LEAN)

Outgoing (2):

- `APP-R-FSP-EFFICIENT-SAMPLING-OBLIGATIONS` `GAP_NO_DERIVATION`: [FSP-EFFICIENT-SAMPLING-OBLIGATIONS](FSP-EFFICIENT-SAMPLING-OBLIGATIONS.md) (OPEN)
- `APP-R-MAJ-GIN-INVOLUTION-PAIR-CANCEL` `DERIVED_LEAN`: [MAJ-GIN-INVOLUTION-PAIR-CANCEL](MAJ-GIN-INVOLUTION-PAIR-CANCEL.md) (PROVED_LEAN)
