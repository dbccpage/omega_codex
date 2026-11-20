# PGW-GO-LEFTOVER-UNBOUNDEDNESS

Stage: [GENESIS](../stages/GENESIS.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The tenth derivation records a leftover with each change in a side ledger and keeps the ninth's state model; the sixteenth admits the recorded leftover back into the state. The feedback does not terminate: remove-then-admit is a two-change cycle at every state with an assertion, and a term added and identified away is one at every state with a term, while the ninth's add-then-remove is not a cycle. In Lean, if Reach16 s t n holds from a well-formed state with a term then Reach16 s t (2k + n) holds for every k (Reach16.unbounded), and ara reaches itself in 2k changes by removing and admitting for every k (admit_remove_unbounded), so the lengths of sequences reaching a result are unbounded.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Unbounded lengths of sequences reaching a result, not an unbounded set of results; the fewest changes to a result stays its potential (ledger D3), and nothing here is a claim about time or physical recurrence.

## Source status

genesis_ongoing paper/sixteenth/claim_ledger.md D9; lean4/Sixteenth/Reach.lean

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/Imported/GenesisOngoing/Sixteenth/Reach.lean`

- file: [lean4/Imported/GenesisOngoing/Sixteenth/Reach.lean](../../../../../../lean4/Imported/GenesisOngoing/Sixteenth/Reach.lean)
- sha256 (`bytes`): `0cd4d9c04cb208b88a2c86a80658f6c43ef3ac95886f0eb1c1c921a3f1e856eb`
- cited in: node.lean, node.source, record TFQ-0482
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json) (module `Imported.GenesisOngoing.Sixteenth.Reach`): recorded sha256 `0cd4d9c04cb208b88a2c86a80658f6c43ef3ac95886f0eb1c1c921a3f1e856eb` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/GenesisOngoing/Sixteenth/Reach.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `Reach16.unbounded` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Reach16.unbounded` |
| `admit_remove_unbounded` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms admit_remove_unbounded` |

- counts toward the grade: yes

### Python: `atlas/finite_obstruction_calculus/genesis_ongoing/code/sixteenth/reach.py`

- file: `atlas/finite_obstruction_calculus/genesis_ongoing/code/sixteenth/reach.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0482
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/genesis_ongoing/paper/sixteenth/claim_ledger.md`

- file: `atlas/finite_obstruction_calculus/genesis_ongoing/paper/sixteenth/claim_ledger.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/02_genesis/tfq_0482_go_leftover_unboundedness.md`

- file: [dag/derivations/02_genesis/tfq_0482_go_leftover_unboundedness.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0482_go_leftover_unboundedness.md)
- sha256 (`lf-normalised`): `a912d29cac38c3b23dcb770a703a9791342842a8a17cad0b5e80760861ad8615`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0482
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:eebe0e22e9fe941ee23747636ea5b160f75f6f5d3da3cbee14fc7212fc150be1:38`

## Absences recorded by the TFQ records

- TFQ-0482 rust: the H3V7N5QF package holds no Rust

## Routes

Incoming (1):

- `PGW-R-GO-LEFTOVER-UNBOUNDEDNESS` `DERIVED_LEAN`: [PGW-GO-ADMISSION-GATE](PGW-GO-ADMISSION-GATE.md) (DEFINITION)

Outgoing (2):

- `APP-R-COMP-C4-UNBOUNDED-SUPPLY-IMPORT` `CONDITIONAL_ON_IMPORT`: [COMP-C4-UNBOUNDED-SUPPLY-IMPORT](COMP-C4-UNBOUNDED-SUPPLY-IMPORT.md) (IMPORTED_ASSUMPTION)
- `PGW-R-GO-H1-CANCELLATION-EXCESS` `DERIVED_LEAN`: [PGW-GO-H1-CANCELLATION-EXCESS](PGW-GO-H1-CANCELLATION-EXCESS.md) (PROVED_LEAN)
