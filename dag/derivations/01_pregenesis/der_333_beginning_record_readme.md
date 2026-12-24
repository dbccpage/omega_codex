# The beginning of the Cosmos: research record

This folder holds the note of 2026-11-11 on the beginning and its first 50 steps, the check
file the note was written against, the slice proposal, and the script that registered the
slice. One part of it is registered: the Lean statements of sections 1 to 3 of the note are
DER-333, module `fm/lean/WitnessedDifference/Beginning.lean`, page `../06_wdp/notes/wdp_beginning.md`.
The rest is a research record and is not in the DAG.

| File | What it is |
|---|---|
| `FIRST_50_STEPS.md` | The note. Revised from the draft of 2026-11-11 for this repository: Lean names are those of the registered module, the header states what is registered, and sections 6 to 8 were rewritten. The table of 50 steps, its tags and its citations are as drafted. |
| [CosmosBeginningChecks.lean](../../../../../fm/lean/Handoffs/CosmosBeginning/CosmosBeginningChecks.lean) | The check file of the draft, byte for byte. 30 theorems, namespace `CosmosBeginning`. Imports `WitnessedDifference.PointedInitiality` (DER-102). It is not in `lakefile.toml` and has no receipt; DER-333 is its registered form. |
| `evidence/CosmosBeginningChecks.axioms.txt` | The axiom report recorded with the draft: 24 with no axioms, 6 with `Quot.sound`. |
| `SLICE_PROPOSAL.md` | The proposal for the slice, byte for byte, agreed as proposed on 2026-11-11. It was written before registration and says "next unused id"; the id taken is DER-333. |
| `slice/beginning_register.py` | The registration script that was run for DER-333. A record, not a template. |

## What the note is and is not

The note orders 50 steps after the beginning and cites existing nodes for each. The order is
a reading. It adds no edge between existing DAG nodes, and its tags (ADMIT, FORCED, TIE,
PRICED) are the note's own and are not DAG statuses. `Forced` in the note has the definition
given in the module: a fact holds in every model of a bill. No minimum is claimed, two-ness
is the host's, no occurrence is produced from inside, and nothing is an operational
specification or a performed witnessing.

`tests/test_first_50_steps_note.py` binds the note to the repository: rows 1 to 50 and the
tag counts, every DAG id, every backticked Lean name (a repository declaration, or on one of
two short lists in the test with the reason), every name cited with a node id against that
node's Lean file, and the numbers quoted from the receipt of DER-333.

## Differences between the check file and the registered module

- `qRel`, `endS`, `endT` and `glue` are those of DER-331 and are not restated.
- `ownEnds_irrefl` is not carried: it is `quiver_irrefl_iff` with `own_ends_noloop` of DER-331.
- `ownEnds_oneway` is carried as `own_ends_asymm`, for every occurrence sort.
- `ownEnds_glue_id` and `ownEnds_supported` are spelled `own_ends_glue_id` and
  `own_ends_supported`.
- Six controls are added: `support_can_fail`, `collapse_not_rehousing`, `oneOcc_iso_d2`,
  `bill_leaves_open`, `succ_step_raises`, `loop_step_not_oneway`.
- The docstring of the check file names `second_occurrence_not_forced`. No statement of
  that name is in the file; its statements are `third_not_forced` and
  `second_edge_not_forced`, and both are carried.

## Check run on 2026-11-11

On main `b163f83` with this slice, Lean 4.33.0, after `lake build WitnessedDifference.Beginning`:

```text
lake env lean research/cosmos_beginning/CosmosBeginningChecks.lean      exit 0
```
