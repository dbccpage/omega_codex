# NEXT-W-1 tape attachment

**AuthorityEffect:** None
**authorized_by:** null

v003 was run offline on two fixtures. No socket was opened. `.env` was not read. The v001 panel counts were not re-measured. `NEXT-W-1` stays OPEN. This note does not state `N(6) = 3`.

## Recorded operads

`leave_recorded` read no panel file. It returned the three operad ids already printed in `anomalon/omega_engine/woland_v001/runs/NEXT-W-1/ANALYSIS.md`. Each row has `tape` null and `attached` false because the stored stages are `PROPOSE` and `CHECK`, which are stage names. v003 does not invent letters for them. The earlier as-recorded host id `op_93a089022dc45e78e4576e96da6af66d288326f034f97ba3a3faf36ecef5df6b` is outside this attachment.

| operad_id | stages | tape |
| --- | --- | --- |
| `op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e` | PROPOSE | none |
| `op_7b56f58e6743300c26d146e07aa6146a2fcd86c0c0670e7730bd64c7b68733b9` | PROPOSE | none |
| `op_97f2f4a6ee01dd786c7ea39c686b3043efd36dfb513b732e8cd3356c50cad546` | PROPOSE, CHECK | none |

`obs_04` on this record is OPEN. `live_motif_edited` is false. `inherited_counts_remeasured` is false.

## Separate letter fixture

A fixture of the eight glyphs mined id `op_0cb858847960969e455bc647353c815573fb6daf9437c61772794f69916e9e9f`. The same id is returned when the fifth token is the word `Lambda` instead of `Λ`. The stored glyph is `Λ`. `machine.py` still stores `Lambda`. That file was not edited.

The fixture `["CP"]` exited 1 with `MOTIF_CP_BEFORE_MINING operad_id_emitted=false`. No tape id is in that error. The fixture `["Z"]` exited 1 with `CLOSED_ALPHABET token=Z operad_id_emitted=false`. A mine body that also carries `operad_id` or `prompt_template_id` exits 1 with `extra property` and returns no tape id. The digest field on a successful mine is `tape_id`. The hash prefix and the eight-glyph digest are unchanged.

## Explicit attachment

`leave_recorded` does not read a caller-supplied mined record. A separate `attach` call stores three caller-supplied pieces: the source `operad_id`, the `tape_id` of the validated letters, and the evidence string. The fixture for that call is `attachment.json`. Its source id is `op_dbb295b2e7391546d24ea194534d6cf131434b0a8098369a3802b5eb1c685b60`, from `attachment_trace.json` mined by v001. That trace is one PROPOSE from Prompt to Receipt. It is not one of the three rows above. Those rows stay `tape` null. The attached tape id is the eight-glyph fixture `op_0cb858847960969e455bc647353c815573fb6daf9437c61772794f69916e9e9f`.

## Claim boundary

Supports: the recorded stage-name operads carry no tape, a separate legal letter fixture receives one `tape_id`, and an explicit attachment keeps that tape id beside a caller-supplied source operad id.

Does not support: a new model call, a tape written onto those three operad ids by `leave_recorded`, a closed `OBS-04`, or a count of mutually unbiased bases.

Narrowest defensible claim: v003 left the three recorded NEXT-W-1 rows without a tape because their stages are not letters from the closed eight, and a tape id is associated with a source operad id only when the caller supplies that id, the letters, and the evidence.

Next test: v004 after review. Not started here.
