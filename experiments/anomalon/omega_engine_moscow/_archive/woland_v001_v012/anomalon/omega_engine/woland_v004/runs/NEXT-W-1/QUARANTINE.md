# Woland v004 quarantine run

**AuthorityEffect:** None
**authorized_by:** null

Offline run of the local debug executables. No model call, no socket, and no prompt template load. `.env` was not read. `connect.py` checked 17 calls against `connect_manifest.json` and reported ok. `cargo test --offline --locked` on `src/rust/omega_engine/woland_v004/Cargo.toml` reported 10 passed.

## Mining

v001 `mine-operads` on the recorded NEXT-W-1 traces returned the three recorded ids, in this order:

- `op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e`
- `op_7b56f58e6743300c26d146e07aa6146a2fcd86c0c0670e7730bd64c7b68733b9`
- `op_97f2f4a6ee01dd786c7ea39c686b3043efd36dfb513b732e8cd3356c50cad546`

v001 `mine-operads` on `attachment_trace.json` returned `op_dbb295b2e7391546d24ea194534d6cf131434b0a8098369a3802b5eb1c685b60`.

v002, v003, and v004 return `unknown command: mine-operads`. They emit no operad id for that command. This run does not establish cross-version mining equivalence. `NEXT-W-1` stays OPEN. This record does not state `N(6) = 3`.

## Connection

v002 `budget` `settle` at integer spend 0 returned state `Settled` and `spend_microusd` 0. That state is the budget string stored on the v004 calls.

v003 `tape` `mine` of the eight glyphs returned `op_0cb858847960969e455bc647353c815573fb6daf9437c61772794f69916e9e9f`. `leave_recorded` still returned the three NEXT-W-1 rows with `tape` null and `attached` false.

v004 `quarantine` `record` with pattern match, danger match, and `danger_independent` all true, severity `HIGH`, and those three pins wrote one row. Status is `CANDIDATE`. The quarantine id is `op_37f98b057720938a51c4591fd2e53afb77958e6bd2d9c5dbb896582b0df76dcd`. The same conjunction at severity `LOW` also has status `CANDIDATE`, with id `op_b81df8c7d094c260b467fd1ab79875b05979d88b576bf39b264ee27152c47096`.

Signal 2 alone, severity `HIGH`, and Signal 2 alone, severity `CRITICAL`, wrote no row. `lockdown_selected` is false on both. Pattern alone, and both signals with `danger_independent` false, also wrote no row. The checker requires `row` null on every call that does not write a quarantine row. A written row is accepted only when its three pins, status `CANDIDATE`, signal flags, severity, and quarantine id agree. The id is recomputed from the returned row.

A both-signals call with a bad operad id, a bad tape id, or a budget state outside the three v002 names was refused before a row. Each refusal says `quarantine_written=false` and `lockdown_selected=false`. `historical_rows_updated` is false. `OBS-11` stays OPEN. `CHAL-12` stays OPEN and is not this row.

## Revisions

v001 and v002 source revision `9eaab0dad50a3e6357452515cb1575e5a39ee203`. v003 source revision `94fe5fbdafd4e017acf8611b9e60d489a10e3531`. v004 source revision `ebbc6e3037de4c011420b0c44d49736005c0c586`. Source digests are in `connect_manifest.json`. The checker resolves each revision as a commit and compares that commit's crate sources with the recorded digest. Before the calls, it runs `cargo build --offline --locked` for each of the four crates. A binary hash is not a pass/fail check.

## Claim boundary

Supports: the v001 reproduction of the three recorded operad ids, the v004 `CANDIDATE` row for the two-signal conjunction tied to the attachment operad, the retained `Settled` state, and the eight-glyph tape id, and the no-row result for Signal 2 alone.

Does not support: cross-version mining equivalence, a lockdown status, a change to v001 antibodies, a tape written onto the three recorded rows, a closed `OBS-11`, or a mathematical result about those operads.

Narrowest defensible claim: v001 still returns the three recorded ids, and v004 writes a `CANDIDATE` quarantine row only when the pattern signal and an independent danger signal both match. The replay accepts that row only when its pins, status, signals, severity, and quarantine id agree, and it accepts a negative call only when the row is null.

Next test: v005, the prompt genome split. Not started here. EIS and PCIV are later and are not started here.
