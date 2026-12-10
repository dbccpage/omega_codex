# NEXT-W-1 budget record, woland v002

**AuthorityEffect:** None
**authorized_by:** null

The recorded panel at `anomalon/omega_engine/woland_v001/runs/NEXT-W-1/panel.jsonl` was classified by `woland_v002`. No socket was opened and `.env` was not read. `NEXT-W-1` stays OPEN.

| State | Rows | Spend | Reservation |
| --- | --- | --- | --- |
| `Settled` | 13 | integer 0 | released |
| `OutcomeUnknown` | 2 | integer 0 | held, refund refused |
| `PreflightRefused` | 1 | integer 0 | released |

An observed HTTP status, including 200, 403, 404, 429, and 503, is `Settled` at spend 0. The two rows with no HTTP status and a timeout note stay `provider` `unknown`, `identity_source` `ambiguous`, and list both `nvidia/z-ai/glm-5.3-flash` and `gemini/gemini-3.8-flash`. The Fugu row is `PreflightRefused` because no socket was opened.

`cargo test --offline` in `src/rust/omega_engine/woland_v002` reported 6 passed. Those tests check the scripted preflight, the refused refund, integer spend 0, a float refusal, and the unpaired timeout rows.

## Claim boundary

Supports: the three v002 budget states on the recorded NEXT-W-1 rows, with the two timeout identities left unresolved.

Does not support: a new model call, a sealed receipt for the earlier calls, an indexed gap, or `N(6) = 3`.

Narrowest defensible claim: the recorded panel splits into 13 observed HTTP rows at spend 0, 2 unpaired timeouts, and 1 pre-send skip.

Next test: review this budget record, then start v003's closed eight-letter tape. v003 is not started here.
