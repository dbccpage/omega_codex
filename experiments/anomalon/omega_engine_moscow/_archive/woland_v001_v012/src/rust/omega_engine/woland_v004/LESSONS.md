# Lessons carried into woland v004

**AuthorityEffect:** None
**authorized_by:** null

v004 adds one capability: a quarantine row next to the v001 antibodies. The row is written only when a pattern signal and an independent danger signal both match. Signal 2 alone does not select a lockdown status, including when severity is `HIGH` or `CRITICAL`. The written status is `CANDIDATE`. v005 through v010 stay unbuilt. EIS and PCIV are not this version. This file is not a V1.0RC.

## Carried

- v001 validate, canon, mine, screen, and receipt stay in `woland_v001`. The antibody screen stays regex or `field_equals`. This crate does not edit it.
- v002 budget states stay in `woland_v002`. This crate stores a caller-supplied state string after checking that it is `PreflightRefused`, `OutcomeUnknown`, or `Settled`. It does not reclassify a panel and does not re-measure inherited counts.
- v003 tape commands stay in `woland_v003`. This crate checks that a tape id has the `op_` plus 64 lowercase hex shape. It does not mine letters and does not write a tape onto the three NEXT-W-1 rows.
- `authority_effect` stays `None`. `authorized_by` stays null.
- `OBS-11` stays OPEN. `CHAL-12` stays OPEN and is not this row. `RQ-WOL-04`, `DX1`, `OBS-03`, and `OBS-04` stay OPEN.
- The reference names `TWO_SIGNAL_COLLAPSE` and `DIAGNOSTIC_ONLY` are not statuses of this row. Severity does not choose a second status.
- `NEXT-W-1` stays OPEN. This version does not state `N(6) = 3`.
- A prompt template is not loaded. No model is called. No socket is opened. `.env` is not read.

## Left where they were

- The v001 screen still matches the clean panel before the failing witness.
- The three validated NEXT-W-1 operads stay in their own records. A quarantine row cites the ids the caller supplies. `historical_rows_updated` stays false.
- The scheduler merge and production signing stay unassigned.
- EIS and PCIV stay unbuilt.

## Claim boundary

Supports: the conjunction row at status `CANDIDATE`, the Signal 2 alone no-row result, and a refusal when the operad id, the tape id, or the budget state fails its shape check.

Does not support: Signal-2-alone lockdown, an antibody rule added to v001, a closed `OBS-11`, or cross-version mining equivalence.

Narrowest defensible claim: v004 writes a quarantine row only for the two-signal conjunction, that row's status is `CANDIDATE`, and Signal 2 alone selects no lockdown status.

Next test: v005, one genome record, one causal edge that refuses a self-edge, and one retrieved precedent at causal weight zero. That version is not started here.
