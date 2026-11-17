# Report fibres, memory, and ranking

Side branch for checked-archive recall, shifted fibre midpoints, joint stops, memory tables, distinguishing words, and report ranking. The checked statements live in `CognitiveWarfare.ReportFibers` with an empty import closure. The unshifted width-31 midpoint stays at DER-219. Report-only acceptance stays at DER-153. The query budget stays at DER-152.

- DER-10559 records the checked-archive append and recall numerals.
- DER-10560 records the shifted fibre midpoint and the small fibre width.
- DER-10561 records the joint stop, the memory contract, and the distinguishing words.
- DER-10562 records the ranking, hold-sync, and grounded-order numerals.
- OWE-8030 keeps the large searches and the named error lists unformalized.

No new axiom is declared. The Rust check is `code/rust/tests/cw_report_fibers.rs`.