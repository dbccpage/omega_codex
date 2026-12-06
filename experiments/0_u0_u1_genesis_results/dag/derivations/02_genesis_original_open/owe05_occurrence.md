# OWE-05 occurrence from the received mark

AuthorityEffect: None.

- Status: **resolved only on a supplied occasion and both directed performances**. The byte-only reading stays **blocked**.
- Derived from the bytes, a grammar-relative parse, or an MSS-N `raw_glyphs` accept: no
- Review: `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original/01_review_mark_and_reader.md`

The bytes `3c 3e` and a grammar-relative parse do not supply an actor, an occasion, or both directed performances. The free-orbit comparison on `{0,1}` is an extra term and is not a reading of the mark.

Task: supply the occurrence on which two parties can each record the other’s act. Comparison class: readers given only the two bytes, against readers also given both directed performances on a named occasion. Cost measure: the number of additional supplied records beyond the byte report. On the supplied reading that count is the named occasion plus each directed performance. For both directed performances the additional-record count is 3, and that count is positive. The byte report alone does not meet the task.

Supplied reading: `occurrence_reading` in `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original/open_owe05.py`. The caller hands in a named occasion and both directed performances. The function does not recover them from the mark. Each party’s record of the other’s act is the performance directed toward that party. When those two records name the same occasion and the two performances are mutual, the records agree on that reciprocal pair and the supplied reading is resolved.

Byte-only reading: `occurrence_from_bytes`. A live history and a replay history share the report of `<>` and differ on the acts, so a decoder of that report does not separate them. That reading stays blocked.

Free orbit: `free_orbit_verdicts` computes the comparison on `{0,1}` and does not treat those verdicts as a reading of the mark.
