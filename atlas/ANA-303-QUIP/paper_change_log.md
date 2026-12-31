# QUIP Change Log

**AuthorityEffect:** None.

| Date | Change |
| --- | --- |
| 2026-12-30 | First draft (0.1.0), with 12 Lean theorems, the Rust modules and the pilot runner. No live model results. |
| 2026-12-30 | Correction to the plan: the even-cycle test covers yes/no claims only. Open answers use the agreement-chain test, because three mutually exclusive answers form an odd triangle without any fault. |
| 2026-12-30 | Correction to the plan: the published CLAMBER file has 3,202 rows, not about 12,000. |
| 2026-12-30 | 0.1.1, after review of PR 1889. Protected facts are whole statements, not word counts. Items with contradictory verdicts fail. Duplicate items are refused. Each paid call reserves its worst-case cost first. |
| 2026-12-30 | 0.1.2. Section 3.1 recovers the archived 364-dimensional recipe from saved runs, reports its entropy error and tests what it can see. The pilot scorer can compare each measure with question length. |
| 2026-12-30 | 0.1.3. Pilot results in Section 9. Hidden reasoning is off for the judge call, a change made after the first run lost 23 of 48 items at the token limit. |
| 2026-12-31 | 0.1.4. Section 9.1: ten code-construction prompts, design differences between answers, and a sharpened rerun with known-answer tests. |
| 2026-12-31 | 0.1.5. Section 9.2: two long unstructured prompts, with and without a list of their asks. |
| 2026-12-31 | 0.1.6, after review of PR 1889. The spending reservation counts the prompt. Model-written code is compiled and run only in a sandbox. The known-answer test is committed. Pilot rows record their terms and pair verdicts, and a rating must be a whole number. Full Lean build and mutation results added. |
