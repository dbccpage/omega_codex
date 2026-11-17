# Map: H3V7N5QF@e38945d paper/thirteenth through paper/twentyfifth

Pin: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`. Source tree read-only. No clone, download, lake, or cargo. No file in either tree was modified.

Counts: files 39, carried 26, partial 0, absent 0, reference-only 13, do-not-import 0, deletion blockers 0.

Criterion: a `paper.md` or `claim_ledger.md` is carried when the atlas archive file was opened and its newline-normalized text equals the pin. That is an archive of the file, not a Lean reconstruction. Lean and DAG coverage is partial inside those archived files and is listed under highest-value claims, not as a second status. A wave-report mention was not treated as carried. `change_log.md` is a log. IdentificationUndo (tenth/twelfth) was not mapped.

Archive root, abbreviated `ARC`: `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/`.

| source path | one-line role | status | omega path(s) opened | DAG ids | destination | deletion blocker |
|---|---|---|---|---|---|---|
| paper/thirteenth/paper.md | Coarser writing forgets which relation asserted (C-C1 chosen; C-C2 unchosen). Sections 0–10. | carried | ARC/thirteenth/paper.md (text-identical) | | atlas | no |
| paper/thirteenth/claim_ledger.md | Ledger D3–D6, D8–D12; computed K; open O1 bounds, O2 preimage count up to rewriting. | carried | ARC/thirteenth/claim_ledger.md (text-identical) | | atlas | no |
| paper/thirteenth/change_log.md | Process log. Claims live in the paper and ledger. | reference-only | ARC/thirteenth/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/fourteenth/paper.md | Leftover is a writing that is not an assertion (C-F1; C-F2 tag unchosen). Sections 0–10. | carried | ARC/fourteenth/paper.md (text-identical) | | atlas | no |
| paper/fourteenth/claim_ledger.md | Ledger D3–D12; open O1 bounds, O2 Lean `Step9 → LeftWriting`. | carried | ARC/fourteenth/claim_ledger.md (text-identical) | | atlas | no |
| paper/fourteenth/change_log.md | Process log. | reference-only | ARC/fourteenth/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/fifteenth/paper.md | Reaching a result does not admit it (C-A1; C-A2 tag unchosen). Sections 0–10. | carried | ARC/fifteenth/paper.md (text-identical) | | atlas | no |
| paper/fifteenth/claim_ledger.md | Ledger D3–D12; open O1 bounds, O2 Lean `Step9 → Admission`. | carried | ARC/fifteenth/claim_ledger.md (text-identical) | | atlas | no |
| paper/fifteenth/change_log.md | Process log. | reference-only | ARC/fifteenth/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/sixteenth/paper.md | Recorded leftover feeds back (C-R1). Sections 0–14. O3 carrying sufficiency is section 13. | carried | ARC/sixteenth/paper.md; `lean4/WitnessedDifference/FeedbackRecordCost.lean`; `lean4/WitnessedDifference/FeedbackRecordReach.lean` (both cite `lean4/Sixteenth/`, not this markdown); `dag/derivations/08_succession/owe_26_feedback_record_carrying_criterion_sufficiency.md` | OWE-26 | atlas | no |
| paper/sixteenth/claim_ledger.md | Ledger C-R1–C-R3, D1–D14, K1–K10, N1–N4; open O1–O6 (O3 sufficiency, O4 diagonal mass, O6 `rename16`). | carried | ARC/sixteenth/claim_ledger.md; same Lean files as the paper; OWE-26 node | OWE-26 | atlas | no |
| paper/sixteenth/change_log.md | Process log. | reference-only | ARC/sixteenth/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/seventeenth/paper.md | `xrx` not forbidden and still obstructed (M1/M2, A-replace/A-perform). Sections 0–10. Open O2–O5. | carried | ARC/seventeenth/paper.md; `lean4/WitnessedDifference/ObstructionReadings.lean` (cites `lean4/Seventeenth/`, not this markdown) | | atlas | no |
| paper/seventeenth/claim_ledger.md | Ledger C2–C8, D1–D10, K1–K5, N1–N2; open O2–O5. D5 attainment is not the lower bound alone. | carried | ARC/seventeenth/claim_ledger.md; ObstructionReadings.lean as above | | atlas | no |
| paper/seventeenth/change_log.md | Process log. | reference-only | ARC/seventeenth/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/eighteenth/paper.md | A different writing is a different result. Sections 0–7. Open O1 closed form, O2 nameless return. | carried | ARC/eighteenth/paper.md | | atlas | no |
| paper/eighteenth/claim_ledger.md | Ledger C1–C2, D1–D4, K1–K3; open O1–O2. D2 is three distinct writings. | carried | ARC/eighteenth/claim_ledger.md | | atlas | no |
| paper/eighteenth/change_log.md | Process log. | reference-only | ARC/eighteenth/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/nineteenth/paper.md | Identification in one chosen assertion (P1 chosen, P2 kept). Sections 1–7. Open O1 closed form for 68 and 19. | carried | ARC/nineteenth/paper.md | | atlas | no |
| paper/nineteenth/claim_ledger.md | Rows N1–N13, O1. N8 one-term unreachable; N11 global identification refuted; N13 term count does not fall. | carried | ARC/nineteenth/claim_ledger.md | | atlas | no |
| paper/nineteenth/change_log.md | Process log. | reference-only | ARC/nineteenth/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/twentieth/paper.md | Fewest total changes first (O1 order vs O2 cap). Sections 1–8. Section 7 records no separate open row; W11 is the no-shorter-return claim. | carried | ARC/twentieth/paper.md; ObstructionReadings.lean (cites `lean4/Twentieth/Order.lean`, not this markdown) | | atlas | no |
| paper/twentieth/claim_ledger.md | Rows W1–W11. W6 additions are not the round; W7 that claim refuted; W11 derived from base bounds plus a census. | carried | ARC/twentieth/claim_ledger.md; ObstructionReadings.lean as above | | atlas | no |
| paper/twentieth/change_log.md | Process log. | reference-only | ARC/twentieth/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/twentyfirst/paper.md | An obstructed change is refused (R1). Sections 1–7. Section 6 says nothing is left open. | carried | ARC/twentyfirst/paper.md | | atlas | no |
| paper/twentyfirst/claim_ledger.md | Rows Z1–Z9. Z5 refusal closure equals the base inside 3 terms and 12 rounds; Z6 and Z7 refuted; no open row. | carried | ARC/twentyfirst/claim_ledger.md | | atlas | no |
| paper/twentyfirst/change_log.md | Process log. | reference-only | ARC/twentyfirst/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/twentysecond/paper.md | Pairs asserted in both relations taken out. Sections 0–11. Open O1–O3 (D11–D15 not in Lean). | carried | ARC/twentysecond/paper.md; `lean4/WitnessedDifference/PairExcessCost.lean`; `lean4/WitnessedDifference/GaugeCostDistance.lean` (seed-22 swap and rewrite) | | atlas | no |
| paper/twentysecond/claim_ledger.md | Ledger C-inh, C-J1–C-J3, C-X, C-R, D1–D16, K1–K9, N1–N11; open O1–O3. | carried | ARC/twentysecond/claim_ledger.md; PairExcessCost.lean cites this path for C-inh; `dag/derivations/09_information/der_88_pair_excess_exact_change_minimum.md` | DER-88 | atlas | no |
| paper/twentysecond/change_log.md | Process log. | reference-only | ARC/twentysecond/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/twentythird/paper.md | Raising on the twenty-second carrier. Sections 0–11. Open O1–O4. Paper D7 includes single-term raisings up to three terms. | carried | ARC/twentythird/paper.md; GaugeCostDistance.lean (cites this paper’s D7, not the path); `dag/derivations/09_information/der_97_gauge_cost_n_plus_least_shift_sum.md` | DER-97 | atlas | no |
| paper/twentythird/claim_ledger.md | Ledger C-H1–C-H3, C-J2/C-J3, C-X, C-E, C-R, D1–D17, K1–K9, N1–N10; open O1–O4. | carried | ARC/twentythird/claim_ledger.md; GaugeCostDistance.lean; DER-97 node | DER-97 | atlas | no |
| paper/twentythird/change_log.md | Process log. Four lines rename the plan file. | reference-only | ARC/twentythird/change_log.md (same rename, four lines) | | archive-bytes | no |
| paper/twentyfourth/paper.md | Filled terms. Sections 0–11. Open O1–O4. Readings C-F1–C-F4, C-I1–C-I3. | carried | ARC/twentyfourth/paper.md; `lean4/WitnessedDifference/FilledMarkCost.lean` (cites `lean4_core/Twentyfourth/`, not this markdown) | | atlas | no |
| paper/twentyfourth/claim_ledger.md | Ledger D1–D17, K1–K9; open O1–O4. D3b is the which-terms record gap. D16 is the unchosen readings. | carried | ARC/twentyfourth/claim_ledger.md; FilledMarkCost.lean | | atlas | no |
| paper/twentyfourth/change_log.md | Process log. | reference-only | ARC/twentyfourth/change_log.md (one token rewritten) | | archive-bytes | no |
| paper/twentyfifth/paper.md | Filled triples that balance. Sections 0–11. Open O1–O5. D6 four-term converse and D7 rank are paper claims. | carried | ARC/twentyfifth/paper.md; FilledMarkCost.lean (seed 25 fill/cost/reach); `lean4/WitnessedDifference/TriangleBlindness.lean`; `dag/derivations/09_information/der_98_triangle_blindness_and_cone_deciding_sets.md` | DER-98 | atlas | no |
| paper/twentyfifth/claim_ledger.md | Ledger D1–D17, K1–K11, N1–N10; open O1–O5. D7 rank `C(n−1, 2)` is paper plus `cone_decides`. | carried | ARC/twentyfifth/claim_ledger.md; TriangleBlindness.lean; FilledMarkCost.lean; DER-98 node | DER-98 | atlas | no |
| paper/twentyfifth/change_log.md | Process log. | reference-only | ARC/twentyfifth/change_log.md (one token rewritten) | | archive-bytes | no |

## Highest-value absent or partial claims

No file in scope is absent. The prose is already in the atlas archive. These are reconstruction gaps inside carried files. They are not deletion blockers under the rule used here.

- Thirteenth through fifteenth have no Omega Lean home. Highest rows: thirteenth D3 (coarser writing determines the finer one iff nothing is asserted) and D12 / O2 (C-C2 count 25 against 101; preimage count up to rewriting still open); fourteenth D12 (C-F2: one-term state is three results; `tagged_cost_fails` is a route of length 3, an upper bound, and the minimum is computed); fifteenth D12 (C-A2 admitted tag costs 2, same upper-bound shape). FeedbackRecordCost is a different system and was not treated as a restatement.
- Nineteenth has no Omega module. N8 (no sequence reaches the one-term state), N13 (term count does not fall), N9 (68 and 19 inside 3 terms and 12 rounds), and O1 (closed form) are archive-only.
- Twenty-first Z5 (refusal exploration matches the base closure: 109 and 20 results, refusals equal obstructed attempts) is a finite computation. The paper’s section 6 says nothing is left open because Z9 reuses the base lower bound. ObstructionReadings has `refusal_does_not_enter` on one state and does not cite this paper. DER-95 was opened and does not cite the markdown, so it is not in the table.
- Sixteenth O3 (carrying-criterion sufficiency) is the owed node OWE-26. Already in FeedbackRecordCost / FeedbackRecordReach (DER-144 and DER-145 were opened; those nodes do not cite this markdown): potential minimum, mass never falls, one-way `ara16`, two-change cycles. Not in Lean: O3 sufficiency, O4 diagonal mass, O6 `rename16`, D7 one-term closed form, C-R2/C-R3 (D14). OWE-35 exists for a totals map and does not cite this markdown.
- Seventeenth D5 attainment for every loop-free well-formed target with `a = 0` and `b ∈ {0, 1}` is explicitly not carried in ObstructionReadings (`fewest_changes17_A/B`). The lower bounds and the two targets `cleared` and `oneTerm` are carried. D10 (no last round) is not a theorem. O2–O4 stay open. OWE-41 is the owed attainment node; its file does not contain `paper/`, so the id is not in the table.
- Eighteenth D2 (`given_ne_bra`, `swapped_ne_given`, `swapped_ne_bra`) is not in Omega. C2 (letter supply grows; sample 13800 at 25 letters) is not carried. O2 (nameless return from four terms) stays open. Census figures are not this paper.
- Twentieth W6 is partly in ObstructionReadings as `additions_diverge` via `lean4/Twentieth/Order.lean`, not via this paper. W2–W5, W8, and W10 are census. W11’s lower bound is carried; the equality “recorded round = base cost” is not.
- Twenty-second core cost is DER-88 (`n + Σ \|excess\|`, parity, plain reachability, has-a-term criterion). PairExcessCost states that generated sameness, `Swap`, `Rename`, `Merge`, and `Undo` are not carried; GaugeCostDistance carries seed-22 exchange and rewriting. Still paper-only: D11 orbit formula, D12 one shortest sequence, D14–D15 readings, O1–O3. Ledger D11 omits the zero case that the paper states. Quote: `` `one(0) = 1`, `one(t) = 2`, `two(0) = 1`, `two(t) = 4t(t² + 2)/3 + [t even]·t` `` (`paper/twentysecond/paper.md`).
- Twenty-third DER-97 carries `cost3_iff`, `fewest_two_iff`, `four_single_terms_do_not_find_the_fewest`, and `fewest_iff_no_set_lowers`. The node does not claim that single-term raisings find the fewest with at most three terms (paper D7). D5(c) three-term closed form, D8 record well-definedness, D14 counts, and O1 (cost at four or more terms) stay paper or computed.
- Twenty-fourth FilledMarkCost carries told-iff, additive cost, and `i2_unfills` as a witness only. Not carried there: `record23_does_not_show_which` (D3b), `fillLoops_same` (C-F3), reading C-I3, `Step24.cost_le`, `Step24.not_same24`, exchange, and the count formulas D10 and D15.
- Twenty-fifth DER-98 carries blindness and `cone_decides` on integer tables, forward-only at four terms. The node says the four-term converse exists on paper and is not carried (ledger D6). D7’s general rank `C(n−1, 2)` is paper (O2). FilledMarkCost does not carry seed-25 `Balance`, `Blind`, `Map`, or `Record`, nor D16’s unchosen readings. O1 and O4 are inherited from the twenty-third.

## Assumptions

- Text-identical archive counts as carried. SHA-256 differed on every pair because the pin uses CRLF and the archive uses LF. After newline normalization, all 13 `paper.md` and all 13 `claim_ledger.md` files matched. Every `change_log.md` matched except the plan-file name `CLAUDE.md` rewritten to `run_contract.md` (one line, four lines in the twenty-third log).
- DAG ids are listed only where the opened node, or the Lean file that node names, cites the paper. DER-95, DER-144, DER-145, DER-148, DER-165, OWE-35, and OWE-41 were found and were not put in the table because those nodes do not cite these markdown paths.
- `destination` is atlas for archived claim prose and archive-bytes for logs. No Rust check was opened. No file was marked do-not-import: none is fenced off the mathematical claim.

## Files not opened

- Every scoped markdown file was opened (headings, ledger rows, open sections, and a full-text comparison). The long narrative of seeds 22–25 was not read paragraph by paragraph.
- Not opened: `evidence/`, `code/`, `lean4/`, and `lean4_core/` of the clone; Omega scripts named only in the prior ledger (`check_obstruction_readings_census.py`, `check_pair_excess_counts.py`).
- Archive files opened directly with the reader, not only by hash: thirteenth, sixteenth, seventeenth, twenty-second, twenty-third, and twenty-fifth titles. The other archive copies were compared in full by text.

## Unresolved questions

- Whether GitHub deletion should treat the `CLAUDE.md` → `run_contract.md` log rewrite as a byte gap. It is not a claim, ledger, or proof sentence, so it is not a deletion blocker here.
- Whether a later import should reconstruct thirteenth–fifteenth and nineteenth at all. Nothing in Omega cites those papers.
- OWE-26 remains open. Archiving the sixteenth paper does not discharge it.
