# Map: H3V7N5QF@e38945d paper base through twelfth

Source pin: `dbccpage/H3V7N5QF` `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Clone (read-only): `C:\Users\a343o\AppData\Local\Temp\H3V7N5QF-e38945d`.
Omega: `C:\Users\a343o\source\repos\omega_codex`. No tree was modified except this report. No clone, download, lake, or cargo.

Scope: `paper/paper.md`, `paper/claim_ledger.md`, `paper/change_log.md`, and the same three files under `paper/second` through `paper/twelfth` (36 files). Later seeds were not in scope.

## Counts

| | |
|---|---|
| files | 36 |
| carried | 24 |
| partial | 0 |
| absent | 0 |
| reference-only | 12 |
| do-not-import | 0 |
| deletion blockers | 0 |

Carried means the atlas file was opened and its claim text matches the pin after newline normalization (pin CRLF, atlas LF). Lean and DAG nodes reconstruct slices only. A wave-report mention was not treated as a carrier. `TFQ-0593` was opened and does not cite `paper/eleventh`, so it is not listed.

## File table

| source path | one-line role | status | omega path(s) opened | DAG ids | destination | deletion blocker |
|---|---|---|---|---|---|---|
| `paper/paper.md` | First seed: `arb`, no `xrx`, four changes; readings, proofs, exploration, open list | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/paper.md`; `lean4/WitnessedDifference/IdentificationObstruction.lean` | DER-87 | atlas | no |
| `paper/claim_ledger.md` | Ledger G1–G14, C1–C9, D1–D12, K1–K8, R1–R7, N1–N7, O1–O6 | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/claim_ledger.md`; `lean4/WitnessedDifference/IdentificationObstruction.lean` | DER-87 | atlas | no |
| `paper/change_log.md` | Process log; atlas item 1 says `run_contract.md` where the pin says `CLAUDE.md` | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/change_log.md` | — | atlas | no |
| `paper/second/paper.md` | Three changes, no removal; carrying maps, containment, split monotonicity | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/second/paper.md`; `lean4/WitnessedDifference/CarryingMapObstruction.lean`; `dag/derivations/08_succession/owe_38_split_number_clique_size_lower_bound.md` | DER-147, OWE-38 | atlas | no |
| `paper/second/claim_ledger.md` | Ledger D1–D15, K-rows, R-rows, N1–N10; open O1–O5 (O3 is the merging if-direction of D12) | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/second/claim_ledger.md`; `lean4/WitnessedDifference/CarryingMapObstruction.lean` | DER-147, OWE-38 | atlas | no |
| `paper/second/change_log.md` | Process log; same `CLAUDE.md` to `run_contract.md` substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/second/change_log.md` | — | atlas | no |
| `paper/third/paper.md` | Two additions only; containment, unique length, one-way reach | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/third/paper.md`; `lean4/WitnessedDifference/AdditiveReachContainment.lean` | DER-149 | atlas | no |
| `paper/third/claim_ledger.md` | Ledger D1–D16, K1–K10, R1–R14, N1–N10; open O1–O5 (O5 sequence-count formula) | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/third/claim_ledger.md`; `lean4/WitnessedDifference/AdditiveReachContainment.lean` | DER-149 | atlas | no |
| `paper/third/change_log.md` | Process log; same filename substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/third/change_log.md` | — | atlas | no |
| `paper/fourth/paper.md` | Counted assertions, additions only; containment extends the third seed | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/fourth/paper.md`; `lean4/WitnessedDifference/AdditiveReachContainment.lean` | DER-149 | atlas | no |
| `paper/fourth/claim_ledger.md` | Ledger D1–D18, K1–K10, R1–R15, N1–N12; open O3–O6 (O1 closed by this seed) | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/fourth/claim_ledger.md`; `lean4/WitnessedDifference/AdditiveReachContainment.lean` | DER-149 | atlas | no |
| `paper/fourth/change_log.md` | Process log; same filename substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/fourth/change_log.md` | — | atlas | no |
| `paper/fifth/paper.md` | Counted assertions plus removal and identification; cost returns with destroyed givens | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/fifth/paper.md` | — | atlas | no |
| `paper/fifth/claim_ledger.md` | Ledger D1–D19, K1–K10, R1–R13, N1–N15; open O2–O7 (O7 is D8(iv) and D14 exactness) | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/fifth/claim_ledger.md` | — | atlas | no |
| `paper/fifth/change_log.md` | Process log; same filename substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/fifth/change_log.md` | — | atlas | no |
| `paper/sixth/paper.md` | Nothing forbidden; loops allowed; fifth cost fails once a loop is asserted | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/sixth/paper.md` | — | atlas | no |
| `paper/sixth/claim_ledger.md` | Ledger D1–D19, K1–K10, R-rows, N1–N15; open O2, O3, O5–O7 (O6 is the max-reading cost with `bra`) | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/sixth/claim_ledger.md` | — | atlas | no |
| `paper/sixth/change_log.md` | Process log; same filename substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/sixth/change_log.md` | — | atlas | no |
| `paper/seventh/paper.md` | Empty beginning, one counted relation; fewest changes equals size | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/seventh/paper.md`; `lean4/WitnessedDifference/TwoRelationChangeCost.lean` | DER-99 | atlas | no |
| `paper/seventh/claim_ledger.md` | Ledger D1–D15, K1–K10, R1–R10, N1–N10; open O1–O3 | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/seventh/claim_ledger.md`; `lean4/WitnessedDifference/TwoRelationChangeCost.lean` | DER-99 | atlas | no |
| `paper/seventh/change_log.md` | Process log; same filename substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/seventh/change_log.md` | — | atlas | no |
| `paper/eighth/paper.md` | `arb` plus a second relation `s`; cost is the sixth cost of `r` plus the `s` total | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/eighth/paper.md`; `dag/derivations/08_succession/owe_42_two_relation_cost_additivity_with_given_names.md`; `dag/derivation_dag.json` DER-99 statement | OWE-42 | atlas | no |
| `paper/eighth/claim_ledger.md` | Ledger D1–D15, K1–K10, R1–R10, N1–N10; open O1–O4 (O3 includes D4(iv); O4 is a beginning that asserts `s`) | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/eighth/claim_ledger.md`; `dag/derivations/08_succession/owe_42_two_relation_cost_additivity_with_given_names.md` | OWE-42 | atlas | no |
| `paper/eighth/change_log.md` | Process log; same filename substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/eighth/change_log.md` | — | atlas | no |
| `paper/ninth/paper.md` | Empty beginning, two relations; fewest changes equals size, not the sum of the two seventh costs | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/ninth/paper.md`; `lean4/WitnessedDifference/TwoRelationChangeCost.lean` | DER-99 | atlas | no |
| `paper/ninth/claim_ledger.md` | Ledger D1–D17, K1–K10, R1–R12, N1–N13; open O1–O4 (O3 includes D15 and the non-product count) | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/ninth/claim_ledger.md`; `lean4/WitnessedDifference/TwoRelationChangeCost.lean` | DER-99 | atlas | no |
| `paper/ninth/change_log.md` | Process log; same filename substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/ninth/change_log.md` | — | atlas | no |
| `paper/tenth/paper.md` | Leftover after each change; chosen reading C-L1 keeps the ninth cost | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/tenth/paper.md`; `lean4/WitnessedDifference/IdentificationUndo.lean`; `dag/derivations/08_succession/owe_36_leftover_classification_totality.md` | DER-146, OWE-36 | atlas | no |
| `paper/tenth/claim_ledger.md` | G15, C-L1, C-L2, D3–D12, K1–K3; open O1–O3 (O1 discharged in DER-146; O2 swap identity not) | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/tenth/claim_ledger.md`; `lean4/WitnessedDifference/IdentificationUndo.lean` | DER-146, OWE-36 | atlas | no |
| `paper/tenth/change_log.md` | Process log; same filename substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/tenth/change_log.md` | — | atlas | no |
| `paper/eleventh/paper.md` | A writing may collide letters without identifying terms; determination is rectangle-constant multiplicity | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/eleventh/paper.md` | — | atlas | no |
| `paper/eleventh/claim_ledger.md` | G16, C-W1, C-W2, D3–D6, D8–D12, K1–K3, R1–R2; open O1–O2 | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/eleventh/claim_ledger.md` | — | atlas | no |
| `paper/eleventh/change_log.md` | Process log; same filename substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/eleventh/change_log.md` | — | atlas | no |
| `paper/twelfth/paper.md` | Identification keeps a per-relation record; chosen reading C-M1 keeps the ninth cost | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/twelfth/paper.md`; `lean4/WitnessedDifference/IdentificationUndo.lean` | DER-146 | atlas | no |
| `paper/twelfth/claim_ledger.md` | G17, C-M1, C-M2, D3–D6, D8–D12, K1–K3; open O1–O2 | carried | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/twelfth/claim_ledger.md`; `lean4/WitnessedDifference/IdentificationUndo.lean` | DER-146 | atlas | no |
| `paper/twelfth/change_log.md` | Process log; same filename substitution | reference-only | `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/paper/twelfth/change_log.md` | — | atlas | no |

## Highest-value reconstruction gaps

These rows are archived in the atlas. Omega still lacks a Lean statement. They are not file-level absent or partial, and they are not deletion blockers.

- `paper/claim_ledger.md` D9 and O3. The ledger says every finite legal state with a term is a result "names anywhere", while the evidence cell limits the Lean names to `a = 0`, `b = 1` or `a = b = 0`, and O3 leaves rewriting commutation open in Lean. DER-87 states the loop criterion (`identification_obstructed_iff`, `only_removal_restores` from a loop witness only). It does not state `reach_by_edits`, the exact first-seed minimum D8, or the K1–K2 counts. DER-95 was opened and is the seventeenth-seed carrier, not this paper. Quote: `Every finite legal state with at least one term, names anywhere, is a result under either beginning`.
- `paper/second/claim_ledger.md` D12 / O3. DER-147 carries the only-if half (`Reach.carries`) and split monotonicity (`split_mono`). The if-direction when the carrying map merges terms is not stated. OWE-38 is a clique lower bound the second paper does not state; D13 there is monotonicity only.
- `paper/fourth/claim_ledger.md` D17 and D18. DER-149 carries counted containment, unique length, and no return. It does not carry the two-term closed form (binomial sequence counts, round-100 census) or the `bra`-once bijection between the two anchored beginnings. Its statement leaves the up-to-writing clause uncarried.
- `paper/fifth/claim_ledger.md` D19 and O7, and `paper/sixth/claim_ledger.md` D19 and O6. No Omega Lean file cites these papers. The fifth paper claims the max reading of identification preserves results, cost, and reachability. The sixth paper says that claim does not survive once `bra` is given, and O6 says that cost is not computed. Neither witness nor the D8(iv) raise-by-one rule is in Omega. Which ledger is right was not decided here.
- `paper/eighth/claim_ledger.md` D4. DER-99's statement records `costA8_eq` and `reach8_iff_r` as not carried. OWE-42 owes that named-given additivity and the reach-by-`r`-part criterion. The eighth census and the non-product count (D10) are not ported.
- `paper/ninth/claim_ledger.md` D4 is the slice DER-99 carries (fewest changes equals size; cost adds as one part's minimum plus the other total; not the sum of the two seventh costs). Not carried: D11's two-term closed form, D15's max reading, D16's exchange symmetry (named as open in the DER-99 statement), and the K-counts.
- `paper/tenth/claim_ledger.md` D12 (C-L2) and O2. DER-146 discharges tenth O1 / D8 (`undone_identify_iff_bare`) and states C-L1 for addition, removal, and identification. It says restoration by two or more changes (C-L2) is not stated. OWE-36 owes totality of the three-outcome classification, not the tagged-result cost (3 against size 1) and not the swap identity O2.
- `paper/eleventh/claim_ledger.md` D3–D5 and D12. No Lean file under `lean4/` cites `Eleventh` or `paper/eleventh`. Omega lacks the rectangle-constancy criterion, the injective-writing theorem, and the C-W2 tagged count. `TFQ-0593` / `Descent.lean` is a generic fiber-constancy theorem and was not used as a carrier.
- `paper/twelfth/claim_ledger.md` D12 (C-M2). DER-146 cites `lean4/Twelfth/Step.lean` only for the empty-record restoration and the between-assertion non-restoration (D4). The recorded-tag system (six results within the bound; tagged cost 3 against size 1) is not stated.

## Assumptions

- Full-text comparison covered all 36 files. Papers and ledgers match the atlas after turning CRLF into LF. The twelve change logs match except that every pin occurrence of `CLAUDE.md` is `run_contract.md` in the atlas (9 lines in the root log, 3 in the second, 1 in each later log). Those logs are reference-only: the mathematical choices they record are in the matching papers and ledgers.
- File status "carried" is the atlas archive, not a claim that Lean restates every row. DAG ids are only nodes whose statements or prose were opened and that name these seeds.
- DER-95, DER-144, and DER-145 were seen in `derivation_dag.json` and left off this table. They reconstruct the seventeenth and sixteenth seeds, which are outside this slice.
- The prior ledger `dag/derivations/integration/legacy_2026-11-09/ledgers/H3V7N5QF_ledger.md` was read as a map of gaps. It was not treated as a carrier of the paper files.

## Files not opened

- `paper/thirteenth` through `paper/twentyfifth`, `prompt/`, `evidence/`, `code/`, and `lean4/` of the legacy tree.
- Omega education inventory `education/6_genesis_foundations/genesis_ongoing.md`, except the line that points at the H3V ledger. It was not used as a carrier.
- Rust checks. No `derivation_dag.json` hit named `paper/fifth`, `paper/sixth`, `paper/seventh`, or `paper/eleventh`.

## Unresolved questions

- Whether the twelve pin change-log bytes, which still say `CLAUDE.md`, must be stored before GitHub deletion. They are not deletion blockers under the rule used here. The atlas already has the substituted logs, and the claim text is in the matching papers.
- Fifth D19 and sixth D19 disagree on the max reading once `bra` is given. No Omega node decides it.
- Tenth O1 is discharged by DER-146 on a list carrier. The legacy ledger at the pin still marks O1 open. That is a status difference, not a missing archive.
