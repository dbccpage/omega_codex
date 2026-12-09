FAMILY: left_tail
# Candidate 5: R1 host-term accounting and master C_left_tail bill minimality of U0

Freeze this text as `claim_v1` for Stage 1 Problem 5. No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Master comparison class `C_left_tail` (14 bills)

Extend the `DER-804` (`Yardstick.lean`) interpretation preorder to a finite, explicitly typed 14-bill R1 syntax (`LeftTailCandidate` in Lean, `LeftTailBill` in Rust) over `S0_lean_core_host` covering all five Stage 1 candidate families:
- `B_trivial` (`trivial`, cost `(0, 0)`, verdict `RefutedCountermodel`): `AtMostOne X` (one-point / empty collapse bill, term cost `0` beyond `S0_lean_core_host`);
- `B_apart_prop` (`cand1ApartProp`, cost `(1, 1)`, `RefutedCountermodel`), `B_apart_type` (`cand1ApartType`, cost `(1, 2)`, `RefutedCountermodel`), and `B_apart_tight` (`cand1ApartTight`, cost `(1, 1)`, `ConstructivelyInterprets`);
- `B_partner_rel` (`cand2PartnerRel`, cost `(1, 2)`, `RefutedCountermodel`), `B_partner_unique` (`cand2PartnerUnique`, cost `(1, 1)`, `RequiresChoicePrice`: recovers `Ends` under `DecidableEq`, while uniform `Type`-valued reconstruction extracts `UniqueChoiceBool`), and `B_partner_func` (`cand2PartnerFunc`, cost `(1, 2)`, `ConstructivelyInterprets`);
- `B_local_bundle` (`cand3LocalBundle`, cost `(1, 2)`, `RefutedCountermodel`) and `B_local_trivial_holonomy` (`cand3LocalTrivialHolonomy`, cost `(1, 2)`, `ConstructivelyInterprets`);
- `B_one_mark_step` (`cand4OneMarkRewrite`, cost `(1, 2)`, `RefutedCountermodel`) and `B_two_word_orbit` (`cand4TwoWordOrbit`, cost `(1, 2)`, `ConstructivelyInterprets`);
- `B_U0` (`u0Floor`, cost `(1, 0)`, `ConstructivelyInterprets`): `Ends X` (`swap : X -> X`, `invol`, `free`, `oneOrbit`) and `B_U0_field_eliminated` (`u0FieldEliminated`, cost `(1, 0)`, `ConstructivelyInterprets`: `EndsNoInvol X` where involutivity is derived at zero extra field cost by `DER-801`);
- `B_oriented` (`orientedInitial`, cost `(1, 2)`, `ConstructivelyInterprets`: `localBill` / pointed-initial `d2`, adding a selected end plus `DecidableEq X`).

Freeze the two-component cost measure `(twoness_rank, extra_price_count)` on `C_left_tail`:
1. `twoness_rank in {0, 1}`: `0` if satisfiable on `Unit` (`AtMostOne`), `1` if every model embeds `Bool` (`Two X`, holding on borrowed two-ness `U0_free_single_orbit` / `S1_off_diagonal_pair_witness`);
2. `extra_price_count : Nat`: count of additional unretired R1/R2 terms or logical/structural prices beyond `S0_lean_core_host + U0_free_single_orbit` (`0` for `B_trivial`, `B_U0`, and `B_U0_field_eliminated`; `1` for `B_apart_prop`, `B_apart_tight`, and `B_partner_unique`; `2` for `B_apart_type`, `B_partner_rel`, `B_partner_func`, `B_local_bundle`, `B_local_trivial_holonomy`, `B_one_mark_step`, `B_two_word_orbit`, and `B_oriented`).

## Claim LT5

Establish or refute in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Two-ness floor invariant:** Every bill in `C_left_tail` that constructively interprets `B_U0` fails on `Unit` and forces `Two X` (`twoness_rank = 1`), so zero bills with `twoness_rank = 0` interpret `B_U0`.
2. **Non-interpretation and choice price on weaker candidates:** None of `B_apart_prop`, `B_apart_type`, `B_partner_rel`, `B_local_bundle`, or `B_one_mark_step` interprets `B_U0` (`RefutedCountermodel` witnessed by explicit finite countermodels in Lean core), while uniform `Type`-valued reconstruction from `B_partner_unique` without `FunctionalPartner` or `DecidableEq` extracts `UniqueChoiceBool` (`RequiresChoicePrice`).
3. **Minimality of `U0` in `C_left_tail`:** Among all bills in `C_left_tail` with verdict `ConstructivelyInterprets`, `B_U0` (`u0Floor`) and `B_U0_field_eliminated` (`u0FieldEliminated`) achieve the strict minimum `(twoness_rank, extra_price_count) = (1, 0)`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), encode the 14-bill `C_left_tail` table, model-satisfaction matrix across the canonical test fixtures (`Unit`, `Bool` swap, `Tri` 2-fibre, `K_{1,2}`, `K_{2,2}`, `C_3` twisted bundle, `1-mark` growing step, pointed `d2`), and constructive verdict table, checking row-for-row agreement with `LeftTailMinimality.lean`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit R1 ledger verdict (`U0_free_single_orbit` recorded as `NEEDED` in `C_left_tail`); a `statement500` summary; and one required JSON record block.
