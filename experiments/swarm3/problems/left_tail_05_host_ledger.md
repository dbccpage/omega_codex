FAMILY: left_tail
# Candidate 5: R1 host-term accounting and master C_left_tail bill minimality of U0

Freeze this text as `claim_v1` for Stage 1 Problem 5. No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Pre-frozen master comparison class `C_left_tail`

Extend the `DER-804` (`Yardstick.lean`) interpretation preorder to a finite, explicitly typed R1 bill syntax `LeftTailBill` over `S0_lean_core_host` covering all five Stage 1 candidate families:
- `B_trivial`: `AtMostOne X` (one-point / empty collapse bill, term cost `0` beyond `S0_lean_core_host`);
- `B_apart_prop` (`W0Prop`), `B_apart_type` (`W0Type`), and `B_apart_tight` (`W0Prop + Tight`);
- `B_partner_rel` (`RelPartner`), `B_partner_unique` (`RelPartner + PartnerUnique`), and `B_partner_func` (`RelPartner + PartnerUnique + FunctionalPartner`);
- `B_local_bundle` (`LocalTwoBundle` over a finite cycle graph) and `B_local_trivial_holonomy` (`LocalTwoBundle` with zero cycle parity);
- `B_one_mark_step` (unrestricted one-mark word step) and `B_two_word_orbit` (two-word invariant exchange);
- `B_U0`: `Ends X` (`swap : X -> X`, `free : forall x, swap x != x`, `oneOrbit : exists a, forall x, x = a \/ x = swap a`, where involutivity is derived at zero extra field cost by `DER-801`);
- `B_oriented` (`localBill` / pointed-initial `d2`, which adds a selected end plus `DecidableEq X`).

Freeze the two-component cost measure `(twoness_rank, extra_price_count)` on `C_left_tail`:
1. `twoness_rank in {0, 1}`: `0` if satisfiable on `Unit` (`AtMostOne`), `1` if every model embeds `Bool` (`Two X`, holding on borrowed two-ness `U0_free_single_orbit` / `S1_off_diagonal_pair_witness`);
2. `extra_price_count : Nat`: count of additional unretired R1/R2 terms or logical/structural prices required beyond `S0_lean_core_host + U0_free_single_orbit` to interpret `B_U0` without quotienting or choice (e.g. `Tight`, `PartnerUnique`, `UniqueChoice` / `UniqueChoiceBool`, `DecidableEq`, `M2_indexed_context_family` + cycle holonomy, `M3_step_history_dynamics` + orbit subtype).

## Claim LT5

Establish or refute in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Two-ness floor invariant:** Every bill in `C_left_tail` that interprets `B_U0` under `AtMostOne`-preserving constructions (`DER-804` / `DER-12100`) fails on `Unit` and forces `Two X` (`twoness_rank = 1`), so zero bills with `twoness_rank = 0` interpret `B_U0`.
2. **Non-interpretation by weaker candidates:** None of `B_apart_prop`, `B_apart_type`, `B_partner_rel`, `B_local_bundle`, or `B_one_mark_step` interprets `B_U0` without adding its missing price (`Tight`, `PartnerUnique + FunctionalPartner`, zero holonomy, or two-word invariant restriction), witnessed by explicit finite countermodels in Lean core.
3. **Minimality of `B_U0` in `C_left_tail`:** Among all bills `B` in `C_left_tail` that interpret `B_U0`, `B_U0` (and its field-eliminated `DER-801` presentation without redundant `invol`) achieves the strict minimum `extra_price_count = 0` at `twoness_rank = 1`, while `B_oriented` (`localBill`) costs `extra_price_count >= 1` (`selected end + DecidableEq`, priced at `UniqueChoiceBool` per object in `DER-803` and `BinarySelection` uniformly in `DER-800`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), encode the finite `C_left_tail` bill table, model-satisfaction matrix across the canonical test fixtures (`Unit`, `Bool` swap, `Tri` 2-fibre, `K_{1,2}`, `K_{2,2}`, `C_3` twisted bundle, `1-mark` growing step), and interpretation preorder, checking that `B_U0` is the unique minimum-cost `U0`-interpreting class in `C_left_tail`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit R1 ledger verdict (`OPEN` count unchanged at `74 -> 74`, `U0_free_single_orbit` recorded as `NEEDED` in `C_left_tail`); a `statement500` summary; and one required JSON record block.
