FAMILY: left_tail
# Candidate 2: symmetric partner relation without function form

Freeze this text as `claim_v1` for Stage 1 Problem 2. No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Pre-frozen comparison class `C_partner`

Work on a single carrier `X : Type` in Lean 4.33.0 core (`S0_lean_core_host`), comparing function-first `Ends X` (`U0`) against relation-first symmetric partner presentations `RelPartner X` under same-carrier constructions with zero choice principles unless explicitly billed. A relation-first presentation lies strictly left of `U0` in `C_partner` only if `U0` interprets it together with explicit extra terms, it fails to interpret `U0` on a finite countermodel without those extra terms, and its own supplied terms retire at least one `OPEN` R1 term (`S0_lean_core_host` or `U0_free_single_orbit`) rather than splitting `U0` into weaker relational pieces plus choice or uniqueness prices.

Define a symmetric irreflexive covering partner relation `RelPartner X` on `X : Type` without a `swap : X -> X` field:
- `partner : X -> X -> Prop`
- `irrefl : forall x, not (partner x x)`
- `symm : forall x y, partner x y -> partner y x`
- `total : forall x, exists y, partner x y`
- `oneOrbit : exists a : X, forall x : X, x = a \/ partner a x`

Define two separate strengthening clauses on `RelPartner X`:
1. `PartnerUnique R : Prop := forall x y z : X, R.partner x y -> R.partner x z -> y = z`
2. `FunctionalPartner R : Type := { swap : X -> X // forall x, R.partner x (swap x) }`

## Claim LT2

Establish or refute each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Forward forgetful map from `U0`:** Every `e : Ends X` induces `R : RelPartner X` via `partner x y := (y = e.swap x)` together with both `PartnerUnique R` and `FunctionalPartner R`.
2. **Exact recovery with uniqueness plus functional witness:** Given `R : RelPartner X`, `PartnerUnique R`, and `s : FunctionalPartner R`, the map `s.val` satisfies freeness (`forall x, s.val x != x`), single-orbit coverage (`exists a, forall x, x = a \/ x = s.val a`), and involutivity (`forall x, s.val (s.val x) = x`, matching `DER-801`), rebuilding `Ends X` with zero choice. Under `[DecidableEq X]` (or `UniqueChoice`), `RelPartner X` plus `PartnerUnique R` already yields `Nonempty (Ends X)`.
3. **Multi-partner countermodel (`K_{2,2}` on size 4):** On `Bool x Bool` (size `4`), the complete bipartite relation `partner u v := (u.1 != v.1)` satisfies `RelPartner (Bool x Bool)` (irreflexive, symmetric, total, and covered from `(false, false)` via equality or partner relation? Check carefully: in `K_{2,2}`, `(false, true)` is neither equal to `(false, false)` nor a `K_{2,2}`-partner of `(false, false)`, whereas on `Tri` (`n = 3`) `K_{1,2}` with hub `t0` related to `t1` and `t2` satisfies `irrefl`, `symm`, `total`, AND `oneOrbit` from `t0`, while on `Bool x Bool` the relation `partner u v := u != v` (`K_4`) or two-hop orbit coverage `(exists a, forall x, x = a \/ partner a x \/ exists y, partner a y /\ partner y x)` admits `K_{2,2}`). Test BOTH one-step star coverage (`K_{1,2}` at `n = 3` and `K_4` at `n = 4`) and two-step bipartite orbit coverage (`K_{2,2}` at `n = 4`), showing `PartnerUnique` fails and `Ends X` is uninhabited on every carrier of size `3` or `4`? Wait: check `Ends (Bool x Bool)`! `Bool x Bool` has free involutions (`(x, y) |-> (!x, y)`), which have TWO orbits, NEVER one orbit! Verify in Lean core that `Ends Tri` and `Ends (Bool x Bool)` are both uninhabited!
4. **R1 ledger consequence:** Every `RelPartner X` already forces `exists a b : X, a != b` (hence injective `Bool -> X`), so dropping function form splits `U0` into relational coverage + `PartnerUnique` + functional extraction (`UniqueChoice` or `DecidableEq`) without retiring `S0_lean_core_host` or borrowed two-ness.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), exhaustively enumerate all binary relations `partner` on `{0, ..., n - 1}` for `n = 0..=4`:
- count symmetric irreflexive total relations with one-step star coverage (`exists a, forall x, x = a \/ partner a x`), two-step connected coverage, and `PartnerUnique`,
- verify `K_{1,2}` at `n = 3`, `K_{2,2}` and `K_4` at `n = 4`, and check that `RelPartner + PartnerUnique` holds only at `n = 2` (count `1`, matching the unique unordered pair on two points).

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit R1 ledger verdict; a `statement500` summary; and one required JSON record block.
