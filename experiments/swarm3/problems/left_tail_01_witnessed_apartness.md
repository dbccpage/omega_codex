FAMILY: left_tail
# Candidate 1: witnessed apartness in Type with no carrier Eq in the signature

Freeze this text as `claim_v1` for Stage 1 Problem 1. No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Pre-frozen comparison class `C_apart`

Work on a single carrier `X : Type` in Lean 4.33.0 core (`S0_lean_core_host`), with same-carrier definitional constructions only (no quotient carrier change and no choice principles unless explicitly billed as extra terms). Pre-frozen term cost order on `R1`: a candidate `W` lies strictly left of `U0` in `C_apart` only if (i) every `U0` model on `X` yields a `W` model on `X` together with explicit extra terms whose addition to `W` rebuilds `Ends X`, (ii) an explicit Lean core countermodel on a finite carrier satisfies `W` while `Ends X` is uninhabited, and (iii) `W` retires at least one `OPEN` R1 term (`S0_lean_core_host` or borrowed two-ness `U0_free_single_orbit` / `S1_off_diagonal_pair_witness`) rather than trading or adding terms.

Define `Type`-witnessed apartness on `X : Type` with zero occurrences of carrier `Eq` in the structure fields:
- `Apart : X -> X -> Type`
- `irrefl : forall x, Apart x x -> Empty`
- `symm : forall x y, Apart x y -> Apart y x`
- `Same (x y : X) : Prop := Apart x y -> Empty`

Compare two single-orbit extensions on `X` whose fields likewise omit carrier `Eq`:
1. `W0Prop X`: adds `swap : X -> X`, `apartSwap : forall x, Apart x (swap x)`, `returnSame : forall x, Same (swap (swap x)) x`, and propositional coverage `oneOrbit : exists a : X, forall x : X, Same x a \/ Same x (swap a)`.
2. `W0Type X`: adds a witnessed pair `a b : X`, `w : Apart a b`, `Type`-sum cotransitivity `cotrans : forall x y, Apart x y -> forall z, Sum (Apart x z) (Apart z y)`, and two-fibre exclusion `twoFibre : forall z, Apart a z -> Apart z b -> Empty`.

Let `Tight` on `Apart` be `forall x y : X, Same x y -> x = y`.

## Claim LT1

Establish or refute each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Decomposition of `U0` through `W0Prop`:** Every `e : Ends X` builds `W0Prop X` together with `Tight`, and every `W0Prop X` satisfying `Tight` rebuilds `Nonempty (Ends X)` on `X`.
2. **Same-carrier non-interpretation (`not (Ends <= W0)`):** Explicit finite carriers of size `3` and size `4` carry both `W0Prop X` and `W0Type X` while `Ends X` is uninhabited and `Tight` fails.
3. **`Type`-cotransitivity readout price on `W0Type`:** Every `W0Type X` induces an explicit `Bool` readout `read : X -> Bool` in `Type` with `read a = false` and `read b = true` using zero choice; consequently, `forall p : U0, Nonempty (W0Type p.H)` implies `UniqueChoiceBool` (via `DER-802` and `DER-803`), so `U0` alone does not interpret `W0Type` without extra terms.
4. **R1 host-term audit:** Any carrier `X` with `Apart : X -> X -> Type`, `irrefl : forall x, Apart x x -> Empty`, and a witnessed pair `w : Apart a b` still satisfies `a != b` in `S0_lean_core_host` (by transport along host `Eq`) and therefore admits an injective `Bool -> X` (`DER-401`). Hence omitting carrier `Eq` from the fields of `W0Prop` and `W0Type` prices `Tight` (`W0Prop`) and `UniqueChoiceBool` (`W0Type`), while retiring `0` of the `OPEN` R1 terms (`S0_lean_core_host`, `U0_free_single_orbit`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (using `checked_*` and `try_from` arithmetic only, zero floats), exhaustively enumerate on carrier sizes `n = 0..=4`:
- symmetric irreflexive binary witness-inhabitation tables on `{0, ..., n - 1}` paired with endomaps `swap : {0, ..., n - 1} -> {0, ..., n - 1}`,
- exact model counts at each `n = 0..=4` for `Ends` (`U0`), `W0Prop`, `W0Prop + Tight`, and `W0Type` support, checking that `Ends` and `W0Prop + Tight` have nonzero counts at `n = 2` only, whereas `W0Prop` and `W0Type` also have non-tight two-fibre models at `n = 3` and `n = 4`, plus negative controls for `n = 0, 1` and three-fibre tables.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit R1 ledger verdict (`PRICED` vs `OPEN` terms retired); a `statement500` summary; and one required JSON record block.
