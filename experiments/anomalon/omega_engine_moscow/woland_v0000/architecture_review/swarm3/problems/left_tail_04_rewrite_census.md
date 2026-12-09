FAMILY: left_tail
# Candidate 4: inscription seed and bounded one-mark word rewriting

Freeze this text as `claim_v1` for Stage 1 Problem 4. No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Pre-frozen comparison class `C_rewrite`

Work in Lean 4.33.0 core (`S0_lean_core_host`). Compare `U0` against operational inscription and one-mark word-rewriting candidates over a one-element alphabet `Mark := Unit` (words `Word1 := List Unit`, isomorphic to unary lengths `Nat`), with bounded rule sets (`<= 3` rewrite rules `lhs -> rhs` with `1 <= lhs.length <= 3` and `0 <= rhs.length <= 3`, applied either as full-word replacements or prefix/factor steps). A one-mark rewrite presentation lies strictly left of `U0` only if it generates a free single-orbit period-two carrier without already borrowing a `>= 2`-constructor carrier (`Nat` / `List` / `Bool`) and without adding `M3_step_history_dynamics` (`OWE-04`) or `operational_witness_acquisition_invocation_terms` (`OWE-07`).

## Claim LT4

Establish or refute each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Raw inscription underdetermination (`DER-9143` replay and sharpening):** Any syntax-only token on a one-point alphabet `Unit` carries `AtMostOne Unit`; a word type `List Unit` has `Two (List Unit)` (`[] != [()]`) only because `List` is a two-constructor inductive former (`nil` vs `cons`) in `S0_lean_core_host`!
2. **Exact recovery on a two-word invariant subset:** Replacing `[()] <-> [(), ()]` (`1 <-> 2`) restricted to the subtype `{ w : List Unit // w = [()] \/ w = [(), ()] }` forms an explicit `Ends` model (`U0`), using the distinctness `[()] != [(), ()]` borrowed from `List`'s two constructors (`nil` vs `cons` after peeling one `()`).
3. **Countermodels for unconstrained one-mark rules:** Construct explicit Lean core one-mark rewrite rules demonstrating the three failure modes when invariant two-word restriction is omitted:
   - *Absorbing / fixed collapse:* `[()] -> [()]` (fixed point, freeness fails) or `[()] -> []` with no rule from `[]` (halting / non-involutive sink);
   - *Unbounded growth:* `[()] -> [(), ()]` under factor rewriting (`w` of length `n >= 1` steps to `n + 1`, infinite orbit, single-orbit two-point coverage fails);
   - *Multi-orbit / leftover lengths:* full-word swap `[()] <-> [(), ()]` on all of `List Unit` fixes `[]` and `[(), (), ()]` (freeness and single-orbit coverage both fail on the full carrier).
4. **R1 ledger audit:** One-mark word rewriting requires a two-constructor list/number inductive (`List` or `Nat`, already supplying `Two`) PLUS step-rule dynamics (`M3_step_history_dynamics`, `OWE-07`) PLUS subtype/quotient restriction to isolate one 2-cycle. It retires `0` `OPEN` R1 terms.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), exhaustively enumerate over unary words `{M}^k`:
- all ordered pairs/sets of `<= 2` full-word or factor rewrite rules `(lhs, rhs)` with word lengths `lhs in 1..=3`, `rhs in 0..=3`,
- simulate deterministic/nondeterministic reachability from seed length `1` up to length cap `6`, classifying every rule set into: (a) empty/halting or self-looping (`swap x = x`), (b) length-growing (`reaches length > 3`), (c) multi-state (`>= 3` reachable words), or (d) clean period-two exchange between two distinct word lengths `l1 != l2` (confirming that every case in (d) uses two distinct unary lengths, i.e., borrowed two-ness on `List Unit`). Also record the count for `<= 3` full-word rules on `{0, 1, 2, 3}` that induce a free single-orbit involution on a 2-element invariant subset.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit R1 ledger verdict; a `statement500` summary; and one required JSON record block.
