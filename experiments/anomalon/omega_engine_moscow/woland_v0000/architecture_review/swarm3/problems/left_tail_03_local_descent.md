FAMILY: left_tail
# Candidate 3: local two-place presentations over an index graph with cycle holonomy

Freeze this text as `claim_v1` for Stage 1 Problem 3. No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Pre-frozen comparison class `C_descent`

Work in Lean 4.33.0 core (`S0_lean_core_host`). Compare a single global `U0` carrier against a diagram of local two-place presentations (`Ends (F v)`) indexed by vertices `v : V` of a directed link graph `L : Type` (`src dst : L -> V`) equipped with equivariant link transport bijections `trans l : F (src l) -> F (dst l)` (`trans l (swap (src l) x) = swap (dst l) (trans l x)`). A local presentation family lies strictly left of `U0` only if every global `U0` yields a constant local family, a locally valid family fails to yield a global section without trivial cycle holonomy, and the local family retires at least one `OPEN` R1 term rather than multiplying borrowed two-ness across `V` plus `M2_indexed_context_family` (`OWE-04`).

Define:
- `LocalTwoBundle`: vertex type `V`, link type `L`, `src dst : L -> V`, fibre `F : V -> Type`, fibre floor `ends : forall v, Ends (F v)`, and equivariant bijections `trans : forall l, F (src l) -> F (dst l)` with explicit two-sided inverse `back : forall l, F (dst l) -> F (src l)`.
- `GlobalSection B`: a choice of point `s : forall v : B.V, B.F v` compatible along every link (`forall l : B.L, B.trans l (s (B.src l)) = s (B.dst l)`).
- `SectionEnds B`: on the type of global sections (or paired opposite sections `{ s : GlobalSection B }`), vertexwise `swapSection s v := (B.ends v).swap (s v)` induced by equivariance of `B.trans`.

## Claim LT3

Establish or refute each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Constant bundle from `U0` and recovery on trivial holonomy:** Every `p : U0` induces a constant `LocalTwoBundle` over `Unit` (or any inhabited connected tree/cycle with identity transports) whose `GlobalSection` type carries `Ends (GlobalSection B)` isomorphic to `p`. On a cycle graph `C_k` with `Bool` fibres and link flips `flip : Fin k -> Bool` (`trans i b := xor b (flip i)`), `GlobalSection` carries `Ends` (with exactly `2` sections exchanged by vertexwise `Bool.not`) iff the XOR parity of `flip` around the cycle is `false` (even number of flips).
2. **Twisted 3-cycle countermodel (`C_3` odd holonomy):** Construct on the 3-vertex cycle `Tri` (`t0 -> t1 -> t2 -> t0`) a `LocalTwoBundle` whose every vertex fibre is `boolModel` (`Ends Bool`) with two identity links and one `Bool.not` link, and show `GlobalSection B -> Empty` (zero global sections, so `Ends (GlobalSection B)` is uninhabited despite every local fibre being a valid `U0`!).
3. **R1 host-term audit:** Any `LocalTwoBundle` with at least one inhabited vertex `v0 : V` already supplies `Ends (F v0)` (hence `Two (F v0)` and injective `Bool -> F v0`), while an empty vertex index `V = Empty` has `Unit`-many global sections (`AtMostOne (GlobalSection B)`) and cannot build `U0`. Thus localizing `U0` over an index graph adds `M2_indexed_context_family` (`OWE-04`) plus a zero-holonomy condition without retiring `U0_free_single_orbit` or `S0_lean_core_host`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), exhaustively enumerate all `2^k` link-flip assignments (`Bool` holonomy bits per link) on cycle graphs `C_2`, `C_3`, and `C_4`:
- compute the exact global section count (`0` or `2`) for each assignment,
- check that exactly `2^(k - 1)` assignments have `2` global sections (forming a `U0` pair under vertexwise `Bool.not`) and `2^(k - 1)` assignments have `0` global sections (odd cycle parity, including the 3-link twisted bundle at `k = 3`).

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit R1 ledger verdict; a `statement500` summary; and one required JSON record block.
