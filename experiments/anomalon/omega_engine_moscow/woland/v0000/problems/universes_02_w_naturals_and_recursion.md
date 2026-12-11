FAMILY: universes
# Stage 2 Problem 2 (DER-14201 / OWE-250, OWE-251): W-code succession naturals without host Nat or List, Type-valued step recursion, and non-initial cyclic obstruction

Freeze this text as `claim_v1` for Stage 2 Problem 2 (`DER-14201`, addressing `OWE-250` and `OWE-251` on rung `R3`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and comparison class `C_w_succession`

`DER-500` (`SuccessionNaturals.lean`) characterizes succession structures `(origin, step)` via bijectivity of `iter S : Nat -> alpha`, carries unary histories as `List Unit`, and defines addition `Plus S a b c : Prop` as a relation because `Minimal S` is `Prop`-valued (`forall P : alpha -> Prop, ...`) and core Lean without choice cannot extract a `Type`-valued function from a `Prop` relation.
- `OWE-250` asks for a construction of succession naturals and unary occurrence histories from Codex type formers over a two-point floor (`Bool` / oriented two-end floor) with zero use of host `Nat` or host `List` in the construction (using host `Nat` only afterward as an external comparison target if desired).
- `OWE-251` asks for `Type`-valued functional recursion (`stepRec`) and functional addition (`addC`) directly on the succession carrier, together with an explicit price/countermodel showing when `Type`-valued functional recursion fails on pointed step structures.

Inside the code universe `U Bool` (with single-constructor well-founded trees `WTree (A : Type) (B : A -> Type)` and `Bool` as the oriented two-point tag carrier, `false` = origin tag with `Empty` arity, `true` = step tag with `Unit` arity):
- Define `SuccCode : U Bool := .wType .floor (fun b => Bool.rec .empty .unit b)` and `NCode : Type := El SuccCode`, with `zeroC : NCode` and `succC : NCode -> NCode`, using zero mention of `Nat` or `List`.

## Claim U2

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Host-`Nat`-free Peano laws and initiality (`OWE-250`):** Without mentioning `Nat` or `List` in the construction of `NCode`, `zeroC`, or `succC`, establish `succC_ne_zeroC : forall n, succC n != zeroC`, `succC_inj : forall m n, succC m = succC n -> m = n`, and `Prop`-induction (`ncode_ind`).
2. **`Type`-valued functional step recursion and commutative monoid arithmetic (`OWE-251` positive half):** Define total `Type`-valued recursion `stepRec : {C : Type} -> C -> (NCode -> C -> C) -> NCode -> C` from `WTree.rec` (zero relations, zero `Nat`), establish its computation equations (`stepRec_zero`, `stepRec_succ`) and uniqueness of any satisfying map `h : NCode -> C` (`stepRec_unique`), making `(NCode, zeroC, succC)` initial among pointed step algebras in `Type`. Define `addC : NCode -> NCode -> NCode` via `stepRec` and establish `addC_zero_right`, `addC_succ_right`, `addC_zero_left`, `addC_succ_left`, `addC_assoc`, `addC_comm`, and right/left cancellation (`addC_cancel_right`, `addC_cancel_left`).
3. **Obstruction on non-initial / `Prop`-minimal structures (`OWE-251` negative half):** On the 2-state cyclic succession structure `(Bool, false, Bool.not)` (which satisfies `StepInjective` and `Minimal` from `DER-500` while failing `OriginFresh`), show that for every target `(C, c0, stepF)` with `stepF (stepF c0) != c0` (for example `(NCode, zeroC, succC)`), there is NO total function `h : Bool -> C` satisfying `h false = c0` and `forall x, h (!x) = stepF (h x)`. In addition, compare `Prop`-valued `Minimal` against `Type`-valued `StepElim` (initial algebra eliminator) and exhibit the explicit two-sided `CodeEquiv NCode Nat` isomorphism only in a separate comparison section so the `NCode` construction itself stays syntactically free of `Nat` and `List`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), implement W-tree unary numerals directly as heap/arena or recursive enum trees with `ZeroLeaf` (0 children) and `SuccNode` (1 child), implement `step_rec` and `add_c` on trees, exhaustively check `add_c` commutativity, associativity, identity, and cancellation on depths `0..=8` against `checked_add` integer conversion, and exhaustively check all `2^2 = 4` maps `Bool -> {0, 1}` (and `3^2 = 9` maps `Bool -> {0, 1, 2}`) on the 2-cycle `(Bool, false, !)` to confirm zero solutions exist whenever `stepF(stepF(c0)) != c0`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit separation of `OWE-250`/`OWE-251` recovery from `OWE-07` (the step rule itself remains supplied); a `statement500` summary; and one required JSON record block.
