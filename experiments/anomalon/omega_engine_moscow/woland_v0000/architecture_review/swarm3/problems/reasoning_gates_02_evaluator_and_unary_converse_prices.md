FAMILY: reasoning_gates
# Stage 8 Problem 2 (DER-14801, DER-14802): Constructive transcript-closure evaluator converse and arity-one unary separation converse

Freeze this text as `claim_v1` for Stage 8 Problem 2 (`DER-14801` on `R4` retiring `OWE-18`, and `DER-14802` on `R7` retiring `OWE-22`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

Stage 8 resolves two open converse obligations on disjoint rungs (`OWE-18` `transcript_evaluator_converse_terms` on `R4`, and `OWE-22` `unary_check_converse_terms` on `R7`) in Lean 4.33.0 core with zero choice principles:

1. **Transcript-computed closure evaluator on `ProbeAcquisition` (`DER-122`, `OWE-18` on `R4`):**
   - Carrier (`ProbeAcquisition.lean`): `Tr := List (Nat x Nat x Bool)`, `Eval := Nat -> Nat -> Bool`, `isPair e x y := (decide (e.1 = x) && decide (e.2.1 = y)) || (decide (e.1 = y) && decide (e.2.1 = x))`, `sameT T a b := decide (a = b) || T.any (fun e => isPair e a b && e.2.2)`, `Sharp n E p := forall x, x < n -> forall y, y < n -> (E x y = true <-> p x = p y)`, `Consistent T p := forall e, e in T -> decide (p e.1 = p e.2.1) = e.2.2`, and `Fixes n T := forall p p', Consistent T p -> Consistent T p' -> forall x, x < n -> forall y, y < n -> (p x = p y <-> p' x = p' y)`.
   - Constructive candidate rule: define component-merging representative `cls : Tr -> Nat -> Nat` by structural recursion on `T` (`cls [] z := z`; `cls ((u, v, true) :: rest) z := let c := cls rest; if c z = c v then c u else c z`; `cls ((_, _, false) :: rest) z := cls rest z`) and transcript-only evaluator `closureEval (T : Tr) : Eval := fun x y => decide (cls T x = cls T y)` (not read off any chosen actor).
2. **Arity-one unary Boolean separation converse on `RungRegime` (`DER-106`, `OWE-22` on `R7`):**
   - Carrier (`WdpBatch9.lean`, `WdpBatch10.lean`, `RungIso.lean`): `RungRegime` (`data : Nat`, `forms : List Nat`, `insts : List (Nat x List Nat)`, `rules : List Nat`, `reqs : List (Nat x Nat)`), `RungCtx` (`form : Nat`, `slots : List (Option Nat)`), `plugCtx c d := (c.form, c.slots.map (fun s => s.getD d))`, `derivableRung r i := i in r.insts \/ i.1 in r.rules`, `wf r`, `wfCtx r c`, `separable r i j := exists c, wfCtx r c /\ ¬ (derivableRung r (plugCtx c i) <-> derivableRung r (plugCtx c j))`, `collapsed r i j := forall c, wfCtx r c -> (derivableRung r (plugCtx c i) <-> derivableRung r (plugCtx c j))`, and `unarySeparatedBool r i j := (List.range r.forms.length).any (fun f => decide (derivableRung r (f, [i])) != decide (derivableRung r (f, [j])))`.
   - Arity-one predicate: `AllArityOne (r : RungRegime) : Prop := forall a in r.forms, a = 1`.

## Claim RG2

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Constructive discharge of `OWE-18` (`DER-14801` on `R4` -> `DISCHARGED_BY`):**
   - Show soundness `consistent_factors_cls : Consistent T p -> cls T x = cls T y -> p x = p y` and canonical witness consistency `consistent_cls_of_consistent : Consistent T p -> Consistent T (cls T)` for all `T : Tr` and `p : Nat -> Nat`.
   - Deduce the exact converse `fixes_implies_closureEval_acquires : forall (n : Nat) (T : Tr), Fixes n T -> forall p, Consistent T p -> Sharp n (closureEval T) p`, and combine with `acquires_implies_fixes` to obtain `fixes_iff_closureEval_acquires : Fixes n T <-> (forall p, Consistent T p -> Sharp n (closureEval T) p)` and `fixes_iff_exists_sharp_eval : Fixes n T <-> (exists E : Eval, forall p, Consistent T p -> Sharp n E p)`. Also establish equivalence with the inductive equivalence closure `EqvSame T x y <-> closureEval T x y = true`.
   - Include sharp negative fixtures: (i) chain transcript `T_chain := [(0, 1, true), (1, 2, true)]` at `n = 3` (`length = 2 < 3`) satisfies `Fixes 3 T_chain` and `Sharp 3 (closureEval T_chain) (fun _ => 0)`, while direct-lookup `sameT T_chain` fails sharpness at `(0, 2)`; (ii) out-of-range bridge `T_bridge := [(0, 2, true), (1, 2, true)]` at `n = 2` satisfies `Fixes 2 T_bridge` and `closureEval T_bridge 0 1 = true`, whereas restricting closure to vertices `< n` misses `(0, 1)`.
2. **Constructive discharge of `OWE-22` (`DER-14802` on `R7` -> `DISCHARGED_BY`):**
   - Show single-hole context rigidity `wfCtx_arity_one_slots : AllArityOne r -> wfCtx r c -> c.slots = [none]` and `plugCtx_arity_one : AllArityOne r -> wfCtx r c -> plugCtx c d = (c.form, [d])`.
   - Establish `unarySeparatedBool_iff_separable_of_arity_one : wf r -> AllArityOne r -> (unarySeparatedBool r i j = true <-> separable r i j)` and `not_unarySeparatedBool_iff_collapsed_of_arity_one : wf r -> AllArityOne r -> (unarySeparatedBool r i j = false <-> collapsed r i j)` for all `i, j : Nat`.
   - Deduce stake/demand alignment on arity-one well-formed regimes (`honoursLabelBool_iff_honour_of_arity_one`, `hasDemandBool_iff_hasDemand_of_arity_one`, and `firstDemandIndexOpt_iff_isFirstDemandIndex_of_arity_one` along accepted arity-one replays), alongside sharp negative fixtures `binaryForm` (`forms = [2]`, `wf binaryForm`, `separable binaryForm 0 1`, `unarySeparatedBool binaryForm 0 1 = false`) and `unaryOnBinary` (`¬ wf unaryOnBinary`, `unarySeparatedBool unaryOnBinary 0 1 = true`, `¬ separable unaryOnBinary 0 1`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats):
1. Exhaustively scan all `3^3 = 27` ternary probe transcripts over the 3 unordered pairs of `n = 3` (each pair `{0,1}`, `{0,2}`, `{1,2}` either unasked, answered `true`, or answered `false`) against all partitions of `{0, 1, 2}` (`5` Bell partitions), verifying exact counts of consistent transcripts, `Fixes 3 T` transcripts, `closureEval` sharpness (`100%` of `Fixes 3 T` transcripts), and `sameT` non-transitive failures (the `3` two-link `true`-chains), plus `T_bridge` at `n = 2` and `n = 4` `3`-link spanning-tree transcripts (`16` trees on `K_4`).
2. Exhaustively scan all well-formed 1-form and 2-form regimes on `data = 3` with arity `1` (`2^3 = 8` and `2^6 = 64` instance subsets, with and without uniform rules) confirming `0` discrepancies between `unarySeparatedBool` and `separable` (and between `hasDemandBool` and `HasDemand`), contrasted against the `2^(3^2) = 512` single-binary-form (`forms = [2]`) instance subsets on `data = 3` counting exact pairs where `separable` holds while `unarySeparatedBool = false`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
