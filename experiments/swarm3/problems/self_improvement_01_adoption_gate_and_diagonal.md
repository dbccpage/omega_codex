FAMILY: self_improvement
# Stage 10 Problem 1 (DER-14900): Held-out-hash-bound self-update adoption gate and unanchored diagonal obstruction

Freeze this text as `claim_v1` for Stage 10 Problem 1 (`DER-14900` on `R7`, `holds_on: ["S0_lean_core_host"]`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

1. **Frozen held-out evaluation records and adoption gate:**
   - `ProcedureVersion := Nat`
   - `EvalSnapshot` carries fields: `version : ProcedureVersion`, `heldOutHash : Nat`, `adaptiveSelectionDisjoint : Bool`, `closedWithReceipt : Nat`, `falseClaims : Nat`, and `raisedWithoutLocalCheck : Nat`.
   - `ValidSnapshot (heldOutHash : Nat) (e : EvalSnapshot) : Prop` holds when `e.heldOutHash = heldOutHash`, `e.adaptiveSelectionDisjoint = true`, `e.falseClaims = 0`, and `e.raisedWithoutLocalCheck = 0`.
   - `AdoptUpdate (heldOutHash : Nat) (e0 e1 : EvalSnapshot) : Prop` holds when `ValidSnapshot heldOutHash e0`, `ValidSnapshot heldOutHash e1`, and `e0.closedWithReceipt <= e1.closedWithReceipt`, with constructive Boolean decider `adoptUpdateBool (heldOutHash : Nat) (e0 e1 : EvalSnapshot) : Bool`.
   - A multi-step self-update chain `AdoptChain (heldOutHash : Nat) : List EvalSnapshot -> Prop` holds when `e0` is valid (`ValidSnapshot heldOutHash e0`) for singleton `[e0]` and `AdoptUpdate heldOutHash e0 e1 /\ AdoptChain heldOutHash (e1 :: rest)` for `e0 :: e1 :: rest`.
2. **Unanchored internal self-certifier diagonal obstruction:**
   - Over a code carrier `Code : Type`, a total self-evaluator `eval : Code -> Code -> Bool` defines its diagonal complement `diagNeg eval c := !(eval c c)`.
   - An unanchored internal self-certifier for `(Code, eval)` proposes a code `c0 : Code` whose evaluation row `fun x => eval c0 x` certifies its own strict diagonal target `diagNeg eval` across all inputs `x : Code`.

## Claim SI1 (`DER-14900` on `R7`)

Establish each part in Lean 4.33.0 core (kernel dependency footprint within `{propext, Quot.sound}`):
1. **Gate soundness and chain invariants:**
   - `adoptUpdateBool_iff`: `adoptUpdateBool h e0 e1 = true <-> AdoptUpdate h e0 e1` for all `h e0 e1`.
   - `adoptUpdate_refl` (on any `ValidSnapshot h e0`) and `adoptUpdate_trans`: `AdoptUpdate h e0 e1 -> AdoptUpdate h e1 e2 -> AdoptUpdate h e0 e2`.
   - `adoptChain_monotone_closed` and `adoptChain_zero_false_claims`: every valid chain `AdoptChain h (e0 :: es ++ [ek])` enforces `e0.closedWithReceipt <= ek.closedWithReceipt`, `ek.heldOutHash = h`, `ek.adaptiveSelectionDisjoint = true`, `ek.falseClaims = 0`, and `ek.raisedWithoutLocalCheck = 0`.
   - Explicit refusal theorems when `heldOutHash` mismatches, `adaptiveSelectionDisjoint = false`, `closedWithReceipt` regresses (`e1.closedWithReceipt < e0.closedWithReceipt`), `falseClaims > 0`, or `raisedWithoutLocalCheck > 0`.
2. **Diagonal obstruction for unanchored self-certifiers:**
   - Constructive diagonal obstruction (`diagonal_unanchored_self_cert_obstruction`): for any `Code` and total `eval : Code -> Code -> Bool`, no `c0 : Code` satisfies `forall x : Code, eval c0 x = diagNeg eval x` (at self-application `x = c0`, any claim that `eval c0 c0 = diagNeg eval c0` yields a direct Boolean contradiction / unsound self-claim, showing within this model why anchoring to an external frozen `heldOutHash` is structurally needed rather than unanchored self-certification).
   - Executable finite census over all `2^4 = 16` tables `Fin 2 -> Fin 2 -> Bool` confirming `0 / 16` tables contain a row matching `diagNeg`, paired with positive and rejected update-step fixtures.
   - Scope boundary: note that this model stays strictly separate from `OWE-63` (concrete `OWE-55` interpreter computable-class bridge), `OWE-24`, and `OWE-25`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), replay `adopt_update` and `adopt_chain` across positive multi-step chains and all five refusal modes (held-out hash mismatch, adaptive-selection leakage, closed-count regression, nonzero false claims, nonzero unverified elevation), plus an exhaustive scan of all `16` two-state tables `Fin 2 -> Fin 2 -> bool` confirming `16 / 16` diagonal mismatches (`0` self-certifying rows) and checked integer overflow refusal.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
