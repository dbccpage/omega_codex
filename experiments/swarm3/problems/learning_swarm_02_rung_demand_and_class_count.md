FAMILY: learning_swarm
# Stage 9 Problem 2 (DER-14851, DER-14852): Constructive rung demand decision procedure, class-count invariance, and swarm claim ledger contract

Freeze this text as `claim_v1` for Stage 9 Problem 2 (`DER-14851` on `R7` resolving `OWE-21` `demand_decidability_terms` and `OWE-27` `class_count_representative_length_terms`, alongside `DER-14852` `SwarmClaimLedgerContract` connecting `DER-13000` and `DER-14800` toward `OWE-11000` and `OWE-11002` with zero cross-rung term bleed). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

1. **General rung demand decidability on `RungRegime` (`DER-14851` / `OWE-21` on `R7`):**
   - On `WdpBatch9.RungRegime`, `RungCtx`, `plugCtx`, `derivableRung`, `RungIso.slotOk`, `wfCtx`, `separable`, `collapsed`, `honour`, `Demand`, `HasDemand`, and `WdpBatch10.StakeLabel`, `Stake`:
   - Construct explicit finite enumerators `allSlotOptions (n : Nat)`, `allSlotLists (n k : Nat)`, and `allWfCtxs (r : RungRegime) : List RungCtx`, establishing `mem_allWfCtxs_iff : c in allWfCtxs r <-> wfCtx r c` for every `r : RungRegime` and `c : RungCtx`.
   - Define `collapsedGeneralBool (r : RungRegime) (i j : Nat) : Bool`, `separableGeneralBool`, `honoursLabelGeneralBool`, and `hasDemandGeneralBool (S : Stake) (r : RungRegime) : Bool`.
2. **Representative-list length invariance on `RungRegime` (`DER-14851` / `OWE-27` on `R7`):**
   - On `TwoNessFloor.Reps (r : RungRegime) (l : List Nat)` (`(forall x in l, x < r.data) /\ l.Pairwise (separable r) /\ forall d < r.data, exists x in l, collapsed r d x`):
   - Note `collapsed r` is constructively symmetric and transitive (`Iff.symm`, `Iff.trans`) for every `r : RungRegime`.
3. **Swarm claim ledger contract (`DER-14852`, `SwarmClaimLedgerContract`, `holds_on: ["S0_lean_core_host"]`):**
   - Imports `Reasoning.ClaimTerms` (`DER-13000`) and `WitnessedDifference.EngineReasoningGates` (`DER-14800`).
   - Models finite batch evaluation over `SwarmClaimNode`, `LocalCheckerReceipt`, `OutcomeKind` (`Closed` vs `Abstained` with `AbstentionBlockKind.VerifiedRefutation | .Exhaustion`), `HeldOutDisjoint` adaptive vs held-out ID partitions, checked integer microdollar costs, and `omegaChecker != wolandChecker`.

## Claim LS2 (`DER-14851` on `R7` + `DER-14852`)

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Constructive discharge of `OWE-21` (`hasDemandGeneralBool_iff_hasDemand`):** Establish `collapsedGeneralBool_iff_collapsed`, `separableGeneralBool_iff_separable`, `honoursLabelGeneralBool_iff_honour`, and `hasDemandGeneralBool_iff_hasDemand : hasDemandGeneralBool S r = true <-> HasDemand S r` for every `S : Stake` and `r : RungRegime` without excluded middle or choice.
2. **Constructive discharge of `OWE-27` (`class_rep_list_length_eq`):** Construct explicit injections using `collapsedGeneralBool` and `FamilyKnowledge.nodup_length_le` showing `Reps r xs -> Reps r ys -> xs.length = ys.length` for every `r : RungRegime` and `xs ys : List Nat`.
3. **Swarm claim ledger invariants (`DER-14852`):** Establish `claims_raised_without_local_check_zero` (status elevation requires verified matching receipt), total `Closed + Abstained = total` accounting with `Exhaustion` never classified as `VerifiedRefutation`, `HeldOutDisjoint` non-leakage, non-negative cost accounting, and `omegaChecker != wolandChecker`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), replay: (a) exhaustive `data = 2, forms = [2]` (`16` regimes x `81` stakes = `1,296` checks) and sample `forms = [1, 2]` multi-arity regimes verifying `0` discrepancies between `has_demand_general` and `HasDemand` (while confirming `unarySeparatedBool` diverges on binary forms); (b) `Reps` representative-list length invariance on 2-class and 3-class regimes; and (c) `SwarmClaimLedgerContract` refusal fixtures for missing receipt, silence, exhaustion-as-refutation, held-out leakage, and shared Woland checker ID.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
