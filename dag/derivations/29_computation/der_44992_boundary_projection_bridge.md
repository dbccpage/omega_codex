---
id: "DER-44992"
code: "COMP-BOUNDARY-PROJECTION-BRIDGE"
title: "boundary_projection_bridge"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-04"
  - "DER-9800"
  - "DER-44983"
  - "DER-44988"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.BoundaryProjectionBridge"
lean_theorems:
  - "mem_pathListPushforward_iff"
  - "finSum_append"
  - "finSum_zero"
  - "finSum_congr"
  - "finSum_point_indicator"
  - "filter_cons_eq"
  - "nodup_filter_pred"
  - "pushforward_comp"
  - "pushforward_hom"
  - "support_pushforward_commutes"
  - "signed_and_phased_cancellation_break_support"
  - "schedule_vs_quotient_class_multiplicity"
  - "eq_of_decide_ne_false"
  - "diamond_schedule_vs_class_counts"
  - "fibre_descent_vs_fibre_aggregation"
  - "pathListPushforward_length_eq_nat"
  - "ordered_list_pushforward_noncomm_counterexample"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44992: Unified Finite Boundary Projection (`q_* w`) Across Support, Counting, Signs, and `ℤ[i]`

- **Statement** In `lean4/Computation/BoundaryProjectionBridge.lean` (mirrored in `FromU0ToComputation.BoundaryProjectionBridge`), formalizes one typed finite boundary pushforward `(pushforward M carrier q w)(b) = Σ_{e ∈ carrier, q(e) = b} w(e)` over any `CommAddMonoid`—instantiated across Boolean support (`boolOrMonoid`), natural multiplicity (`natAddMonoid`), signed integers (`intAddMonoid`), and Gaussian-integer amplitudes (`giAddMonoid` over `BookedPhase.Kernel.GI = ℤ[i]`)—alongside separate order-preserving witness-list filtering (`pathListPushforward`): (1) **Functorial composition & semiring homomorphism commutation on `CommAddMonoid` vs. ordered lists:** for any `CommAddMonoid M`, sequential projection satisfies `pushforward M bs r (pushforward M es q w) = pushforward M es (r ∘ q) w` whenever `carrier` maps into duplicate-free `bs` (`pushforward_comp`), every additive monoid homomorphism commutes with `pushforward` (`pushforward_hom`), and `sigmaNat : Nat → Bool` yields `sigmaNat ((q_*^{Nat} w)(b)) = (q_*^{Bool} (sigmaNat ∘ w))(b)` (`support_pushforward_commutes`), whereas `pathListPushforward` maps by `.length` to `natAddMonoid` (`pathListPushforward_length_eq_nat`) while ordered list concatenation fails grouped composition (`ordered_list_pushforward_noncomm_counterexample`: `[0, 1, 2]` vs `[0, 2, 1]`), and signed `(Int, +)` (`+1 + (-1) = 0`) and phased `(ℤ[i], +)` (`(1, 0) + (-1, 0) = (0, 0)` and `i + (-i) = 0`) fail support commutation (`signed_and_phased_cancellation_break_support`); (2) **Multiway schedule vs causal-class multiplicity:** under `ZeroEquivalence` (`DER-04`), summing over raw schedules weights each causal quotient class by its foliation fibre size (`schedule_vs_quotient_class_multiplicity`), separating raw schedule count `2` from causal-class count `1` on an independent swap diamond while Boolean support gives `true` on both (`diamond_schedule_vs_class_counts`); and (3) **Fibre-constant descent vs fibre aggregation:** `fibre_descent_vs_fibre_aggregation` separates invariant descent (`DescendsAlong q w : ∃ wBar, w = wBar ∘ q`) from fibre summation (`q_* w`), showing `w = [1, 2]` on `Bool → Unit` has `¬ DescendsAlong q w` yet aggregates cleanly to `3`.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** Connects `ZeroEquivalence` (`DER-04`), `BookedPhase.Kernel` (`DER-9800`), `FanoRetractionAndMatchgates` (`DER-44983`), and `CountDerivLowerBounds` (`DER-44988`) through a single commutative-monoid boundary-projection calculus shared by `witnessed_difference_erasure/` and `from_u0_to_computation/`. Motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `ordered_list_pushforward_noncomm_counterexample` exhibits `carrier = [0, 1, 2]` where direct filtering along `f ∘ q` gives `[0, 1, 2]` while grouping by `q` over `[false, true]` and concatenating gives `[0, 2, 1] ≠ [0, 1, 2]`; `signed_and_phased_cancellation_break_support` exhibits opposite-sign (`1, -1`) and opposite-phase (`(1,0), (-1,0)` and `(0,1), (0,-1)`) witnesses whose support pushforward is `true` while their `Int` / `ℤ[i]` pushforward vanishes; `diamond_schedule_vs_class_counts` separates schedule count `2` from causal-class count `1` on one commuting diamond; `fibre_descent_vs_fibre_aggregation` exhibits `w = [1, 2]` on `Bool → Unit` failing `DescendsAlong` while summing to `3`. obstructs: Extending `CommAddMonoid` grouped-composition laws to ordered `List` concatenation without quotienting by permutation/multiset, inferring Boolean unsatisfiability from vanishing signed or quantum amplitude sums, conflating multiway schedule counts with causal-history class counts under confluence, or conflating observer-invariant descent (`w = wBar ∘ q`) with marginal fibre summation (`q_* w`); `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/BoundaryProjectionBridge.lean) · [U0 companion Lean declarations](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean) · [Lean receipt](evidence/lean_receipts/computation_boundary_projection_bridge_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/BoundaryProjectionBridge.lean` (`13` public theorems, `2` with `0` axioms `[]`, `17` total receipt-checked theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) and mirrored on `MultiwayCausalInvariance.swap2Sys` in `FromU0ToComputation.BoundaryProjectionBridge` (`11` public theorems, `3` zero-axiom `[]`):

1. **Four `CommAddMonoid` pushforward targets plus separate ordered-list filter (`boolOrMonoid`, `natAddMonoid`, `intAddMonoid`, `giAddMonoid`, `pushforward_comp`, `pushforward_hom`, `mem_pathListPushforward_iff`, `pathListPushforward_length_eq_nat`, `ordered_list_pushforward_noncomm_counterexample`):** Unifies `NP` support, `#P` counting, `GapP`/matchgate signed sums, and `ℤ[i]` quantum branch sums under one commutative fibre-sum law, while separating order-sensitive `List` retention and establishing its non-commutative grouping counterexample.
2. **Positivity shadow vs destructive interference (`support_pushforward_commutes`, `signed_and_phased_cancellation_break_support`):** Nonnegative `Nat` weights commute with `sigmaNat` (`> 0`), whereas `Int` and `BookedPhase.Kernel.GI` exhibit constructive destructive-interference witnesses.
3. **Quotient class multiplicity & descent vs aggregation (`schedule_vs_quotient_class_multiplicity`, `diamond_schedule_vs_class_counts`, `fibre_descent_vs_fibre_aggregation`):** Connects `ZeroEquivalence.Kernel` quotient classes directly to multiway foliation multiplicities and separates invariant quotient factorization from marginalization.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.BoundaryProjectionBridge` and U0 `lake build FromU0ToComputation.BoundaryProjectionBridge` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_boundary_projection_bridge_verification.json` (`17` theorems checked, `[propext, Quot.sound]`).
- **Open:** Multiset/permutation-quotient composition laws for retained witness lists, infinite measure-theoretic pushforwards, and continuous Hilbert-space Born projections remain outside this finite slice; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
