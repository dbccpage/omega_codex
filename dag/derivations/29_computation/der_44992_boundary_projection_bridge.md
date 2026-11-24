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
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44992: Unified Finite Boundary Projection (`q_* w`) Across Histories, Support, Counting, Signs, and `ℤ[i]`

- **Statement** In `lean4/Computation/BoundaryProjectionBridge.lean` (mirrored in `FromU0ToComputation.BoundaryProjectionBridge`), formalizes one typed finite boundary pushforward `(pushforward M carrier q w)(b) = Σ_{e ∈ carrier, q(e) = b} w(e)` over any `CommAddMonoid`—instantiated across retained witness lists (`pathListPushforward`), Boolean support (`boolOrMonoid`), natural multiplicity (`natAddMonoid`), signed integers (`intAddMonoid`), and Gaussian-integer amplitudes (`giAddMonoid` over `BookedPhase.Kernel.GI = ℤ[i]`): (1) **Functorial composition & semiring homomorphism commutation:** sequential projection satisfies `pushforward M bs r (pushforward M es q w) = pushforward M es (r ∘ q) w` whenever `carrier` maps into `bs` (`pushforward_comp`), every additive monoid homomorphism commutes with `pushforward` (`pushforward_hom`), and `sigmaNat : Nat → Bool` yields `sigmaNat ((q_*^{Nat} w)(b)) = (q_*^{Bool} (sigmaNat ∘ w))(b)` (`support_pushforward_commutes`), whereas signed `(Int, +)` (`+1 + (-1) = 0`) and phased `(ℤ[i], +)` (`(1, 0) + (-1, 0) = (0, 0)` and `i + (-i) = 0`) fail support commutation (`signed_and_phased_cancellation_break_support`); (2) **Multiway schedule vs causal-class multiplicity:** under `ZeroEquivalence` (`DER-04`), summing over raw schedules weights each causal quotient class by its foliation fiber size (`schedule_vs_quotient_class_multiplicity`), concretely separating raw schedule count `2` from causal-class count `1` on an independent swap diamond while Boolean support gives `true` on both (`diamond_schedule_vs_class_counts`); and (3) **Fibre-constant descent vs fibre aggregation:** `fibre_descent_vs_fibre_aggregation` separates invariant descent (`w = wBar ∘ q`) from fibre summation (`q_* w`) on `twoEdgeTree` (`DER-44978`), where unit leaf weight `1` is constant on every model yet boundary pushforward takes values `{0, 1, 2}`, while non-constant `w(false) = 1, w(true) = 2` fails fibre descent onto `Unit` yet aggregates cleanly to `3`.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** Connects `ZeroEquivalence` (`DER-04`), `BookedPhase.Kernel` (`DER-9800`), `FanoRetractionAndMatchgates` (`DER-44983`), and `CountDerivLowerBounds` (`DER-44988`) through a single typed boundary-projection calculus shared by `witnessed_difference_erasure/` and `from_u0_to_computation/`. Motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `signed_and_phased_cancellation_break_support` exhibits two opposite-sign (`1, -1`) and opposite-phase (`(1,0), (-1,0)` and `(0,1), (0,-1)`) witnesses over one boundary point whose support pushforward is `true` while their `Int` / `ℤ[i]` pushforward vanishes; `diamond_schedule_vs_class_counts` separates schedule count `2` from causal-class count `1` on one commuting diamond; `fibre_descent_vs_fibre_aggregation` exhibits fibre-constant `1` producing non-constant marginal `{0, 1, 2}` on `twoEdgeTree`. obstructs: Inferring Boolean unsatisfiability from vanishing signed or quantum amplitude sums, conflating multiway schedule counts with causal-history class counts under confluence, or conflating observer-invariant descent (`w = wBar ∘ q`) with marginal fibre summation (`q_* w`); `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../lean4/Computation/BoundaryProjectionBridge.lean) · [U0 companion Lean declarations](../../../experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean) · [Lean receipt](evidence/lean_receipts/computation_boundary_projection_bridge_verification.json) · [Working paper](../../../experiments/computation/witnessed_difference_erasure/paper.md)

## §1. Formal Content

Checked in `lean4/Computation/BoundaryProjectionBridge.lean` (11 public theorems, 1 with 0 axioms `[]`, 15 total receipt-checked theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) and mirrored on `MultiwayCausalInvariance.swap2Sys` in `FromU0ToComputation.BoundaryProjectionBridge` (9 public theorems, 2 zero-axiom):

1. **Five-target finite pushforward (`pathListPushforward`, `boolOrMonoid`, `natAddMonoid`, `intAddMonoid`, `giAddMonoid`, `pushforward_comp`, `pushforward_hom`):** Unifies full witness retention, `NP` support, `#P` counting, `GapP`/matchgate signed sums, and `ℤ[i]` quantum branch sums under one finite fiber-sum law.
2. **Positivity shadow vs destructive interference (`support_pushforward_commutes`, `signed_and_phased_cancellation_break_support`):** Positive `Nat` weights commute with `sigmaNat` (`> 0`), whereas `Int` and `BookedPhase.Kernel.GI` exhibit constructive destructive-interference witnesses.
3. **Quotient class multiplicity & descent vs aggregation (`schedule_vs_quotient_class_multiplicity`, `diamond_schedule_vs_class_counts`, `fibre_descent_vs_fibre_aggregation`):** Connects `ZeroEquivalence.Kernel` quotient classes directly to multiway foliation multiplicities and separates invariant quotient factorization from marginalization.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.BoundaryProjectionBridge` and U0 `lake build FromU0ToComputation.BoundaryProjectionBridge` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_boundary_projection_bridge_verification.json` (`15` theorems checked, `[propext, Quot.sound]`).
- **Open:** Infinite measure-theoretic pushforwards and continuous Hilbert-space Born projections remain outside finite core Lean; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
