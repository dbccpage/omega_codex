import Mathlib
import combinatorics.sharp_ramsey.bounds.SamplingParameter
import combinatorics.sharp_ramsey.entropy.LargeCard
import combinatorics.sharp_ramsey.geometry.Weight
import combinatorics.ramsey_five.entropy.FinalValidationBudget
import combinatorics.ramsey_five.iteration.EventuallyRichScale
import combinatorics.ramsey_five.entropy.RetainedCounters
import combinatorics.ramsey_five.entropy.TreeOmissionBound
import combinatorics.ramsey_five.entropy.RevealMarginalDeficit
import combinatorics.ramsey_five.geometry.LowConflictSubsets
import combinatorics.ramsey_five.bounds.PrimeStream

namespace OAI

namespace SharpRamseyFive
open Filter

theorem sharpBounds : SharpBounds := by
  obtain ⟨C, hC, n₀, hupper⟩ := upper_bound_eventually
  refine ⟨C, hC, ?_⟩
  intro ε hε
  have hlo := lower_arbitrary_slack (fun η hη hη' => primeConstruction hη hη') hε
  obtain ⟨m₀, hlower⟩ := eventually_atTop.mp hlo
  exact ⟨max n₀ m₀, fun t ht =>
    ⟨hlower t ((le_max_right _ _).trans ht), hupper t ((le_max_left _ _).trans ht)⟩⟩

theorem main : SharpBounds ∧ SharpExponent :=
  ⟨sharpBounds, sharpExponent_of_sharpBounds sharpBounds⟩
end SharpRamseyFive

end OAI
