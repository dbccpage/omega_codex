import Mathlib
import Combinatorics.SharpRamsey.Bounds.SamplingParameter
import Combinatorics.SharpRamsey.Entropy.LargeCard
import Combinatorics.SharpRamsey.Geometry.Weight
import Combinatorics.RamseyFive.Entropy.FinalValidationBudget
import Combinatorics.RamseyFive.Iteration.EventuallyRichScale
import Combinatorics.RamseyFive.Entropy.RetainedCounters
import Combinatorics.RamseyFive.Entropy.TreeOmissionBound
import Combinatorics.RamseyFive.Entropy.RevealMarginalDeficit
import Combinatorics.RamseyFive.Geometry.LowConflictSubsets
import Combinatorics.RamseyFive.Bounds.PrimeStream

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
