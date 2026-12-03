import Mathlib
import combinatorics.k_median.amplification.PoweringMoment
import combinatorics.k_median.expanders.GraphRelabel
import combinatorics.k_median.hardness.Analysis
import combinatorics.k_median.hardness.ProjectionReduction
import combinatorics.k_median.hardness.Threads
import combinatorics.k_median.machines.AdviceInstances
import combinatorics.k_median.machines.TablePromises
import combinatorics.k_median.pcp.UniformProjection
import combinatorics.k_median.projection.Contraction
import combinatorics.k_median.projection.IncidenceExpansion

namespace OAI

section Inline_PCPThreshold
namespace MetricKMedian

theorem below_threshold_impossible (h : Complexity.PNeNP) :
    ∀ α ∈ approximationFactors, 1+2/Real.exp 1≤α := by
  intro α hα
  by_contra hn
  obtain ⟨ε,hε,L,hL,hno⟩ := Coverage.remaining_projection_obstruction h hα (lt_of_not_ge hn)
  exact hno (Coverage.projection_gap_np_reductions ε hε L hL)

theorem threshold (h : Complexity.PNeNP) :
    sInf approximationFactors=1+2/Real.exp 1 := by
  apply le_antisymm infimum_le_threshold
  exact le_csInf approximationFactors_nonempty (below_threshold_impossible h)
end MetricKMedian

end Inline_PCPThreshold

end OAI
