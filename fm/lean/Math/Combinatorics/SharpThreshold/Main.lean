import combinatorics.sharp_threshold.BlockOrbit
import combinatorics.sharp_threshold.BlockParameters
import combinatorics.sharp_threshold.FiniteParseval
import combinatorics.sharp_threshold.FourierAnalysis
import combinatorics.sharp_threshold.GraphSupport
import combinatorics.sharp_threshold.GraphSymmetry
import combinatorics.sharp_threshold.GraphVarianceBound
import combinatorics.sharp_threshold.LowDegreeCounting
import combinatorics.sharp_threshold.LowDegreeSupport
import combinatorics.sharp_threshold.NoiseKernel
import combinatorics.sharp_threshold.OrbitInfluence
import combinatorics.sharp_threshold.ProductReindex
import combinatorics.sharp_threshold.ProductRestriction
import combinatorics.sharp_threshold.QuantileAnalysis
import combinatorics.sharp_threshold.RestrictionMass
import combinatorics.sharp_threshold.SharpThreshold

namespace OAI

noncomputable section

namespace Problem313

theorem variance_influence_bound :
    ∀ (n : ℕ) (f : GraphConfig n → Bool) (p : ℝ), 2 ≤ n → VertexInvariant f → 0 < p → p < 1 → graphVariance p f ≤ ((2 : ℝ) ^ 17 / (Real.log (n : ℝ)) ^ 2) * totalInfluence p f := by
  exact variance_influence_bound_core

theorem sharp_threshold_width :
    ∀ (n : ℕ) (f : GraphConfig n → Bool) (ε : ℝ), 2 ≤ n → VertexInvariant f → IncreasingGraphProperty f → NontrivialGraphProperty f → 0 < ε → ε < (1 / 2 : ℝ) → graphQuantile (1 - ε) f - graphQuantile ε f ≤ ((2 : ℝ) ^ 19 / (Real.log (n : ℝ)) ^ 2) * Real.log (1 / (2 * ε)) := by
  exact sharp_threshold_width_of_variance_bound variance_influence_bound

end Problem313

end

end OAI
