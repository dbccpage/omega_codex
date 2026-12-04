import Combinatorics.SharpThreshold.BlockOrbit
import Combinatorics.SharpThreshold.BlockParameters
import Combinatorics.SharpThreshold.FiniteParseval
import Combinatorics.SharpThreshold.FourierAnalysis
import Combinatorics.SharpThreshold.GraphSupport
import Combinatorics.SharpThreshold.GraphSymmetry
import Combinatorics.SharpThreshold.GraphVarianceBound
import Combinatorics.SharpThreshold.LowDegreeCounting
import Combinatorics.SharpThreshold.LowDegreeSupport
import Combinatorics.SharpThreshold.NoiseKernel
import Combinatorics.SharpThreshold.OrbitInfluence
import Combinatorics.SharpThreshold.ProductReindex
import Combinatorics.SharpThreshold.ProductRestriction
import Combinatorics.SharpThreshold.QuantileAnalysis
import Combinatorics.SharpThreshold.RestrictionMass
import Combinatorics.SharpThreshold.SharpThreshold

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
