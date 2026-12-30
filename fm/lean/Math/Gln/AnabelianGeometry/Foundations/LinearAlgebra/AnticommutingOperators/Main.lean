import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.Part02

namespace PadicSections.G.LocalCurveModels

theorem dimensionCount_holds : DimensionCount₃ := by
  intro l d _ E V W _ _ _ _ _ _ p a a' g s s' L T m n hirr hpa hT hId hrk h01 h00 h11 hc hC
  obtain ⟨h1, h2, h3⟩ := AnticommutingRankBound.anticommuting_operators_rank_bound l E V p a g s L T m n hirr hpa hT hrk h01 h00 h11 hc hC
  exact ⟨h1, h2, h3, AnticommutingDimensionCount.ct4 l d E V W p a a' g s s' L T m n hirr hpa hT hId hrk h01 h00 h11 hc hC⟩

end PadicSections.G.LocalCurveModels
