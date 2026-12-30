import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

namespace ProPGrothendieck.SO.U
open scoped MvPowerSeries.WithPiTopology
theorem g2_lt {p : ℕ} [Fact p.Prime] {J : Type} : IsLinearTopology (MvPowerSeries J ℤ_[p]) (MvPowerSeries J ℤ_[p]) := by
  have := IR.isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
  infer_instance
end ProPGrothendieck.SO.U
