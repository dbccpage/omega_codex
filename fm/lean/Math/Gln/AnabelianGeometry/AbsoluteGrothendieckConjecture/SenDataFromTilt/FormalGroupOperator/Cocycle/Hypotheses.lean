import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.Matrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

theorem cocycle_tilt_pow_congr_mod_p : cocycleTiltPowCongrModP := by
  intro p _ _ Cb _ _ _ _ _ _ TD R H0 U vb _ h0 h1 n σ _ i j
  exact norm_untiltCocycle_sub_sharp_le TD U vb h0 h1 n σ i j

theorem tiltUntiltCocyclesContinuous_of_tendToOne (hCont : cocyclesTendToOneSupNorm) : tiltUntiltCocyclesContinuous := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD R H0 U vb hR hG h0 h1
  have hc := hG.2.2.1
  obtain ⟨hcb, hcn⟩ := hCont p hp3 Cb TD R H0 U vb hR hG h0 h1
  refine ⟨⟨fun σ _ => (tilt_untiltCocycle_integral_nullCol TD U vb h0 h1 σ).1,
      tiltCocycle_mul U H0 hc vb (norm_pos_iff.1 h0), hcb⟩,
    fun n => ⟨fun σ _ => (tilt_untiltCocycle_integral_nullCol TD U vb h0 h1 σ).2 n,
      untiltCocycle_mul TD U H0 hc vb h0 h1 n, hcn n⟩,
    fun n σ _ i j => norm_untiltCocycle_sub_sharp_le TD U vb h0 h1 n σ i j⟩

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
