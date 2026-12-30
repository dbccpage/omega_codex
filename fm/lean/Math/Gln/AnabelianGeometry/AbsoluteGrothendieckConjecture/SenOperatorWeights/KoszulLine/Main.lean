import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.SemisimpleLeafModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.KoszulSteps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.CoverThroughIdentity

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.Kos2 AbsoluteGrothendieck.TransportRankOne.Res MvPowerSeries
open AbsoluteGrothendieck.L0 (shift)
variable (p : ℕ) [Fact p.Prime]

theorem exists_eigenbasis_weight_one_line : KoszulAnyGenusOfSemisimpleJets p := by
  intro M hS hF CC _ io β w hT ζ hζ
  have := charZero_leafField io
  have H := torsionPointLeafProperties_of_semisimpleOnJets M hS hT hζ
  by_cases h1 : ζ = 1
  · subst h1
    have e : shift p (1 : Fin M.h → ℂ_[p]) = id := funext shift_one_eq_self
    rw [e] at H ⊢
    obtain ⟨wa, v, ε, c, g1, g2, g3, g4, -⟩ := k2_cov_M M io β w hF H
    exact k1_loc_line H g1 g2 g3 g4 (k2_d_c0 M io β w hT) (k2_d_lin M io β w hT 0) (by simpa using hF.1)
  · exact k2_loc_unit H M.rk (k1_d_unit M hT hζ h1)

end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
