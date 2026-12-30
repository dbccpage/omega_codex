import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.SemisimpleLeafModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.CoverThroughIdentity

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.TransportRankOne.Res MvPowerSeries
open AbsoluteGrothendieck.L0 (shift)
variable (p : ℕ) [Fact p.Prime]

theorem exists_eigenbasis_weight_plane : KoszulWeightMultiplicityOfSemisimpleJets p := by
  intro M hS hF b hb CC _ io β hT
  have := charZero_leafField io
  have e : shift p (1 : Fin M.h → ℂ_[p]) = id := funext shift_one_eq_self
  have H1 := torsionPointLeafProperties_of_semisimpleOnJets M hS hT (ζ := 1) ⟨0, fun _ => by simp⟩
  rw [e] at H1
  obtain ⟨wt, h1, h2⟩ := k2_two_M M io hF b hb β hT H1
  refine ⟨fun ζ hζ => ?_, wt, h1, h2⟩
  by_cases h0 : ζ = 1
  · rw [h0, e]
    exact ⟨wt, h1⟩
  · exact k2_loc_unit (torsionPointLeafProperties_of_semisimpleOnJets M hS hT hζ) M.rk (k1_d_unit M hT hζ h0)

end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
