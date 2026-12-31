import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem u0_wt_main_atEveryPrime : existsUniqueWeightOnOpenAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hGal Ph _ _ _ _ _ _ g gen pr ρt e hL d hd V hV hdV
  classical
  have hD0 := diffQuotientLimitZero_holds_atEveryPrime (p := p) hGal.1
  obtain ⟨g', a, b, hS⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hGal.2.2.1 hGal.2.2.2.1 V hV
  obtain ⟨H1, hH1, hH1H0, hH1K, hrel⟩ := hd V hV hdV
  by_cases hex : ∃ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : V → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      isCyclotomicEigenHom p ρ V H k φ ∧ φ ⟨d, hdV⟩ ≠ 0
  · obtain ⟨H, k, φ, hH, hφ, h0⟩ := hex
    refine ⟨k, fun H' k' φ' hy hH' _ _ hφ' h0' => ?_⟩
    exact (u0_wt_two p hD0 ρ hV hS hdV hH1 hH1H0 hH1K hrel hH hH' hφ hφ' h0 h0').symm
  · refine ⟨0, fun H' k' φ' hy hH' _ _ hφ' h0' => ?_⟩
    exact absurd ⟨H', k', φ', hH', hφ', h0'⟩ hex

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
