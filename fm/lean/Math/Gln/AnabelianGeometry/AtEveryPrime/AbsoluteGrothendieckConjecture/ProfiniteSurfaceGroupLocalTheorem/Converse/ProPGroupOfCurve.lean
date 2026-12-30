import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Converse.ProPGroupOfCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Converse.SemilinearActionOnForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.ExtensionsWithSection.HodgeTateSection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem proPLocalConverse_three_conditions_of_noNode_atEveryPrime (hC : ClosedSurfaceTowers.LocalTheoremConverseAtEveryPrime p) (hN : ClosedSurfaceTowers.N.SmoothCurveGroupNoNodeAtEveryPrime p) (hS : SmoothCurveNoNode.NoStableClassFormsEquivalent p) (hW : SmoothCurveNoNode.ExtensionHypothesisOfSection p) :
    ProPLocalConverseAtEveryPrime p (cS p) ∧ ProPLocalConverseAtEveryPrime p (cG p) ∧ ProPLocalConverseAtEveryPrime p (cW p) := by
  have key : ProPLocalConverseAtEveryPrime p fun Γ E _ _ _ π => cS p Γ E π ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
    intro hp Γ E _ _ _ _ _ _ π g a b hΓ hπ hs _ hM hX
    have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
    obtain ⟨G3, H3, s, ρ3, ρ, h1, h2, h3, h4, h5⟩ := ExtensionsWithSection.exists_section_hodgeTate_jets_weights_atEveryPrime hp π hΓ hπ hs (by have := hM.1; omega) hX
    have k : SmoothCurveNoNode.Sct π (MulEquiv.refl π.ker) ρ3 := ⟨h2.1, continuous_id, s, h1⟩
    obtain ⟨c1, -, c3, -⟩ := hC hp G3 H3 π.ker ρ3 ρ g hM.1 h2 h5
    have k2 := (hS Γ G3 E π.ker π _ ρ3 0 (nil _) hπ k).2 (hN hp G3 H3 π.ker ρ3 ρ g hM.1 h2 h5)
    exact ⟨secondHomology_condition_of_complete_curve_atEveryPrime hp hπ hM hX, ⟨⟨G3, H3, s, ρ3, ρ, h1, h2, c1.2.2.2.2.2, h3⟩, k2⟩,
      hW Γ G3 H3 E π.ker π _ ρ3 ρ hπ k h2 c3 h4⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro hp Γ E _ _ _ _ _ _ π g a b a1 a2 a3 a4 a5 a6 <;>
    obtain ⟨k1, ⟨k2, k3⟩, k4⟩ := key hp Γ E π g a b a1 a2 a3 a4 a5 a6
  · exact ⟨k1, k2, k3⟩
  · exact ⟨k1, ExtensionsWithSection.htg_of_hasOpenHodgeTateSection k2, k3⟩
  · obtain ⟨Γ3, ρ, b1, -, b2⟩ := ExtensionsWithSection.htg_of_hasOpenHodgeTateSection k2
    exact ⟨k1, k4, ⟨Γ3, ρ, b1, b2⟩, k3⟩

end

end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Cv
