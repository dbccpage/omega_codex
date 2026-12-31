import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ProPAutomorphisms.Continuity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pro_main_atEveryPrime : AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceActionContinuousProPAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG σ
  obtain ⟨-, -, hF, hfr, hAct, -⟩ := hG
  have hc : Continuous (ρ σ) := by
    have h2 : Continuous (fun x : F => ((σ, x) : H0 × F)) := by fun_prop
    exact hAct.comp h2
  exact ⟨hc, fun hσ => pro_of_continuous_of_inv_mul_mem p hF hfr (ρ σ) hc hσ.2⟩

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
