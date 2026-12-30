import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.ProPAutomorphisms.Continuity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements

namespace AbsoluteGrothendieck.SenOperatorFreeProP.ProPAutomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pro_main_atEveryPrime : AbsoluteGrothendieck.SenOperatorFreeProP.ActionContinuousProPAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG σ
  obtain ⟨-, -, hF, hfr, hAct, -⟩ := hG
  have hc : Continuous (ρ σ) := by
    have h2 : Continuous (fun x : F => ((σ, x) : H0 × F)) := by fun_prop
    exact hAct.comp h2
  exact ⟨hc, fun hσ => pro_of_trivial_mod_level_one p hF hfr (ρ σ) hc hσ.2⟩

end

end AbsoluteGrothendieck.SenOperatorFreeProP.ProPAutomorphisms
