import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem actionKeepsMaximalProcyclic_holds_atEveryPrime : actionKeepsMaximalProcyclicAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL τ c d
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  exact ⟨fun hc => maxCyc_action p hA τ hc,
    fun hd => map_mem_cyc_map ((ρ τ : MulAut F) : F →* F) (continuous_action_mulAut p hA τ) hd⟩

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
