import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Counts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.RadicalTrivialCharacter

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]


theorem sh_Shp (hOk : FloorSatisfiesDuality p) : Shp_Cut p := by
  intro F _ _ _ _ _ _ W N g h s ab ψ hp2 hh hP hWo hS hC hNW hNn hab
  obtain ⟨hyp85, hch⟩ := hOk F W N g h s ab ψ hP hWo hS hC (fun y _ hy => hab y hy)
  have hH : sh_H W N g h s ab ψ := ⟨hp2, hh, hP, hWo, hS, hC, hNW, hNn, hab, hyp85, hch⟩
  exact ⟨fun M k Ξ hMW hker hΞ => rank_and_radical_eq_finsum_over_points hH ⟨hMW, hker, hΞ⟩, fun x => annihilates_iff_mem_radical_at_trivial_character hH x⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
