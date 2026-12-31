import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.QuotientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.QuotientSenMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups AbsoluteGrothendieck.OpenSubgroupModule.OpenSubgroupAbelianisation
open AbsoluteGrothendieck.L0 (form)

theorem tw_quo (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.WeightTowerSplitting.Quo_Cut p := by
  intro H0 F _ _ _ _ _ _ ρ g a b s hH W Y H hW ho hH0 hK hY1 hY2
  have hG : GalHypS p H0 F ρ := hH.1
  obtain ⟨h, ab, hab, hon, hdim, hYab⟩ := exists_abelianisation_quotient_for_rational_forms hG hW Y hY1
  obtain ⟨act, hP, hGH⟩ := tw_ypair hG.2.2.2.2.1 Y ho hH0 hK ab hab hon hYab hY2
  obtain ⟨ψ, hψ⟩ := tw_psi (W := W) ab (fun x hx y hy => funext fun i => (hab i).2 x hx y hy)
  obtain ⟨N, hL⟩ := exists_senMatrix_on_quotient hG hW Y hP hdim hYab
  exact ⟨h, act, N, ab, ψ, hL, hP, hGH, ⟨hab, hon, hψ⟩, hdim, hYab, fun w c => ab_wt hP w c⟩

end AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
