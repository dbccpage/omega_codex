import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.SemilinearActionOnForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.TowerInAlgebraicClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.AutomorphismLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.KernelStabilityGeneral

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion ProPGrothendieck.SenTheoryCharts
theorem curveCyclotomicOnHomology_of_fullTowerExistence : ProPGrothendieck.SurfaceActionWeightCriterion.FullTowerExistence → ProPGrothendieck.SurfaceActionWeightCriterion.CurveCyclotomicOnHomology := by
  intro hX p _ Y Z X π T Φ ⟨hF, hO, _, _, _, hpr⟩ e
  obtain ⟨h1, h2, -⟩ := hO e
  obtain ⟨⟨R⟩, hR⟩ := rep_of p X.Ω Y.Q T
  obtain ⟨hg, hk⟩ := (hR R fun N hN _ => Y.pro ⟨N, hN⟩).2 _ hF
  replace hk := fun γ h => hk γ ((CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ ∅ γ).2 h)
  have hG : CurveSurfaceGroup.Grp p (∅ : Finset (Place X.Ω R.M)) R.π := ⟨R.cont, R.surj, fun γ =>
    ⟨(genus_eq_iff_ker_le_unramifiedKernel (hX p X).1 ⟨R.iR, R.iD, R.iS, hg⟩ (presentation_of_isProPSurfaceGroup Y.sf) R.π R.cont R.surj hk).1 rfl γ, hk γ⟩⟩
  obtain ⟨Ψ, hΨ⟩ := exists_algebraicClosure_equiv_of_towerField_equiv R R (Φ e)
  obtain ⟨a, ha⟩ := exists_ringEquiv_restrict_of_range_stable R.j.toRingHom (Φ e) fun w => ((R.fix _).trans ⟨fun h d => (Φ e).injective (by rw [h2, h]), fun h d => by
    obtain ⟨d, rfl⟩ := (Z.κ e).surjective d
    rw [← h2, h]⟩).trans (R.fix w).symm
  replace ha : ∀ m, R.j (a m) = Φ e (R.j m) := ha
  refine actsOnSecondHomologyBy_of_semilinear (presentation_of_isProPSurfaceGroup Y.sf).1 R.π hG (ε := fun m => X.c (X.ζ m)) (fun m => ⟨(X.ep m).1.map_of_injective X.c.injective, by rw [← map_pow, (X.ep m).2]⟩)
    (π e).toRingEquiv _ (fun m => ?_) a Ψ (fun c => R.j.injective ?_) (fun z => ?_) _ fun γ γ' h => T.inj (RingEquiv.ext fun z => ?_)
  · rw [← map_pow, ← padicCyclotomicChar_bar m _ (X.ep m).1.pow_eq_one, hpr]
    exact (AlgEquiv.restrictNormal_commutes (π e) _ _).symm
  · show R.j _ = R.j _
    rw [ha, R.j.commutes, R.j.commutes, h1]
    rfl
  · rw [← R.ovr, ← R.ovr, hΨ, ha]
  · obtain ⟨z, rfl⟩ := (Φ e).surjective z
    apply R.ι.injective
    rw [← h2, R.eqv, ← hΨ, ← hΨ, h, R.eqv]
end ProPGrothendieck.SurfaceActionWeightCriterion
