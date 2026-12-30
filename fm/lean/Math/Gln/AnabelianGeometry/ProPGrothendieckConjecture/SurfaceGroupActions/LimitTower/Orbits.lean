import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TranslateSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.CommonImagePoints

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial Classical
open scoped Matrix TensorProduct
section
variable {k G : Type} [Field k] [Group G] [Fintype G] {h R : ℕ} (ρ ρ' : G →* Matrix (Fin h) (Fin h) k) {F F' : MvPolynomial (Fin h ⊕ Fin h) k}
theorem orb_eqv (hF : IsFormWithoutRadical R F) (hF' : IsFormWithoutRadical R F') {g g' : Fin h → Fin h → k} (hg : (Matrix.of g).det ≠ 0) (hg' : (Matrix.of g').det ≠ 0)
    (H : ∀ u, pb ρ F g u = pb ρ' F' g' u) : Eqv ρ F ρ' F' := by
  have s := translatesSpanMap_surj ρ hg
  have s' := translatesSpanMap_surj ρ' hg'
  have hk : ∀ w, translatesSpanMap ρ g w = 0 ↔ translatesSpanMap ρ' g' w = 0 := fun w => by
    rw [orb_rad _ hF s, orb_rad _ hF' s']
    simp only [H]
  obtain ⟨r, hr⟩ := (translatesSpanMap ρ g).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  have hA : ∀ u, LinearMap.toMatrix' (translatesSpanMap ρ' g' ∘ₗ r) *ᵥ translatesSpanMap ρ g u = translatesSpanMap ρ' g' u := fun u => by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, ← hk, map_sub, ← LinearMap.comp_apply, hr]
    simp
  refine ⟨LinearMap.toMatrix' (translatesSpanMap ρ' g' ∘ₗ r), ?_, fun q => ?_, fun a b => ?_⟩
  · refine (@Matrix.mulVec_surjective_iff_isUnit _ (_) _ _ _ _).1 fun a => ?_
    obtain ⟨u, rfl⟩ := s' a
    exact ⟨_, hA u⟩
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    obtain ⟨u, hu⟩ := s (Pi.single i 1)
    rw [← hu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← translatesSpanMap_shift, hA, hA, translatesSpanMap_shift]
  · obtain ⟨u, rfl⟩ := s a
    obtain ⟨v, rfl⟩ := s b
    rw [hA, hA, ← pb_sumElim_eq_eval_translatesSpanMap, ← pb_sumElim_eq_eval_translatesSpanMap, H]
end
theorem orb_main : EqualRelationsEqualOrbits := by
  intro k G _ _ _ _ _ h R _ ρ ρ' F F' hF hF' H
  obtain ⟨ψ, ψ', h1, h2, h3⟩ := orb_pt (gridValuesAlgHom h R ρ F) (gridValuesAlgHom h R ρ' F')
    (fun p => ⟨gridValuesAlgHom_ker _ _ hF.1 hF.2.1 fun n => (H n).le, gridValuesAlgHom_ker _ _ hF'.1 hF.2.1 fun n => (H n).ge⟩)
    (Matrix.det_mvPolynomialX_ne_zero (Fin h) k) (Matrix.det_mvPolynomialX_ne_zero (Fin h) k)
  rw [AlgHom.map_det] at h1 h2
  refine orb_eqv ρ ρ' hF hF' (g := fun i j => ψ (X (i, j))) (g' := fun i j => ψ' (X (i, j))) h1 h2 (orb_grid _ _ hF.1 hF'.1 _ _ fun μ => ?_)
  have := h3 (X μ)
  rwa [gridValuesAlgHom_map, gridValuesAlgHom_map, translatesPullback_self, translatesPullback_self] at this
theorem orb_of : GridRelationsBaseChange → EqualRelationsEqualOrbits := fun _ => orb_main
end ProPGrothendieck.SurfaceActionLimitTower.C
