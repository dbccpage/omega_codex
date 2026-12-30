import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LeadingTerms.MatrixAction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {g : ℕ}
theorem lift_mem_freeAlgebraHomogeneousPart (y : X.I → GeneratorFreeAlgebra₂ X) (a : ∀ i, y i ∈ freeAlgebraHomogeneousPart X 1) {k t} (h : t ∈ freeAlgebraHomogeneousPart X k) : FreeAlgebra.lift ℚ_[p] y t ∈ freeAlgebraHomogeneousPart X k :=
  freeAlgebraHomogeneousPart_induction (FreeAlgebra.lift ℚ_[p] y).toLinearMap (freeAlgebraHomogeneousPart X) (by simp) (fun k t i _ v => by
    rw [AlgHom.toLinearMap_apply, map_mul, FreeAlgebra.lift_ι_apply]; exact freeAlgebraHomogeneousPart_mul_mem v (a i) rfl) h
variable {ε : Fin g ⊕ Fin g ≃ X.I}
theorem sum_smul_iota_mem_freeAlgebraHomogeneousPart_one (s : Fin g ⊕ Fin g → ℚ_[p]) : (∑ k, s k • FreeAlgebra.ι ℚ_[p] (ε k) : GeneratorFreeAlgebra₂ X) ∈ freeAlgebraHomogeneousPart X 1 := Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (generator_mem_homogeneousPart_one _)
theorem top_degree_action_eq_rightDifferenceAction_lift {e : X.E} {S} (a : actsByMatrix ε (· ∘ X.κ e) S) {k f} (h : IsKilledByIteratedDifferences ⊤ (k + 1) f) {t} (u : t ∈ freeAlgebraHomogeneousPart X k) :
    rightDifferenceAction X t (actionPullbackEnd e f) 1 = rightDifferenceAction X (FreeAlgebra.lift ℚ_[p] (fun j => (∑ k, S (ε.symm j) k • FreeAlgebra.ι ℚ_[p] (ε k) : GeneratorFreeAlgebra₂ X)) t) f 1 := by
  have U : ∀ i, rightTranslationHom₂ (X.κ e (X.z i)) - 1 - rightDifferenceAction X (∑ k, S (ε.symm i) k • FreeAlgebra.ι ℚ_[p] (ε k)) ∈ levelLoweringOperators X 2 := fun i =>
    levelLoweringOperators_inv (levelLoweringOperators_mono (sub_mem (levelLoweringOperators_R _) (levelLoweringOperators_A (sum_smul_iota_mem_freeAlgebraHomogeneousPart_one _))) zero_le_one) (fun c f h x => by simp only [LinearMap.sub_apply, Pi.sub_apply, rightDifferenceAction_leftTranslation]; simp) fun f h => by
      have := a (f - fun _ => f 1) ((evP ⊤ 2).sub_mem h (unipotent_mono (unipotent_const _) le_rfl one_le_two)) (sub_self _) (ε.symm i)
      simpa [rightDifferenceAction_i, sub_eq_zero, LinearMap.sum_apply] using this
  have c : ∀ y, (rightTranslationHom₂ y - 1) * actionPullbackEnd e = actionPullbackEnd e * (rightTranslationHom₂ (X.κ e y) - 1) := fun y => LinearMap.ext fun f => funext fun q => by simp
  have := freeAlgebraHomogeneousPart_induction (LinearMap.mulRight ℚ_[p] (actionPullbackEnd e) ∘ₗ (rightDifferenceAction X).toLinearMap - LinearMap.mulLeft ℚ_[p] (actionPullbackEnd e) ∘ₗ (rightDifferenceAction X).toLinearMap ∘ₗ
      (FreeAlgebra.lift ℚ_[p] (fun j => (∑ k, S (ε.symm j) k • FreeAlgebra.ι ℚ_[p] (ε k) : GeneratorFreeAlgebra₂ X))).toLinearMap)
    (fun k => levelLoweringOperators X (k + 1)) (by simp) (fun k t i u v => by
      convert add_mem (levelLoweringOperators_mul (l := k + 1 + 1) (levelLoweringOperators_A u) (levelLoweringOperators_mul (actionPullbackEnd_mem_levelLoweringOperators_zero e) (U i) le_rfl) (by omega)) (levelLoweringOperators_mul v (levelLoweringOperators_A (sum_smul_iota_mem_freeAlgebraHomogeneousPart_one (ε := ε) (S (ε.symm i)))) le_rfl) using 1
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_mul, rightDifferenceAction_i,
        FreeAlgebra.lift_ι_apply, mul_assoc, c]
      generalize rightTranslationHom₂ (X.κ e (X.z i)) - 1 = r
      noncomm_ring) u
  simpa [sub_eq_zero] using congrFun (levelLoweringOperators_kill this h) 1
theorem symplecticMovesLeadingTerms_holds : SymplecticMovesLeadingTerms := by
  intro p _ X M
  obtain ⟨η, n, os⟩ := (multiplierAndOpenImage_holds M).2
  refine ⟨η, n, fun S y b m δ δ' ⟨⟨w, s⟩, d⟩ r => ?_⟩
  obtain ⟨e, -, a⟩ := os S y b
  obtain ⟨v, k⟩ := (unipotent_k0_holds p X).2.2.2.2.2.2.2.1 w e⁻¹
  have u := SymplecticGroup.symplectic_det y
  refine ⟨⟨v, Sy_iff_ev_eq_rightDifferenceAction.2 fun f h => M.e.surjective.forall.2 fun i => sub_eq_zero.1 (A.sk_inv u ⊥ (x := fun i => ev v f (X.z (M.e i)) - rightDifferenceAction X (δ' (M.e i)) f 1) (fun i => ?_) i)⟩,
    M.e.surjective.forall.2 (A.sk_inv u _ fun i => r i ▸ lift_mem_freeAlgebraHomogeneousPart _ (fun _ => sum_smul_iota_mem_freeAlgebraHomogeneousPart_one _) (d _))⟩
  have h' : IsKilledByIteratedDifferences ⊤ (m + 2) (actionPullbackEnd e f) := actionPullbackEnd_mem_levelLoweringOperators_zero e _ f h
  have c : ev v f = actionPullbackEnd e⁻¹ (ev w (actionPullbackEnd e f)) := (congrArg (ev v) (funext fun q => by simp)).trans (k (actionPullbackEnd e f))
  have := a _ (c ▸ actionPullbackEnd_mem_levelLoweringOperators_zero e⁻¹ _ _ (word_lowers_level_and_dual_derivation unipotent_an_holds s d (k := 1) h').1) (evOp_apply_one_eq_zero unipotent_an_holds (ev_ev unipotent_an_holds v) h) i
  simp only [smul_sub, Finset.sum_sub_distrib, ← this, Submodule.mem_bot, sub_eq_zero]
  rw [Function.comp_apply, c, actionPullbackEnd_apply, map_inv, MulAut.inv_apply_self, Sy_iff_ev_eq_rightDifferenceAction.1 s _ h', top_degree_action_eq_rightDifferenceAction_lift a h (d _)]
  erw [← r]
  simp [LinearMap.sum_apply]
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
