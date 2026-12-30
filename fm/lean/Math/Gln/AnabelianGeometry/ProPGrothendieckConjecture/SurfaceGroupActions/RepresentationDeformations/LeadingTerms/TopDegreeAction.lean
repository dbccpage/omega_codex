import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.RightTranslation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.Calculus

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem freeAlgebraDerivation_mem_homogeneousPart {m k} {δ : X.I → GeneratorFreeAlgebra X} (d : ∀ i, δ i ∈ HomogeneousFreeAlgebraPart X (m + 1)) {t} (h : t ∈ HomogeneousFreeAlgebraPart X k) : dw δ t ∈ HomogeneousFreeAlgebraPart X (m + k) :=
  sk_ind (dw δ) (fun k => HomogeneousFreeAlgebraPart X (m + k)) (freeAlgebraDerivation_one δ ▸ zero_mem _) (fun k t i u v => by
    rw [freeAlgebraDerivation_mul, dw_generator]; exact add_mem (sk_hmul v (sk_i i) rfl) (sk_hmul u (d i) (by omega))) h
theorem sk_main (an : LogarithmConvergenceBounds) {w : GeometricWordSpace X} {m δ} (s : HasLeadingTerm₃ w m δ) (d : ∀ i, δ i ∈ HomogeneousFreeAlgebraPart X (m + 1)) {k f} (h : IsKilledByAugmentationPower ⊤ (m + k + 1) f) :
    IsKilledByAugmentationPower ⊤ (k + 1) (ev w f) ∧ ∀ t ∈ HomogeneousFreeAlgebraPart X k, skA X t (ev w f) 1 = skA X (dw δ t) f 1 := by
  have o := ev_ev an w
  obtain ⟨L, l⟩ := o.lin
  replace l : ∀ {c f}, IsKilledByAugmentationPower ⊤ c f → ev w f = L f := fun h => l _ (mem_evS_of_polynomialOnSubgroup an isOpen_univ h)
  have L0 : L ∈ levelLoweringOperators₂ X 0 := fun c f h => l h ▸ o.pl ⊤ c f isOpen_univ h
  have L1 : ∀ {c f}, IsKilledByAugmentationPower ⊤ c f → L f 1 = 0 := fun h => l h ▸ apply_one_eq_zero_of_degreeBelow an o h
  have e : ∀ i c f, IsKilledByAugmentationPower ⊤ c f → ∀ x, ((skR (X.z i) - 1) * L - L * (skR (X.z i) - 1) - skA X (δ i)) f x = L (leftTranslation x f) (X.z i) - skA X (δ i) f x := fun i c f h x => by
    have := sk_co an o h x (X.z i)
    rw [l h, l (rightTranslation_mem_levelLoweringOperators _ c f h), l (leftTranslation_mem_levelLoweringOperators _ c f h)] at this
    simp [this]
  have e1 : ∀ f : X.F, leftTranslation 1 f = f := fun f => funext fun y => congrArg f (one_mul y)
  have U : ∀ i, (skR (X.z i) - 1) * L - L * (skR (X.z i) - 1) - skA X (δ i) ∈ levelLoweringOperators₂ X (m + 2) := fun i =>
    mem_levelLoweringOperators_of_invariant (sub_mem (sub_mem (mul_mem_levelLoweringOperators (rightTranslation_sub_one_mem_levelLoweringOperators _) L0 zero_le_one) (mul_mem_levelLoweringOperators L0 (rightTranslation_sub_one_mem_levelLoweringOperators _) zero_le_one)) (mem_levelLoweringOperators_of_le (rightDifferenceHom_mem_levelLoweringOperators (d i)) (Nat.zero_le _)))
      (fun c f h x => by rw [e i c f h, e i _ _ (leftTranslation_mem_levelLoweringOperators x c f h), e1, rightDifferenceHom_leftTranslation, mul_one]) fun f h => by rw [e i _ f h, e1, ← l h, symbol_iff_eval_eq_rightDifferenceHom.1 s f h, sub_self]
  have Lm : L ∈ levelLoweringOperators₂ X m := fun c f h => by
    induction c generalizing f with
    | zero => rw [sk_zero.1 h, map_zero]; exact (evP ⊤ _).zero_mem
    | succ c j =>
      have : IsKilledByAugmentationPower ⊤ (c - m + 1) (L f) := degreeBelow_succ_of_rightTranslation_generators (L0 _ f h).1 fun i => by
        convert (evP ⊤ (c - m)).add_mem ((evP ⊤ _).add_mem (polynomialOnSubgroup_mono (U i _ f h) le_rfl (by omega)) (polynomialOnSubgroup_mono (rightDifferenceHom_mem_levelLoweringOperators (d i) _ f h) le_rfl (by omega))) (j _ (degreeBelow_rightTranslation_sub_one h (X.z i))) using 1
        simp only [LinearMap.sub_apply _ (skA X _), LinearMap.sub_apply _ (L * _), sub_add_cancel, Module.End.mul_apply]
        rfl
      rcases le_or_gt m c with n | n
      · rwa [Nat.sub_add_comm n]
      · rw [show c - m = 0 by omega] at this
        rw [show L f = 0 from funext fun y => (sk_one this y).trans (L1 h)]
        exact (evP ⊤ _).zero_mem
  refine ⟨l h ▸ polynomialOnSubgroup_mono (Lm _ f h) le_rfl (by omega), fun t u => ?_⟩
  have := sk_ind (LinearMap.mulRight ℚ_[p] L ∘ₗ (skA X).toLinearMap - LinearMap.mulLeft ℚ_[p] L ∘ₗ (skA X).toLinearMap - (skA X).toLinearMap ∘ₗ dw δ)
    (fun k => levelLoweringOperators₂ X (m + k + 1)) (by simp [freeAlgebraDerivation_one]) (fun k t i u v => by
      convert add_mem (mul_mem_levelLoweringOperators (l := m + (k + 1) + 1) (rightDifferenceHom_mem_levelLoweringOperators u) (U i) (by omega)) (mul_mem_levelLoweringOperators v (rightTranslation_sub_one_mem_levelLoweringOperators (X.z i)) le_rfl) using 1
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, freeAlgebraDerivation_mul, dw_generator, map_mul, map_add, rightDifferenceHom_generator]
      generalize skR (X.z i) - 1 = r
      noncomm_ring) u
  have := congrFun (apply_eq_zero_of_mem_levelLoweringOperators this h) 1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Module.End.mul_apply, Pi.sub_apply,
    L1 (rightDifferenceHom_mem_levelLoweringOperators u _ f h), sub_zero, Pi.zero_apply, sub_eq_zero] at this
  rw [l h]; exact this
theorem sk_inv {K n M : Type} [CommRing K] [Fintype n] [DecidableEq n] [AddCommGroup M] [Module K M] {S : Matrix n n K} (u : IsUnit S.det) (N : Submodule K M) {x : n → M}
    (h : ∀ i, ∑ k, S i k • x k ∈ N) (j) : x j ∈ N := by
  convert N.sum_mem (t := Finset.univ) fun i _ => N.smul_mem (S⁻¹ j i) (h i)
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← mul_apply, nonsing_inv_mul S u]
  simp [one_apply]
theorem sk_sub (y : X.I → GeneratorFreeAlgebra X) (a : ∀ i, y i ∈ HomogeneousFreeAlgebraPart X 1) {k t} (h : t ∈ HomogeneousFreeAlgebraPart X k) : FreeAlgebra.lift ℚ_[p] y t ∈ HomogeneousFreeAlgebraPart X k :=
  sk_ind (FreeAlgebra.lift ℚ_[p] y).toLinearMap (HomogeneousFreeAlgebraPart X) (by simp) (fun k t i _ v => by
    rw [AlgHom.toLinearMap_apply, map_mul, FreeAlgebra.lift_ι_apply]; exact sk_hmul v (a i) rfl) h
theorem sk_lin (S : Matrix X.I X.I ℚ_[p]) (j) : (∑ k, S j k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X) ∈ HomogeneousFreeAlgebraPart X 1 := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (sk_i k)
theorem sk_act {e : X.E} {S} (a : ActsOnHomomorphismsBy e S) {k f} (h : IsKilledByAugmentationPower ⊤ (k + 1) f) {t} (u : t ∈ HomogeneousFreeAlgebraPart X k) :
    skA X t (actionPullback e f) 1 = skA X (FreeAlgebra.lift ℚ_[p] (fun j => (∑ k, S j k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X)) t) f 1 := by
  have U : ∀ i, skR (X.κ e (X.z i)) - 1 - skA X (∑ k, S i k • FreeAlgebra.ι ℚ_[p] k) ∈ levelLoweringOperators₂ X 2 := fun i =>
    mem_levelLoweringOperators_of_invariant (mem_levelLoweringOperators_of_le (sub_mem (rightTranslation_sub_one_mem_levelLoweringOperators _) (rightDifferenceHom_mem_levelLoweringOperators (sk_lin S i))) zero_le_one) (fun c f h x => by simp only [LinearMap.sub_apply, Pi.sub_apply, rightDifferenceHom_leftTranslation]; simp) fun f h => by
      have := a (f - fun _ => f 1) ((evP ⊤ 2).sub_mem h (polynomialOnSubgroup_mono (sk_const _) le_rfl one_le_two)) (sub_self _) i
      simpa [rightDifferenceHom_generator, sub_eq_zero, LinearMap.sum_apply] using this
  have c : ∀ y, (skR y - 1) * actionPullback e = actionPullback e * (skR (X.κ e y) - 1) := fun y => LinearMap.ext fun f => funext fun q => by simp
  have := sk_ind (LinearMap.mulRight ℚ_[p] (actionPullback e) ∘ₗ (skA X).toLinearMap - LinearMap.mulLeft ℚ_[p] (actionPullback e) ∘ₗ (skA X).toLinearMap ∘ₗ
      (FreeAlgebra.lift ℚ_[p] (fun j => (∑ k, S j k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X))).toLinearMap)
    (fun k => levelLoweringOperators₂ X (k + 1)) (by simp) (fun k t i u v => by
      convert add_mem (mul_mem_levelLoweringOperators (l := k + 1 + 1) (rightDifferenceHom_mem_levelLoweringOperators u) (mul_mem_levelLoweringOperators (actionPullback_mem_levelLoweringOperators e) (U i) le_rfl) (by omega)) (mul_mem_levelLoweringOperators v (rightDifferenceHom_mem_levelLoweringOperators (sk_lin S i)) le_rfl) using 1
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_mul, rightDifferenceHom_generator,
        FreeAlgebra.lift_ι_apply, mul_assoc, c]
      generalize skR (X.κ e (X.z i)) - 1 = r
      noncomm_ring) u
  simpa [sub_eq_zero] using congrFun (apply_eq_zero_of_mem_levelLoweringOperators this h) 1
theorem sk_of (an : LogarithmConvergenceBounds) (k0 : K0) (fm : GradedRingOneRelation) (os : ActionBySymplecticSimilitudes) : LeadingTermCalculusRules := by
  intro p _ X
  obtain ⟨-, -, -, -, k1, -, -, k2, k3⟩ := k0 p X
  refine ⟨fun m δ δ' c ⟨⟨w, s⟩, d⟩ ⟨⟨w', s'⟩, d'⟩ => ⟨⟨w + c • w', symbol_iff_eval_eq_rightDifferenceHom.2 fun f h i => ?_⟩, fun i => add_mem (d i) (Submodule.smul_mem _ c (d' i))⟩,
    fun m m' δ δ' ⟨⟨w, s⟩, d⟩ ⟨⟨w', s'⟩, d'⟩ => ?_, fun m δ ⟨⟨w, s⟩, d⟩ => ?_, ?_⟩
  · simp [k3, symbol_iff_eval_eq_rightDifferenceHom.1 s f h, symbol_iff_eval_eq_rightDifferenceHom.1 s' f h]
  · obtain ⟨v, e⟩ := k1 w' w
    refine ⟨⟨v, symbol_iff_eval_eq_rightDifferenceHom.2 fun f h i => ?_⟩, fun i => sub_mem (freeAlgebraDerivation_mem_homogeneousPart d (d' i)) (add_comm m' m ▸ freeAlgebraDerivation_mem_homogeneousPart d' (d i))⟩
    obtain ⟨a, b⟩ := sk_main an s d (k := m' + 1) h
    obtain ⟨a', b'⟩ := sk_main an s' d' (k := m + 1) (polynomialOnSubgroup_mono h le_rfl (by omega))
    rw [e f (mem_evS_of_polynomialOnSubgroup an isOpen_univ h), Pi.sub_apply, symbol_iff_eval_eq_rightDifferenceHom.1 s' _ a, symbol_iff_eval_eq_rightDifferenceHom.1 s _ a', b _ (d' i), b' _ (d i), map_sub]
    rfl
  · have o : mu (FreeAlgebra.ι ℚ_[p]) (FreeAlgebra.ι ℚ_[p]) ∈ HomogeneousFreeAlgebraPart X 2 :=
      Submodule.sum_mem _ fun i _ => sub_mem (sk_hmul (sk_i _) (sk_i _) rfl) (sk_hmul (sk_i _) (sk_i _) rfl)
    have z : ∀ f : X.F, ev 0 f = 0 := fun f => Finsupp.sum_zero_index
    have := (fm p X (m + 1) _ fun _ => freeAlgebraDerivation_mem_homogeneousPart d o).1 (symbol_iff_eval_eq_rightDifferenceHom.2 fun f h i => by
      obtain ⟨a, b⟩ := sk_main an s d (k := 2) h
      rw [← b _ o, ← symbol_iff_eval_eq_rightDifferenceHom.1 ((fm p X 1 _ fun _ => o).2 fun _ => TwoSidedIdeal.subset_span rfl) _ a i, z, z]) (.inl ⟨0, by have := X.sf.1; omega⟩)
    convert this using 1
    simp only [mu, map_sum, map_sub, freeAlgebraDerivation_mul, dw_generator, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel
  obtain ⟨η, n, os⟩ := (os p X).2
  refine ⟨η, n, fun S y b m δ δ' ⟨⟨w, s⟩, d⟩ r => ?_⟩
  obtain ⟨e, -, a⟩ := os S y b
  obtain ⟨v, k⟩ := k2 w e⁻¹
  have u := SymplecticGroup.symplectic_det y
  refine ⟨⟨v, symbol_iff_eval_eq_rightDifferenceHom.2 fun f h i => sub_eq_zero.1 (sk_inv u ⊥ (x := fun i => ev v f (X.z i) - skA X (δ' i) f 1) (fun i => ?_) i)⟩,
    sk_inv u _ fun i => r i ▸ sk_sub _ (sk_lin S) (d i)⟩
  have h' : IsKilledByAugmentationPower ⊤ (m + 2) (actionPullback e f) := actionPullback_mem_levelLoweringOperators e _ f h
  have c : ev v f = actionPullback e⁻¹ (ev w (actionPullback e f)) := (congrArg (ev v) (funext fun q => by simp)).trans (k (actionPullback e f))
  have := a _ (c ▸ actionPullback_mem_levelLoweringOperators e⁻¹ _ _ (sk_main an s d (k := 1) h').1) (apply_one_eq_zero_of_degreeBelow an (ev_ev an v) h) i
  simp only [smul_sub, Finset.sum_sub_distrib, ← this, Submodule.mem_bot, sub_eq_zero]
  rw [c, actionPullback_apply, map_inv, MulAut.inv_apply_self, symbol_iff_eval_eq_rightDifferenceHom.1 s _ h', sk_act a h (d i), ← r]
  simp [LinearMap.sum_apply]
end ProPGrothendieck.SurfaceGroupOuterActions.A
