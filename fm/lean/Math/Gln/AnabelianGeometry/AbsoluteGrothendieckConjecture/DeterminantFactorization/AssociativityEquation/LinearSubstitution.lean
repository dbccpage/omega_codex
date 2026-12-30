import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations
namespace AbsoluteGrothendieck.DeterminantFactorization.AssociativityEquation
open MvPolynomial Matrix
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def as_σ {d d' : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d' + 1)) K) :
    MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin (d' + 1)) K := aeval fun a => ∑ l, C (A a l) * X l
theorem as_σ_X {d d' : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d' + 1)) K) (a : Fin (d + 1)) :
    as_σ A (X a) = ∑ l, C (A a l) * X l := aeval_X _ _
theorem as_σ_le {d d' : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d' + 1)) K) (hA : ∀ a l, ‖A a l‖ ≤ 1)
    (P : MvPolynomial (Fin (d + 1)) K) : mvGaussNorm (as_σ A P) ≤ mvGaussNorm P := by
  have gC : ∀ c : K, mvGaussNorm (C c : MvPolynomial (Fin (d' + 1)) K) = ‖c‖ := fun c => mvPolyGaussNorm_C c
  have gX : ∀ l, mvGaussNorm (X l : MvPolynomial (Fin (d' + 1)) K) = 1 := fun l => mvPolyGaussNorm_X l
  have hy : ∀ a, mvGaussNorm (as_σ A (X a)) ≤ 1 := fun a => by
    rw [as_σ_X]
    exact mvGaussNorm_sum_le _ _ zero_le_one fun l _ => by rw [mvGaussNorm_mul, gC, gX, mul_one]; exact hA a l
  have hm : ∀ (s : Fin (d + 1) →₀ ℕ) (c : K), mvGaussNorm (as_σ A (monomial s c)) ≤ ‖c‖ := fun s => by
    induction s using Finsupp.induction_linear with
    | zero => intro c; rw [← C_apply, algHom_C, algebraMap_eq, gC]
    | add s t hs ht =>
      intro c
      rw [← mul_one c, ← monomial_mul, map_mul, mvGaussNorm_mul, norm_mul]
      exact mul_le_mul (hs c) (ht 1) (mvGaussNorm_nonneg _) (norm_nonneg _)
    | single a n =>
      intro c
      rw [← C_mul_X_pow_eq_monomial, map_mul, mvGaussNorm_mul, algHom_C, algebraMap_eq, gC, map_pow]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      induction n with
      | zero => rw [pow_zero, mvGaussNorm_one]
      | succ n ih => rw [pow_succ, mvGaussNorm_mul]; exact mul_le_one₀ ih (mvGaussNorm_nonneg _) (hy a)
  conv_lhs => rw [P.as_sum, map_sum]
  exact mvGaussNorm_sum_le _ _ (mvGaussNorm_nonneg _) fun s _ => (hm s _).trans (norm_coeff_le_mvGaussNorm P s)
theorem as_σ_inv {d d' : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d' + 1)) K) (Bm : Matrix (Fin (d' + 1)) (Fin (d + 1)) K)
    (h : A * Bm = 1) (P : MvPolynomial (Fin (d + 1)) K) : as_σ Bm (as_σ A P) = P := by
  have : (as_σ Bm).comp (as_σ A) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, as_σ_X, map_sum, AlgHom.id_apply]
    simp only [map_mul, algHom_C, algebraMap_eq, as_σ_X, Finset.mul_sum, ← mul_assoc]
    simp only [← C_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, h, Matrix.one_apply]
    rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
  exact DFunLike.congr_fun this P

theorem as_emb {d d' : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d' + 1)) K) (Bm : Matrix (Fin (d' + 1)) (Fin (d + 1)) K)
    (hA : ∀ a l, ‖A a l‖ ≤ 1) (hB : ∀ a l, ‖Bm a l‖ ≤ 1) (h : A * Bm = 1) :
    ∃ e : GaussCompletion K d →+* GaussCompletion K d', Isometry e ∧ (∀ c : K, e (gaussCompletionConst K d c) = gaussCompletionConst K d' c) ∧
      ∀ a, e (gaussCompletionVar K d a) = ∑ l, gaussCompletionConst K d' (A a l) * gaussCompletionVar K d' l := by
  have hg : ∀ P, mvGaussNorm (as_σ A P) = mvGaussNorm P := fun P => le_antisymm (as_σ_le A hA P) (by
    conv_lhs => rw [← as_σ_inv A Bm h P]
    exact as_σ_le Bm hB _)
  have hinj : Function.Injective (as_σ A) := Function.LeftInverse.injective (as_σ_inv A Bm h)
  let g : MvPolynomial (Fin (d + 1)) K →+* MvRationalFunctionField K d' := (algebraMap _ (MvRationalFunctionField K d')).comp (as_σ A).toRingHom
  have hgi : Function.Injective g := (IsFractionRing.injective _ _).comp hinj
  let τ : MvRationalFunctionField K d →+* MvRationalFunctionField K d' := IsFractionRing.lift hgi
  have hτ : ∀ P, τ (algebraMap _ (MvRationalFunctionField K d) P) = algebraMap _ (MvRationalFunctionField K d') (as_σ A P) := fun P =>
    IsFractionRing.lift_algebraMap hgi P
  have hv : ∀ z, rationalGaussAbs K d' (τ z) = rationalGaussAbs K d z := fun z => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (d + 1)) K) z
    rw [map_div₀, hτ, hτ, map_div₀, map_div₀, rationalGaussAbs_algebraMap, rationalGaussAbs_algebraMap, rationalGaussAbs_algebraMap, rationalGaussAbs_algebraMap, hg, hg]
  let f : WithAbs (rationalGaussAbs K d) →+* GaussCompletion K d' :=
    ((toGaussCompletion K d').comp τ).comp (WithAbs.equiv (rationalGaussAbs K d)).toRingHom
  have hf : Isometry f := AddMonoidHomClass.isometry_of_norm f fun x => by
    show ‖toGaussCompletion K d' (τ (WithAbs.equiv (rationalGaussAbs K d) x))‖ = _
    rw [norm_toGaussCompletion_eq_rationalGaussAbs, hv]
    rfl
  let e : GaussCompletion K d →+* GaussCompletion K d' := UniformSpace.Completion.extensionHom f hf.continuous
  have he : ∀ z, e (toGaussCompletion K d z) = toGaussCompletion K d' (τ z) := fun z =>
    UniformSpace.Completion.extensionHom_coe f hf.continuous _
  have hec : Continuous e := UniformSpace.Completion.continuous_extension
  have hκ : ∀ (n : ℕ) (c : K), gaussCompletionConst K n c = toGaussCompletion K n (algebraMap _ (MvRationalFunctionField K n)
      (C c : MvPolynomial (Fin (n + 1)) K)) := fun n c => by
    rw [gaussCompletionConst, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (n + 1)) K) (MvRationalFunctionField K n), algebraMap_eq]
  refine ⟨e, AddMonoidHomClass.isometry_of_norm e fun x => ?_, fun c => ?_, fun a => ?_⟩
  · refine isClosed_property (p := fun x => ‖e x‖ = ‖x‖) denseRange_ι
      (isClosed_eq (continuous_norm.comp hec) continuous_norm) (fun z => ?_) x
    rw [he, norm_toGaussCompletion_eq_rationalGaussAbs, norm_toGaussCompletion_eq_rationalGaussAbs, hv]
  · rw [hκ, he, hτ, algHom_C, algebraMap_eq, hκ]
  · rw [gaussCompletionVar, he, hτ, as_σ_X, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul, hκ, gaussCompletionVar]

end
end AbsoluteGrothendieck.DeterminantFactorization.AssociativityEquation
