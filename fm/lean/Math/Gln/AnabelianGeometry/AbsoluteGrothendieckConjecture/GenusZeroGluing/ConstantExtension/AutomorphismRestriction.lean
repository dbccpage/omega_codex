import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.ClosureEmbedding

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia Polynomial
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

section
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω']
  {ι : Kb k →+* Ω} {ι' : Kb k →+* Ω'}

omit [IsAlgClosure (RatFunc K) Ω'] in
theorem aut_fixes_affine_coordinate (γ : Ω' ≃ₐ[RatFunc K] Ω') (u v : K) : γ (bcS (Ω' := Ω') u v) = bcS u v := by
  have hK : ∀ c : K, γ (algebraMap K Ω' c) = algebraMap K Ω' c := fun c => by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) Ω', AlgEquiv.commutes]
  rw [bcS, map_mul, map_sub, hK, hK, tt, AlgEquiv.commutes]

theorem aut_comp_closureEmbedding_ratFunc (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (γ : Ω' ≃ₐ[RatFunc K] Ω') :
    (γ.toRingEquiv.toRingHom).comp ((closureEmbedding hι hι' u hv).comp (algebraMap (RatFunc k) Ω)) =
      (closureEmbedding hι hι' u hv).comp (algebraMap (RatFunc k) Ω) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, RatFunc.algebraMap_C]
    rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply, closureEmbedding_algebraMap₂]
    show γ (algebraMap K Ω' _) = _
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) Ω', AlgEquiv.commutes]
  · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
    rw [show algebraMap (RatFunc k) Ω RatFunc.X = tt k Ω from rfl, closureEmbedding_coordinate]
    exact aut_fixes_affine_coordinate γ u v

theorem aut_closureEmbedding_algebraMap (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (γ : Ω' ≃ₐ[RatFunc K] Ω')
    (f : RatFunc k) : γ (closureEmbedding hι hι' u hv (algebraMap (RatFunc k) Ω f)) = closureEmbedding hι hι' u hv (algebraMap (RatFunc k) Ω f) :=
  RingHom.congr_fun (aut_comp_closureEmbedding_ratFunc hι hι' u hv γ) f

theorem exists_closureEmbedding_eq_aut (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (γ : Ω' ≃ₐ[RatFunc K] Ω') (z : Ω) :
    ∃ z' : Ω, closureEmbedding hι hι' u hv z' = γ (closureEmbedding hι hι' u hv z) := by
  have := isAlgClosed_of_isAlgClosure_ratFunc k Ω
  have := IsAlgClosure.isAlgebraic (R := RatFunc k) (K := Ω)
  set J := closureEmbedding hι hι' u hv
  have hP : minpoly (RatFunc k) z ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)
  have hf : (minpoly (RatFunc k) z).map (algebraMap (RatFunc k) Ω) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap (RatFunc k) Ω).injective).2 hP
  have h0 : (minpoly (RatFunc k) z).eval₂ (J.comp (algebraMap (RatFunc k) Ω)) (J z) = 0 := by
    rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hr : (((minpoly (RatFunc k) z).map (algebraMap (RatFunc k) Ω)).map J).IsRoot (γ (J z)) := by
    rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map]
    have h1 := congrArg γ h0
    rw [map_zero] at h1
    rw [← h1]
    have h2 := Polynomial.hom_eval₂ (minpoly (RatFunc k) z) (J.comp (algebraMap (RatFunc k) Ω))
      γ.toRingEquiv.toRingHom (J z)
    rw [aut_comp_closureEmbedding_ratFunc] at h2
    exact h2.symm
  obtain ⟨x, hx⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hf hr
  exact ⟨x, hx⟩

def closureRestrictFun (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (γ : Ω' ≃ₐ[RatFunc K] Ω') (z : Ω) : Ω :=
  (exists_closureEmbedding_eq_aut hι hι' u hv γ z).choose

theorem closureEmbedding_closureRestrictFun (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (γ : Ω' ≃ₐ[RatFunc K] Ω') (z : Ω) :
    closureEmbedding hι hι' u hv (closureRestrictFun hι hι' u hv γ z) = γ (closureEmbedding hι hι' u hv z) :=
  (exists_closureEmbedding_eq_aut hι hι' u hv γ z).choose_spec

def closureRestrictAlgHom (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (γ : Ω' ≃ₐ[RatFunc K] Ω') :
    Ω →ₐ[RatFunc k] Ω where
  toFun := closureRestrictFun hι hι' u hv γ
  map_one' := (closureEmbedding hι hι' u hv).injective (by rw [closureEmbedding_closureRestrictFun, map_one, map_one])
  map_mul' a b := (closureEmbedding hι hι' u hv).injective (by rw [closureEmbedding_closureRestrictFun, map_mul, map_mul, map_mul, closureEmbedding_closureRestrictFun, closureEmbedding_closureRestrictFun])
  map_zero' := (closureEmbedding hι hι' u hv).injective (by rw [closureEmbedding_closureRestrictFun, map_zero, map_zero])
  map_add' a b := (closureEmbedding hι hι' u hv).injective (by rw [closureEmbedding_closureRestrictFun, map_add, map_add, map_add, closureEmbedding_closureRestrictFun, closureEmbedding_closureRestrictFun])
  commutes' f := (closureEmbedding hι hι' u hv).injective (by rw [closureEmbedding_closureRestrictFun, aut_closureEmbedding_algebraMap])

theorem closureRestrictAlgHom_bijective (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (γ : Ω' ≃ₐ[RatFunc K] Ω') :
    Function.Bijective (closureRestrictAlgHom hι hι' u hv γ) := by
  have := IsAlgClosure.isAlgebraic (R := RatFunc k) (K := Ω)
  exact Algebra.IsAlgebraic.algHom_bijective _

end
end
end AbsoluteGrothendieck.GenusZeroProLGluing
