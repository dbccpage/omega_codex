import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped TensorProduct

variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem c3_unit_lift {v : R ⊗[E.κ] E.W} (h : IsUnit (Algebra.TensorProduct.map R.r (AlgHom.id E.κ E.W) v)) : IsUnit v := by
  set φ := Algebra.TensorProduct.map R.r (AlgHom.id E.κ E.W) with hφ
  set ι := Algebra.TensorProduct.map (Algebra.ofId E.κ R) (AlgHom.id E.κ E.W) with hι
  have φι : ∀ z, φ (ι z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hφ, hι, Algebra.TensorProduct.map_tmul]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  let J : Ideal (R ⊗[E.κ] E.W) := (maximalIdeal R).map (Algebra.TensorProduct.includeLeft : R →ₐ[E.κ] R ⊗[E.κ] E.W)
  have memJ : ∀ z, z - ι (φ z) ∈ J := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have e : a ⊗ₜ[E.κ] b - ι (φ (a ⊗ₜ[E.κ] b)) =
          (Algebra.TensorProduct.includeLeft : R →ₐ[E.κ] R ⊗[E.κ] E.W) (a - algebraMap E.κ R (R.r a)) * ((1 : R) ⊗ₜ b) := by
        simp [hφ, hι, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.sub_tmul, Algebra.ofId_apply]
        rw [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul]
      rw [e]
      refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_max_of_r ?_))
      rw [map_sub, AlgHom.commutes]
      simp
    | add a b ha hb =>
      have e : a + b - ι (φ (a + b)) = (a - ι (φ a)) + (b - ι (φ b)) := by rw [map_add, map_add]; abel
      rw [e]
      exact J.add_mem ha hb
  obtain ⟨t, ht⟩ := maximalIdeal_nilpotent (R := R)
  have nilJ : J ^ t = ⊥ := by
    show ((maximalIdeal R).map (Algebra.TensorProduct.includeLeft : R →ₐ[E.κ] R ⊗[E.κ] E.W)) ^ t = ⊥
    rw [← Ideal.map_pow, ht, Ideal.map_bot]
  obtain ⟨u, hu⟩ := h
  have hz : φ (v * ι ↑u⁻¹) = 1 := by rw [map_mul, φι, ← hu, Units.mul_inv]
  have hJ := memJ (v * ι ↑u⁻¹)
  rw [hz, map_one] at hJ
  have nil : IsNilpotent (v * ι ↑u⁻¹ - 1) := ⟨t, by
    have h2 := Ideal.pow_mem_pow hJ t
    rwa [nilJ, Ideal.mem_bot] at h2⟩
  have hu2 := nil.isUnit_one_add
  simp only [add_sub_cancel] at hu2
  exact isUnit_of_mul_isUnit_left hu2

theorem c3_rTensor_eq {A : Type} [CommRing A] [Algebra E.κ A] (f : R →ₐ[E.κ] A) (v : R ⊗[E.κ] E.W) :
    f.toLinearMap.rTensor _ v = Algebra.TensorProduct.map f (AlgHom.id E.κ E.W) v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.map_tmul]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem c3_unit_lift' {v : R ⊗[E.κ] E.W} (h : IsUnit ((R.r : R →ₐ[E.κ] E.κ).toLinearMap.rTensor _ v)) : IsUnit v :=
  c3_unit_lift (by rwa [c3_rTensor_eq] at h)
end ArtinAllFieldsProofs.KuranishiAtP
