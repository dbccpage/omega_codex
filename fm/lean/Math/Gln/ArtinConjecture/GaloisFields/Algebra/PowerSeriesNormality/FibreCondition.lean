import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ReducedHeightOneFibres
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HeightOneValuativeCriterion
open scoped TensorProduct

theorem red_of {A R T : Type} [CommRing A] [CommRing R] [Algebra A R] [Module.Flat A R] [CommRing T] [Algebra A T]
    (P : Ideal T) [P.IsPrime] (hR : IsReduced ((T ⧸ P) ⊗[A] R)) (y : T ⊗[A] R) (s : T) (m : ℕ) (hs : s ∉ P)
    (h : algebraMap T (T ⊗[A] R) s * y ^ (m + 1) ∈ P.map (algebraMap T (T ⊗[A] R))) :
    y ∈ P.map (algebraMap T (T ⊗[A] R)) := by
  let g := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A P) (AlgHom.id A R)
  have hk : ∀ z, g z = 0 ↔ z ∈ P.map (algebraMap T (T ⊗[A] R)) := fun z => by
    have hker : RingHom.ker (Ideal.Quotient.mkₐ A P) = P := by
      ext a; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    rw [← RingHom.mem_ker, Algebra.TensorProduct.rTensor_ker _ (Ideal.Quotient.mkₐ_surjective A P), hker]
    rfl
  have hs' : Ideal.Quotient.mk P s ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hinj : Function.Injective (LinearMap.mulLeft A (Ideal.Quotient.mk P s)) := fun a b hab =>
    mul_left_cancel₀ hs' hab
  have hinj' := Module.Flat.rTensor_preserves_injective_linearMap (M := R) _ hinj
  have heq : ∀ w : (T ⧸ P) ⊗[A] R,
      LinearMap.rTensor R (LinearMap.mulLeft A (Ideal.Quotient.mk P s)) w = (Ideal.Quotient.mk P s ⊗ₜ[A] (1 : R)) * w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul q r => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add a b ha hb => rw [map_add, ha, hb, mul_add]
  have hgs : g (algebraMap T (T ⊗[A] R) s) = Ideal.Quotient.mk P s ⊗ₜ[A] (1 : R) := by
    simp [g, Algebra.TensorProduct.algebraMap_apply]
  have h0 := (hk _).2 h
  rw [map_mul, map_pow, hgs, ← heq] at h0
  have h1 : g y ^ (m + 1) = 0 := hinj' (by rw [h0, map_zero])
  exact (hk y).1 (IsNilpotent.eq_zero ⟨m + 1, h1⟩)

end ArtinGaloisProofs.HeightOneValuativeCriterion
