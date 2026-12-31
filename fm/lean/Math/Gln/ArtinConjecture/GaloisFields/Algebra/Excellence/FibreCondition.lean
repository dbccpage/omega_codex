import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ReducedHeightOneFibres
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CompletedLocalRingDomain
open scoped TensorProduct

theorem mul_mem_map {T A : Type} [CommRing T] [CommRing A] [Algebra T A] [Module.Flat T A]
    (Q : Ideal T) [Q.IsPrime] {s : T} (hs : s ∉ Q) {z : A}
    (h : algebraMap T A s * z ∈ Q.map (algebraMap T A)) : z ∈ Q.map (algebraMap T A) := by
  have hs' : Ideal.Quotient.mk Q s ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hreg : IsSMulRegular (T ⧸ Q) s := by
    intro a b hab
    simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at hab
    exact mul_left_cancel₀ hs' hab
  have hreg' : IsSMulRegular (A ⊗[T] (T ⧸ Q)) s := hreg.lTensor A
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot A Q
  have h1 : ∀ w : A, e (Ideal.Quotient.mk _ w) = w ⊗ₜ[T] (1 : T ⧸ Q) := fun w => rfl
  have key : s • e (Ideal.Quotient.mk _ z) = s • 0 := by
    rw [smul_zero, h1, TensorProduct.smul_tmul', Algebra.smul_def, ← h1, Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
  have := hreg' key
  rwa [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem] at this

theorem homologyReduction_of {T A : Type} [CommRing T] [CommRing A] [Algebra T A] [Module.Flat T A]
    (Q : Ideal T) [Q.IsPrime] (hR : IsReduced (A ⧸ Q.map (algebraMap T A))) (y : A) (s : T) (m : ℕ) (hs : s ∉ Q)
    (h : algebraMap T A s * y ^ (m + 1) ∈ Q.map (algebraMap T A)) : y ∈ Q.map (algebraMap T A) := by
  have h2 := mul_mem_map Q hs h
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h2 ⊢
  rw [map_pow] at h2
  exact IsNilpotent.eq_zero ⟨m + 1, h2⟩

end ArtinGaloisProofs.CompletedLocalRingDomain
