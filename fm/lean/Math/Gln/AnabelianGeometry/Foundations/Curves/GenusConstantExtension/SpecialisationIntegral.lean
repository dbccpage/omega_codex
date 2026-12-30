import Mathlib
import Gln.AnabelianGeometry.Foundations.Parts.Const

noncomputable section

namespace PadicSections
namespace G

open TensorProduct Polynomial

section
variable {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L] [Algebra k L] [Field F]
  [Algebra Om F] [Algebra L F] [Algebra k F] [IsScalarTower k Om F] [IsScalarTower k L F]

theorem homogenised_relation_of_injective {S T : Type} [CommRing S] [Field T] (f : S →+* T)
    (hf : Function.Injective f) {N : ℕ} (c : Fin N → S) (tp tq : S) (w : T)
    (hw : w * f tq = f tp) (hrel : w ^ N + ∑ i : Fin N, f (c i) * w ^ (i : ℕ) = 0) :
    tp ^ N + ∑ i : Fin N, c i * tq ^ (N - i) * tp ^ (i : ℕ) = 0 := by
  apply hf
  rw [map_zero, map_add, map_pow, map_sum, ← hw]
  have : ∀ i : Fin N, f (c i * tq ^ (N - i) * tp ^ (i : ℕ)) =
      f tq ^ N * (f (c i) * w ^ (i : ℕ)) := by
    intro i
    rw [map_mul, map_mul, map_pow, map_pow, ← hw, mul_pow]
    have h : f tq ^ N = f tq ^ (N - i) * f tq ^ (i : ℕ) := by
      rw [← pow_add]; congr 1; omega
    rw [h]; ring
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, mul_pow, mul_comm (w ^ N),
    ← mul_add, hrel, mul_zero]

theorem div_root_of_homogenised_relation {T : Type} [Field T] {N : ℕ} (a : Fin N → T) (p q : T)
    (hq : q ≠ 0) (h : p ^ N + ∑ i : Fin N, a i * q ^ (N - i) * p ^ (i : ℕ) = 0) :
    (p / q) ^ N + ∑ i : Fin N, a i * (p / q) ^ (i : ℕ) = 0 := by
  have hqN : q ^ N ≠ 0 := pow_ne_zero _ hq
  apply (mul_left_cancel₀ hqN)
  rw [mul_zero, ← h, mul_add, Finset.mul_sum, div_pow, mul_div_cancel₀ _ hqN]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hqi : q ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hq
  have e : q ^ N = q ^ (N - i) * q ^ (i : ℕ) := by rw [← pow_add]; congr 1; omega
  rw [div_pow, e]
  field_simp

theorem isIntegral_of_monic_relation {A : Subalgebra k L} {N : ℕ} (a : Fin N → L)
    (ha : ∀ i, a i ∈ A) (z : L) (h : z ^ N + ∑ i : Fin N, a i * z ^ (i : ℕ) = 0) :
    IsIntegral A z := by
  refine ⟨X ^ N + ∑ i : Fin N, C (⟨a i, ha i⟩ : A) * X ^ (i : ℕ), ?_, ?_⟩
  · exact monic_X_pow_add (degree_sum_fin_lt _)
  · simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
    exact h

theorem specialisation_isIntegral_of_injective (R : Subalgebra k Om)
    (hinj : Function.Injective (TensorMulMap (L := L) (F := F) R)) (φ : R →ₐ[k] k)
    (y : L) (w : F) (tp tq : R ⊗[k] L)
    (hw : w * TensorMulMap (F := F) R tq = TensorMulMap (F := F) R tp)
    (hq : TensorSpecialisation φ tq ≠ 0) {N : ℕ} (c : Fin N → R ⊗[k] L)
    (hc : ∀ i, TensorSpecialisation φ (c i) ∈ Algebra.adjoin k ({y} : Set L))
    (hrel : w ^ N + ∑ i : Fin N, TensorMulMap (F := F) R (c i) * w ^ (i : ℕ) = 0) :
    IsIntegral (Algebra.adjoin k ({y} : Set L))
      (TensorSpecialisation φ tp / TensorSpecialisation φ tq) := by
  have hE := homogenised_relation_of_injective (TensorMulMap (F := F) R).toRingHom hinj c tp tq w
    hw hrel
  have hE' := congrArg (TensorSpecialisation φ) hE
  rw [map_zero, map_add, map_pow, map_sum] at hE'
  simp only [map_mul, map_pow] at hE'
  exact isIntegral_of_monic_relation _ hc _ (div_root_of_homogenised_relation _ _ _ hq hE')

end

end G
end PadicSections
