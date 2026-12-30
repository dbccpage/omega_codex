import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.FreeModuleComplete
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.UniformizerComplete
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.QuotientDecomposition
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.TensorAdicCompleteness
open PadicSections.G.IdempotentQuotientTorsionFree PadicSections.G.RamifiedWittQuotient PadicSections.G.RamifiedWittLift

section T
variable (l : ℕ) [hl : Fact l.Prime] {W M : Type} [CommRing W] [CommRing M]
  [Algebra ℤ_[l] W] [Algebra ℤ_[l] M] [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M]

omit [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M] in
theorem lsmul (m : ℕ) (t : W ⊗[ℤ_[l]] M) :
    (l : W ⊗[ℤ_[l]] M) ^ m * t = ((l : W) ^ m) • t := by
  rw [Algebra.smul_def, map_pow, map_natCast]

theorem tensor_eq_zero_of_prime_mul_eq_zero (hnz : ∀ a : W, (l : W) * a = 0 → a = 0) (t : W ⊗[ℤ_[l]] M)
    (h : (l : W ⊗[ℤ_[l]] M) * t = 0) : t = 0 := by
  refine PadicSections.G.FreeModuleAdicCompleteness.free_eq_zero_of_smul_eq_zero (Algebra.TensorProduct.basis W (Module.Free.chooseBasis ℤ_[l] M)) (l : W) hnz t ?_
  have := lsmul l 1 t
  rw [pow_one, pow_one] at this
  rw [← this, h]

theorem tensor_eq_zero_of_forall_prime_pow_mul (hsep : ∀ y : W, (∀ m, ∃ b, y = (l : W) ^ m * b) → y = 0) (y : W ⊗[ℤ_[l]] M)
    (h : ∀ m : ℕ, ∃ b, y = (l : W ⊗[ℤ_[l]] M) ^ m * b) : y = 0 := by
  refine PadicSections.G.FreeModuleAdicCompleteness.eq_zero_of_forall_exists_eq_pow_smul (Algebra.TensorProduct.basis W (Module.Free.chooseBasis ℤ_[l] M)) (l : W) hsep y
    fun m => ?_
  obtain ⟨b, hb⟩ := h m
  exact ⟨b, by rw [hb, lsmul]⟩

theorem tensor_exists_adic_series_sum (hcpl : ∀ a : ℕ → W, ∃ s, ∀ N, ∃ b, s = ∑ n ∈ Finset.range N, (l : W) ^ n * a n + (l : W) ^ N * b)
    (a : ℕ → W ⊗[ℤ_[l]] M) : ∃ s, ∀ N, ∃ b,
      s = ∑ n ∈ Finset.range N, (l : W ⊗[ℤ_[l]] M) ^ n * a n + (l : W ⊗[ℤ_[l]] M) ^ N * b := by
  obtain ⟨s, hs⟩ := PadicSections.G.FreeModuleAdicCompleteness.free_exists_adic_series_sum (Algebra.TensorProduct.basis W (Module.Free.chooseBasis ℤ_[l] M)) (l : W) hcpl a
  refine ⟨s, fun N => ?_⟩
  obtain ⟨b, hb⟩ := hs N
  refine ⟨b, ?_⟩
  rw [hb, lsmul]
  congr 1
  exact Finset.sum_congr rfl fun n _ => (lsmul l n (a n)).symm
end T
end PadicSections.G.TensorAdicCompleteness
