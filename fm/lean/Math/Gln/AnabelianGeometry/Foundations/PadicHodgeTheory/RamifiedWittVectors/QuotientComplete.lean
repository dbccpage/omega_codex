import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.TensorComplete
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.ThetaNormBound
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.RamifiedWittAdicCompleteness
open PadicSections.G.IdempotentQuotientTorsionFree PadicSections.G.RamifiedWittQuotient PadicSections.G.RamifiedWittLift PadicSections.G.TensorLiftMap PadicSections.G.RamifiedWittThetaProjection PadicSections.G.RamifiedWittProjection

section S
variable (l : ℕ) [hl : Fact l.Prime] {W M O L : Type} [CommRing W] [CommRing M] [CommRing O] [NormedField L]
  [IsUltrametricDist L] [Algebra ℤ_[l] W] [Algebra ℤ_[l] M] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L]
  (te0 : O →* W) (ζ : M) (zb : O) (n : ℕ) (nu : ℤ_[l])
  (hz : zb ^ n = 1) (hζ : ζ ^ n = 1) (hn : 0 < n) (hnu : nu * n = 1)
  (θ0 : W →ₐ[ℤ_[l]] L) (ι : M →ₐ[ℤ_[l]] L) (hιζ : ι ζ = θ0 (te0 zb))
  (pr0 : W →ₐ[ℤ_[l]] O) (ρ : M →ₐ[ℤ_[l]] O) (hρζ : ρ ζ = pr0 (te0 zb))

variable [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M]

omit [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M] in
theorem lA : ((l : W ⊗[ℤ_[l]] M) : W ⊗[ℤ_[l]] M) = (l : W ⊗[ℤ_[l]] M) := rfl

theorem mk_l : mkA l te0 ζ zb n nu (l : W ⊗[ℤ_[l]] M) = (l : AA l te0 ζ zb n nu) := map_natCast _ _

include hz hζ hn hnu in
theorem ramifiedWitt_eq_zero_of_prime_mul_eq_zero (hnz0 : ∀ a : W, (l : W) * a = 0 → a = 0) (a : AA l te0 ζ zb n nu)
    (h : (l : AA l te0 ζ zb n nu) * a = 0) : a = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine PadicSections.G.IdempotentQuotientTorsionFree.quotient_idempotent_eq_zero_of_p_mul (wT l te0 ζ zb n) n (uT l (W := W) (M := M) nu) (tensorQuotient_uT_mul l n nu hnu)
    (wT_pow_eq_one l te0 ζ zb n hz hζ hn) (l : W ⊗[ℤ_[l]] M) (PadicSections.G.TensorAdicCompleteness.tensor_eq_zero_of_prime_mul_eq_zero l hnz0) x ?_
  rw [map_natCast]; exact h

include hz hζ hn hnu in
theorem ramifiedWitt_adic_separated (hsep0 : ∀ y : W, (∀ m, ∃ b, y = (l : W) ^ m * b) → y = 0) (y : AA l te0 ζ zb n nu)
    (h : ∀ m : ℕ, ∃ b, y = (l : AA l te0 ζ zb n nu) ^ m * b) : y = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine PadicSections.G.IdempotentQuotientTorsionFree.quotient_mk_eq_zero_of_forall_pow_mul (wT l te0 ζ zb n) n (uT l (W := W) (M := M) nu) (tensorQuotient_uT_mul l n nu hnu)
    (wT_pow_eq_one l te0 ζ zb n hz hζ hn) (l : W ⊗[ℤ_[l]] M) (PadicSections.G.TensorAdicCompleteness.tensor_eq_zero_of_forall_prime_pow_mul l hsep0) x fun m => ?_
  obtain ⟨b, hb⟩ := h m
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨b', ?_⟩
  rw [map_natCast]; exact hb

theorem ramifiedWitt_exists_adic_sum (hcpl0 : ∀ a : ℕ → W, ∃ s, ∀ N, ∃ b, s = ∑ n ∈ Finset.range N, (l : W) ^ n * a n + (l : W) ^ N * b)
    (a : ℕ → AA l te0 ζ zb n nu) : ∃ s, ∀ N, ∃ b,
      s = ∑ k ∈ Finset.range N, (l : AA l te0 ζ zb n nu) ^ k * a k + (l : AA l te0 ζ zb n nu) ^ N * b := by
  have h := PadicSections.G.UniformizerAdicCompleteness.quotient_exists_adic_series_sum (Ideal.span {1 - E l te0 ζ zb n nu}) (l : W ⊗[ℤ_[l]] M)
    (PadicSections.G.TensorAdicCompleteness.tensor_exists_adic_series_sum l hcpl0) a
  simp only [map_natCast] at h
  exact h
end S
end PadicSections.G.RamifiedWittAdicCompleteness
