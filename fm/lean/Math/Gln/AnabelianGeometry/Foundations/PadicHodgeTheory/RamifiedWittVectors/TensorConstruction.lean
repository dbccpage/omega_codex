import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.UniformizerComplete
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.QuotientComplete
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.KernelAndLifts
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.RamifiedWittTensorConstruction
open PadicSections.G.IdempotentQuotientTorsionFree PadicSections.G.RamifiedWittQuotient PadicSections.G.RamifiedWittLift PadicSections.G.TensorLiftMap PadicSections.G.RamifiedWittThetaProjection PadicSections.G.RamifiedWittProjection

section S
variable (l : ℕ) [hl : Fact l.Prime] {W M O L : Type} [CommRing W] [CommRing M] [CommRing O] [NormedField L]
  [IsUltrametricDist L] [Algebra ℤ_[l] W] [Algebra ℤ_[l] M] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L]
  (te0 : O →* W) (ζ : M) (zb : O) (n : ℕ) (nu : ℤ_[l])
  (hz : zb ^ n = 1) (hζ : ζ ^ n = 1) (hn : 0 < n) (hnu : nu * n = 1)
  (θ0 : W →ₐ[ℤ_[l]] L) (ι : M →ₐ[ℤ_[l]] L) (hιζ : ι ζ = θ0 (te0 zb))
  (pr0 : W →ₐ[ℤ_[l]] O) (ρ : M →ₐ[ℤ_[l]] O) (hρζ : ρ ζ = pr0 (te0 zb))

variable [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M]

include hz hζ hn hnu hιζ hρζ in
theorem exists_ramifiedWitt_tensor_ring (hstr : ∀ b, pr0 (te0 b) = b) (hn0 : ∀ x, ‖θ0 x‖ ≤ 1) (hι : ∀ c, ‖ι c‖ ≤ 1)
    (hker0 : ∀ a, pr0 a = 0 ↔ ∃ b, a = (l : W) * b) (hnz0 : ∀ a : W, (l : W) * a = 0 → a = 0)
    (hsep0 : ∀ y : W, (∀ m, ∃ b, y = (l : W) ^ m * b) → y = 0)
    (hcpl0 : ∀ a : ℕ → W, ∃ s, ∀ N, ∃ b, s = ∑ n ∈ Finset.range N, (l : W) ^ n * a n + (l : W) ^ N * b)
    (hlft0 : ∀ g : O →+* O, ∃ G : W →ₐ[ℤ_[l]] W, (∀ a, pr0 (G a) = g (pr0 a)) ∧ ∀ b, G (te0 b) = te0 (g b))
    (π uu vv : M) (e : ℕ) (he : 0 < e) (hπ : π ^ e = (l : M) * uu) (huv : uu * vv = 1) (hρπ : ρ π = 0)
    (hdec : ∀ c : M, ∃ i : ℕ, ∃ c', c = ζ ^ i + π * c' ∨ c = π * c') :
    ∃ (A : Type) (_ : CommRing A) (a0 : M →+* A) (pr : A →+* O) (te : O →* A) (θ : A →+* L),
      (∀ c, θ (a0 c) = ι c) ∧ (∀ b, pr (te b) = b ∧ θ (te b) = θ0 (te0 b)) ∧ (∀ a, ‖θ a‖ ≤ 1) ∧
      (∀ a, pr a = 0 ↔ ∃ b, a = a0 π * b) ∧ (∀ a, a0 π * a = 0 → a = 0) ∧
      (∀ y, (∀ m : ℕ, ∃ b, y = a0 π ^ m * b) → y = 0) ∧
      (∀ a : ℕ → A, ∃ s, ∀ N, ∃ b, s = ∑ k ∈ Finset.range N, a0 π ^ k * a k + a0 π ^ N * b) ∧
      (∀ g : O →+* O, (∀ c, g (pr (a0 c)) = pr (a0 c)) →
        ∃ G : A →+* A, (∀ c, G (a0 c) = a0 c) ∧ ∀ a, pr (G a) = g (pr a)) := by
  set a0 := a0A l te0 ζ zb n nu
  have hπA : a0 π ^ e = (l : AA l te0 ζ zb n nu) * a0 uu := by
    rw [← map_pow, hπ, map_mul, map_natCast]
  have huvA : a0 uu * a0 vv = 1 := by rw [← map_mul, huv, map_one]
  refine ⟨AA l te0 ζ zb n nu, inferInstance, a0, prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ,
    composedMultiplicativeLift l te0 ζ zb n nu, θA l te0 ζ zb n nu hz hn hnu θ0 ι hιζ,
    fun c => tensorQuotient_theta_const l te0 ζ zb n nu hz hn hnu θ0 ι hιζ c,
    fun b => ⟨pr_teichmuller_ramifiedWitt l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ hstr b, theta_teichmuller_ramifiedWitt l te0 ζ zb n nu hz hn hnu θ0 ι hιζ b⟩,
    norm_tensorQuotient_theta_le_one l te0 ζ zb n nu hz hn hnu θ0 ι hιζ hn0 hι,
    PadicSections.G.RamifiedWittKernelLifting.tensorQuotient_pr_eq_zero_iff l te0 ζ zb n nu hz hζ hn hnu pr0 ρ hρζ hker0 π uu vv e he hπ huv hρπ hdec,
    PadicSections.G.UniformizerAdicCompleteness.eq_zero_of_uniformizer_mul_eq_zero _ _ _ _ e he hπA huvA (PadicSections.G.RamifiedWittAdicCompleteness.ramifiedWitt_eq_zero_of_prime_mul_eq_zero l te0 ζ zb n nu hz hζ hn hnu hnz0),
    PadicSections.G.UniformizerAdicCompleteness.sepπ _ _ _ e hπA (PadicSections.G.RamifiedWittAdicCompleteness.ramifiedWitt_adic_separated l te0 ζ zb n nu hz hζ hn hnu hsep0),
    PadicSections.G.UniformizerAdicCompleteness.exists_uniformizer_adic_sum _ _ _ _ e he hπA huvA (PadicSections.G.RamifiedWittAdicCompleteness.ramifiedWitt_exists_adic_sum l te0 ζ zb n nu hcpl0),
    PadicSections.G.RamifiedWittKernelLifting.ramifiedWitt_exists_lift_ringHom l te0 ζ zb n nu hz hζ hn hnu pr0 ρ hρζ hstr hlft0⟩
end S
end PadicSections.G.RamifiedWittTensorConstruction
