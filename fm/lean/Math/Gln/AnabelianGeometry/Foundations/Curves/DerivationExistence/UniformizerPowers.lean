import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.NonPowerElement

noncomputable section

open Classical

namespace PadicSections.G
namespace DerivationTermValuation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {p : ℕ}

theorem der_pow [CharP F p] (dr : Derivation Ω F F) (a : F) : dr (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem der_sum [CharP F p] (dr : Derivation Ω F F) (τ : F) (b : Fin p → F) :
    dr (∑ i, b i ^ p * τ ^ (i : ℕ)) = (∑ i : Fin p, b i ^ p * (((i : ℕ) : F) * τ ^ ((i : ℕ) - 1))) * dr τ := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, der_pow (p := p) dr (b i), Derivation.leibniz_pow dr τ]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]
  ring

theorem derivation_ne_zero_of_pBasis [CharP F p] (dr : Derivation Ω F F) {τ t₀ : F}
    (hPb : ∀ f : F, ∃! a : Fin p → F, f = ∑ i, a i ^ p * τ ^ (i : ℕ)) (h1 : dr t₀ = 1) : dr τ ≠ 0 := by
  intro h0
  obtain ⟨a, ha, -⟩ := hPb t₀
  have h2 := der_sum dr τ a
  rw [← ha, h0, mul_zero, h1] at h2
  exact one_ne_zero h2

theorem val_term (V : B.HPlace Ω F) {τ b : F} (hτ : B.IsUnif V τ) {n : ℤ}
    (hn : V.1.valuation b = V.1.valuation τ ^ n) (i : ℕ) :
    V.1.valuation (b ^ p * τ ^ i) = V.1.valuation τ ^ ((p : ℤ) * n + i) := by
  have h0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  rw [map_mul, map_pow, map_pow, hn, ← zpow_natCast, ← zpow_mul, ← zpow_natCast (V.1.valuation τ) i,
    ← zpow_add₀ h0, mul_comm n]

theorem valuation_uniformizer_zpow_le_one_iff (V : B.HPlace Ω F) {τ : F} (hτ : B.IsUnif V τ) (m : ℤ) :
    V.1.valuation τ ^ m ≤ 1 ↔ 0 ≤ m := by
  have h0 : 0 < V.1.valuation τ := zero_lt_iff.2 (B.Voc_unif_ne_zero V hτ)
  have := zpow_le_zpow_iff_right_of_lt_one₀ h0 hτ.1 (m := m) (n := 0)
  rwa [zpow_zero] at this

end DerivationTermValuation
end PadicSections.G
