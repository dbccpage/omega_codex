import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.IntegralCoefficients

noncomputable section

open Classical

namespace PadicSections.G
namespace DerivationRegularUniformizer

open DerivationTermValuation PBasisCoeffIntegral

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {p : ℕ}

theorem reg [CharP F p] (hp : p.Prime) (V : B.HPlace Ω F) {τ : F} (hτ : B.IsUnif V τ)
    (hD : ∀ f : F, f ≠ 0 → ∃ n : ℤ, V.1.valuation f = V.1.valuation τ ^ n)
    (hPb : ∀ f : F, ∃! a : Fin p → F, f = ∑ i, a i ^ p * τ ^ (i : ℕ))
    (dr : Derivation Ω F F) (hne : dr τ ≠ 0) (f : F) (hf : f ∈ V.1) : dr f / dr τ ∈ V.1 := by
  obtain ⟨b, hb, -⟩ := hPb f
  have hd := der_sum dr τ b
  rw [← hb] at hd
  rw [hd, mul_div_assoc, div_self hne, mul_one]
  refine sum_mem fun i _ => ?_
  have hc := coef_int hp V hτ hD b (by rw [← hb]; exact (V.1.valuation_le_one_iff f).2 hf) i
  by_cases hi : (i : ℕ) = 0
  · rw [hi, Nat.cast_zero, zero_mul, mul_zero]; exact V.1.zero_mem
  by_cases hbi : b i = 0
  · rw [hbi, zero_pow hp.ne_zero, zero_mul]; exact V.1.zero_mem
  obtain ⟨n, hn⟩ := hD _ hbi
  rw [val_term (p := p) V hτ hn, valuation_uniformizer_zpow_le_one_iff V hτ] at hc
  have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
  have hn0 : 0 ≤ n := by
    by_contra h
    push_neg at h
    have h1 : n + 1 ≤ 0 := h
    have hp0 : (0 : ℤ) ≤ p := by positivity
    nlinarith
  have hmem : b i ^ p * τ ^ ((i : ℕ) - 1) ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, val_term (p := p) V hτ hn, valuation_uniformizer_zpow_le_one_iff V hτ]
    exact add_nonneg (mul_nonneg (by positivity) hn0) (by positivity)
  have h3 : b i ^ p * (((i : ℕ) : F) * τ ^ ((i : ℕ) - 1)) =
      ((i : ℕ) : F) * (b i ^ p * τ ^ ((i : ℕ) - 1)) := by ring
  rw [h3]
  exact V.1.mul_mem _ _ (natCast_mem V.1 _) hmem

theorem val_eq_of (V : B.HPlace Ω F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : a / b ∈ V.1)
    (h2 : b / a ∈ V.1) : V.1.valuation a = V.1.valuation b := by
  have e1 := (V.1.valuation_le_one_iff _).2 h1
  have e2 := (V.1.valuation_le_one_iff _).2 h2
  rw [map_div₀] at e1 e2
  have hb0 : 0 < V.1.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
  have ha0 : 0 < V.1.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
  exact le_antisymm ((div_le_one₀ hb0).1 e1) ((div_le_one₀ ha0).1 e2)

theorem unif_val_eq (V : B.HPlace Ω F) {τ σ : F} (hτ : B.IsUnif V τ) (hσ : B.IsUnif V σ) :
    V.1.valuation τ = V.1.valuation σ :=
  le_antisymm (hσ.2 τ hτ.1) (hτ.2 σ hσ.1)

end DerivationRegularUniformizer
end PadicSections.G
