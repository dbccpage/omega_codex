import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.TameDifferentialOrder

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_differential_eq_smul_ord_ge (hDI : DerivIntegralOfIntegralOn k F) (W : HPlace k F) (s : F) (hs : IsUnif W s) (T : F)
    (n : ℕ) (hT : W.1.valuation T = W.1.valuation s ^ n) :
    ∃ u : F, dd (k := k) T = u • dd (k := k) s ∧ W.1.valuation u ≤ W.1.valuation s ^ (n - 1) := by
  have hs0 : s ≠ 0 := PadicSections.V.ne_zero_of_isUnif₁₄ hs
  have hvs : W.1.valuation s ≤ 1 := le_of_lt hs.1
  set ε : F := T / s ^ n with hεdef
  have hε1 : W.1.valuation ε ≤ 1 := by
    rw [hεdef, map_div₀, map_pow, hT, div_self (pow_ne_zero _ (by simpa using hs0))]
  obtain ⟨ε', hε', hv'⟩ := hDI W s hs ε hε1
  have hTe : T = ε * s ^ n := by rw [hεdef]; field_simp
  refine ⟨ε * ((n : F) * s ^ (n - 1)) + s ^ n * ε', ?_, ?_⟩
  · rw [hTe]
    show KaehlerDifferential.D k F (ε * s ^ n) = _
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    rw [show KaehlerDifferential.D k F ε = dd (k := k) ε from rfl, hε']
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul, smul_smul, add_smul]
    rw [mul_assoc]
  · have hn1 : W.1.valuation (n : F) ≤ 1 := by
      have : (n : F) = algebraMap k F (n : k) := by simp
      rw [this, ValuationSubring.valuation_le_one_iff]; exact W.2.1 _
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_pow]
      calc W.1.valuation ε * (W.1.valuation (n : F) * W.1.valuation s ^ (n - 1))
          ≤ 1 * (1 * W.1.valuation s ^ (n - 1)) := by gcongr
        _ = _ := by simp
    · rw [map_mul, map_pow]
      calc W.1.valuation s ^ n * W.1.valuation ε' ≤ W.1.valuation s ^ (n - 1) * 1 := by
            exact mul_le_mul' (pow_le_pow_of_le_one (by simp) hvs (Nat.sub_le n 1)) hv'
        _ = _ := mul_one _

theorem place_valuation_algebraMap_eq_one₂₀ (W : HPlace k F) {c : k} (hc : c ≠ 0) :
    W.1.valuation (algebraMap k F c) = 1 := by
  apply le_antisymm
  · rw [ValuationSubring.valuation_le_one_iff]; exact W.2.1 _
  · have h1 : W.1.valuation (algebraMap k F c⁻¹) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]; exact W.2.1 _
    have h2 : W.1.valuation (algebraMap k F c) * W.1.valuation (algebraMap k F c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    calc (1 : W.1.ValueGroup) = W.1.valuation (algebraMap k F c) *
          W.1.valuation (algebraMap k F c⁻¹) := h2.symm
      _ ≤ W.1.valuation (algebraMap k F c) * 1 := by gcongr
      _ = W.1.valuation (algebraMap k F c) := mul_one _

theorem exists_differential_eq_smul_ord_eq (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (hDI : DerivIntegralOfIntegralOn k F)
    {V : HPlace k F} {s T : F} (hs : IsUnif V s) (hT : T ≠ 0) {e : ℕ} (he1 : 1 ≤ e)
    (hTe : PlaceOrder₂ V T = e) (hee : ((e : ℕ) : k) ≠ 0) :
    ∃ h : F, h ≠ 0 ∧ dd (k := k) T = h • dd (k := k) s ∧ PlaceOrder₂ V h = (e : ℤ) - 1 := by
  have hs0 : s ≠ 0 := ne_zero_of_isUnif₁₄ hs
  have hse : s ^ e ≠ 0 := pow_ne_zero _ hs0
  set ε := T / s ^ e with hεdef
  have hε0 : ε ≠ 0 := div_ne_zero hT hse
  have hTε : T = s ^ e * ε := by rw [hεdef]; field_simp
  have hoε : PlaceOrder₂ V ε = 0 := by
    have := placeOrder_mul₂ hU hD hse hε0 V
    rw [← hTε, hTe, placeOrder_pow hU hD hs0, placeOrder_of_isUnif hU hD hs] at this
    omega
  have hvε : V.1.valuation ε = 1 := by
    rw [valuation_eq_zpow_placeOrder₂ hU hD hε0 V hs, hoε, zpow_zero]
  have hcF : ((e : ℕ) : F) = algebraMap k F (e : k) := by simp
  have hve : V.1.valuation ((e : ℕ) : F) = 1 := by rw [hcF]; exact place_valuation_algebraMap_eq_one₂₀ V hee
  obtain ⟨ε', hε', hε'v⟩ := hDI V s hs ε (le_of_eq hvε)
  have hvε2 : V.1.valuation ((e : F) * ε) = 1 := by rw [map_mul, hve, hvε, one_mul]
  have hlt : V.1.valuation (s * ε') < V.1.valuation ((e : F) * ε) := by
    rw [map_mul, hvε2]
    calc V.1.valuation s * V.1.valuation ε' ≤ V.1.valuation s * 1 := by gcongr
      _ = V.1.valuation s := mul_one _
      _ < 1 := hs.1
  have hu : V.1.valuation (s * ε' + (e : F) * ε) = 1 := by
    rw [Valuation.map_add_eq_of_lt_right _ hlt, hvε2]
  have hu0 : s * ε' + (e : F) * ε ≠ 0 := by
    intro h0; rw [h0, map_zero] at hu; exact zero_ne_one hu
  refine ⟨s ^ (e - 1) * (s * ε' + (e : F) * ε), mul_ne_zero (pow_ne_zero _ hs0) hu0, ?_, ?_⟩
  · have hdT : dd (k := k) T = s ^ e • dd (k := k) ε + ε • dd (k := k) (s ^ e) := by
      rw [hTε]; exact Derivation.leibniz _ _ _
    have hpow : dd (k := k) (s ^ e) = (e : F) • s ^ (e - 1) • dd (k := k) s := by
      rw [Nat.cast_smul_eq_nsmul]; exact (KaehlerDifferential.D k F).leibniz_pow s e
    rw [hdT, hpow, hε', smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  · rw [placeOrder_mul₂ hU hD (pow_ne_zero _ hs0) hu0, placeOrder_pow hU hD hs0, placeOrder_of_isUnif hU hD hs,
      ord_eq_zero_of_valuation_eq_one hU hD hu0 hu]
    push_cast [Nat.cast_sub he1]
    ring

end
end G
end PadicSections
