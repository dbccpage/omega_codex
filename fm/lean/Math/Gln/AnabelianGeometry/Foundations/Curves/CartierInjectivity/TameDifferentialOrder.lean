import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.LocalCoefficients

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ord_eq_zero_of_valuation_eq_one (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {V : HPlace k F} {x : F}
    (hx : x ≠ 0) (hv : V.1.valuation x = 1) : PlaceOrder₂ V x = 0 := by
  obtain ⟨t, ht⟩ := hU V
  have e := valuation_eq_zpow_placeOrder₂ hU hD hx V ht
  rw [hv, ← zpow_zero (V.1.valuation t)] at e
  exact (zpow_right_injective₀ (isUnif_valuation_pos₃ ht) (ne_of_lt ht.1) e).symm

theorem BOrdRegOutC_diff (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (hDI : DerivIntegralOfIntegralOn k F)
    {V : HPlace k F} {s T : F} (hs : IsUnif V s) (hT : T ≠ 0) {e : ℕ} (he1 : 1 ≤ e)
    (hTe : PlaceOrder₂ V T = e) (hee : ((e : ℕ) : F) = 1) :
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
  obtain ⟨ε', hε', hε'v⟩ := hDI V s hs ε (le_of_eq hvε)
  have hlt : V.1.valuation (s * ε') < V.1.valuation ε := by
    rw [map_mul, hvε]
    calc V.1.valuation s * V.1.valuation ε' ≤ V.1.valuation s * 1 := by gcongr
      _ = V.1.valuation s := mul_one _
      _ < 1 := hs.1
  have hu : V.1.valuation (s * ε' + ε) = 1 := by
    rw [Valuation.map_add_eq_of_lt_right _ hlt, hvε]
  have hu0 : s * ε' + ε ≠ 0 := by
    intro h0; rw [h0, map_zero] at hu; exact zero_ne_one hu
  refine ⟨s ^ (e - 1) * (s * ε' + ε), mul_ne_zero (pow_ne_zero _ hs0) hu0, ?_, ?_⟩
  · have hdT : dd (k := k) T = s ^ e • dd (k := k) ε + ε • dd (k := k) (s ^ e) := by
      rw [hTε]; exact Derivation.leibniz _ _ _
    have hpow : dd (k := k) (s ^ e) = (e : F) • s ^ (e - 1) • dd (k := k) s := by
      rw [Nat.cast_smul_eq_nsmul]; exact (KaehlerDifferential.D k F).leibniz_pow s e
    rw [hdT, hpow, hε', hee, one_smul, smul_smul, smul_smul, ← add_smul]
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
