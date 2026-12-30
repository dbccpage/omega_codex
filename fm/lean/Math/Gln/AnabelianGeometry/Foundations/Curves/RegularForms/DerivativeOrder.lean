import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularForms.LaurentOrder

namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem valuation_derivative_le_one {W : HPlace k E} {s : E} {φ : E →ₐ[k] LaurentSeries k}
    (hE : IsLaurentExpansionAt W s φ) {a u : E} (ha : W.1.valuation a ≤ 1)
    (hu : ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ a).coeff (n + 1)) :
    W.1.valuation u ≤ 1 := by
  rw [hE.2.2] at ha ⊢
  intro n hn
  rw [hu n]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [ha _ h, mul_zero]
  · rw [h]; simp

theorem valuation_pow_lt_valuation_derivative {W : HPlace k E} {s : E} {φ : E →ₐ[k] LaurentSeries k}
    (hE : IsLaurentExpansionAt W s φ) {a u : E} {e : ℕ}
    (hek : (e : k) ≠ 0) (hv : W.1.valuation a = W.1.valuation s ^ e)
    (hu : ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ a).coeff (n + 1)) :
    W.1.valuation s ^ e < W.1.valuation u := by
  have hs0 : W.1.valuation s ≠ 0 := Voc_unif_ne_zero W hE.1
  have hlow := (valuation_le_pow_iff_coeff_eq_zero hE a e).1 hv.le
  have hce : (φ a).coeff e ≠ 0 := by
    intro h0
    have h2 : W.1.valuation a ≤ W.1.valuation s ^ (e + 1) := by
      rw [valuation_le_pow_iff_coeff_eq_zero hE a (e + 1)]
      intro j hj
      rcases lt_or_eq_of_le (show j ≤ e by push_cast at hj; omega) with h | h
      · exact hlow j h
      · rw [h]; exact h0
    rw [hv, pow_succ] at h2
    have hpos : 0 < W.1.valuation s ^ e := pow_pos (zero_lt_iff.2 hs0) e
    have : W.1.valuation s ^ e * W.1.valuation s < W.1.valuation s ^ e :=
      mul_lt_of_lt_one_right hpos hE.1.1
    exact absurd h2 (not_le.2 this)
  by_contra hcon
  have h3 := (valuation_le_pow_iff_coeff_eq_zero hE u e).1 (not_lt.1 hcon) ((e : ℤ) - 1) (by omega)
  rw [hu, sub_add_cancel, Int.cast_natCast] at h3
  exact mul_ne_zero hek hce h3

end G
end PadicSections
