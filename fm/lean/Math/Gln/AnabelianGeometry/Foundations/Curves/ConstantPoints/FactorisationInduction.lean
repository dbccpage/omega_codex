import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.SpanDecomposition
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.UnitsAtPlace

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra k A] [Field F]
  [Algebra A F] [Algebra L F]

def HasUniformizerFactorisation (A : Type) [Field A] [Algebra A F] (V : HPlace k L) (t : L) (d : F) : Prop :=
  ∃ (n : ℕ) (c : A) (u' : F), u' ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L)) ∧
    c ≠ 0 ∧ d = algebraMap L F t ^ n * (algebraMap A F c + algebraMap L F t * u')

theorem hasUniformizerFactorisation_of_pow_le
    (hkc : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (V : HPlace k L) (hV : V.deg = 1) {t : L} (ht : IsUnif V t) (P : HPlace A F)
    (hPV : P.1.comap (algebraMap L F) = V.1) {τ : F} (hτ : IsUnif P τ) (N : ℕ) :
    ∀ d ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L)), d ≠ 0 →
      P.1.valuation τ ^ N ≤ P.1.valuation d → HasUniformizerFactorisation A V t d := by
  have hτ0 : P.1.valuation τ ≠ 0 := Voc_unif_ne_zero P hτ
  have htP := valuation_algebraMap_unif_lt_one V P hPV ht
  induction N with
  | zero =>
    intro d hd hd0 hv
    obtain ⟨c, d', hd', e⟩ := exists_eq_const_add_unif_mul hkc V hV ht hd
    by_cases hc : c = 0
    · exfalso
      rw [e, hc, map_zero, zero_add, map_mul, pow_zero] at hv
      have : P.1.valuation (algebraMap L F t) * P.1.valuation d' < 1 :=
        mul_lt_one_of_lt_of_le htP ((P.1.valuation_le_one_iff _).2 (mem_place_of_mem_span_image V P hPV hd'))
      exact absurd hv (not_le.2 this)
    · exact ⟨0, c, d', hd', hc, by rw [pow_zero, one_mul]; exact e⟩
  | succ N ih =>
    intro d hd hd0 hv
    obtain ⟨c, d', hd', e⟩ := exists_eq_const_add_unif_mul hkc V hV ht hd
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_add] at e
      have hd'0 : d' ≠ 0 := by rintro rfl; apply hd0; rw [e, mul_zero]
      have hle : P.1.valuation (algebraMap L F t) ≤ P.1.valuation τ := hτ.2 _ htP
      rw [e, map_mul, pow_succ] at hv
      have h2 : P.1.valuation τ ^ N * P.1.valuation τ ≤ P.1.valuation d' * P.1.valuation τ := by
        calc P.1.valuation τ ^ N * P.1.valuation τ ≤ P.1.valuation (algebraMap L F t) * P.1.valuation d' := hv
          _ ≤ P.1.valuation τ * P.1.valuation d' := mul_le_mul_left hle _
          _ = P.1.valuation d' * P.1.valuation τ := mul_comm _ _
      have h3 : P.1.valuation τ ^ N ≤ P.1.valuation d' :=
        le_of_mul_le_mul_right h2 (zero_lt_iff.2 hτ0)
      obtain ⟨n, c', u', hu', hc', e'⟩ := ih d' hd' hd'0 h3
      exact ⟨n + 1, c', u', hu', hc', by rw [e, e', pow_succ']; ring⟩
    · exact ⟨0, c, d', hd', hc, by rw [pow_zero, one_mul]; exact e⟩

end G
end PadicSections
