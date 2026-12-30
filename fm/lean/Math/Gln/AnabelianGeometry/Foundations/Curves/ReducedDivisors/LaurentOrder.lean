import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.LaurentResidues

namespace PadicSections
namespace G

open B V

theorem zpow_le_zpow_iff_of_ne_zero_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h0 : γ ≠ 0)
    (h1 : γ < 1) {a b : ℤ} : γ ^ a ≤ γ ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) h1

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}

theorem valuation_le_zpow_iff_coeff_eq_zero₂ (hE : IsLaurentExpansionAt V t φ) (f : F) (n : ℤ) :
    V.1.valuation f ≤ V.1.valuation t ^ n ↔ ∀ m : ℤ, m < n → (φ f).coeff m = 0 := by
  rw [← mul_zpow_neg_mem_iff_coeff_eq_zero hE f n, ← V.1.valuation_le_one_iff, map_mul, map_zpow₀, zpow_neg]
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V hE.1
  have hp : 0 < V.1.valuation t ^ n := zero_lt_iff.2 (zpow_ne_zero _ ht0)
  rw [mul_inv_le_iff₀ hp, one_mul]

theorem le_divisor_iff_coeff_eq_zero (hE : IsLaurentExpansionAt V t φ) {f : F} {D : HDiv k F} (hD : IsDivOf k F f D)
    (n : ℤ) : n ≤ D V ↔ ∀ m : ℤ, m < n → (φ f).coeff m = 0 := by
  rw [← valuation_le_zpow_iff_coeff_eq_zero₂ hE f n, hD V t hE.1, zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero V hE.1) hE.1.1]

theorem coeff_divisor_order_ne_zero (hE : IsLaurentExpansionAt V t φ) {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) :
    (φ f).coeff (D V) ≠ 0 := by
  intro h
  have h2 : D V + 1 ≤ D V := (le_divisor_iff_coeff_eq_zero hE hD (D V + 1)).2 fun m hm => by
    rcases lt_or_eq_of_le (show m ≤ D V by omega) with h3 | h3
    · exact (le_divisor_iff_coeff_eq_zero hE hD (D V)).1 le_rfl m h3
    · rw [h3]; exact h
  omega

theorem divisor_apply_eq_iff_coeff (hE : IsLaurentExpansionAt V t φ) {f : F} {D : HDiv k F} (hD : IsDivOf k F f D)
    (n : ℤ) : D V = n ↔ (∀ m : ℤ, m < n → (φ f).coeff m = 0) ∧ (φ f).coeff n ≠ 0 := by
  constructor
  · rintro rfl; exact ⟨(le_divisor_iff_coeff_eq_zero hE hD _).1 le_rfl, coeff_divisor_order_ne_zero hE hD⟩
  · rintro ⟨h1, h2⟩
    have a := (le_divisor_iff_coeff_eq_zero hE hD n).2 h1
    rcases lt_or_eq_of_le a with b | b
    · exact absurd ((le_divisor_iff_coeff_eq_zero hE hD (n + 1)).1 (by omega) n (by omega)) h2
    · exact b.symm

end

theorem isDivOf_unique_of_isUnif {k F : Type} [Field k] [Field F] [Algebra k F]
    (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {D D' : HDiv k F}
    (hD : IsDivOf k F f D) (hD' : IsDivOf k F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hunif V
  have e := (hD V t ht).symm.trans (hD' V t ht)
  have h0 := Voc_unif_ne_zero V ht
  have a := (zpow_le_zpow_iff_of_ne_zero_of_lt_one h0 ht.1 (a := D V) (b := D' V)).1 e.le
  have b := (zpow_le_zpow_iff_of_ne_zero_of_lt_one h0 ht.1 (a := D' V) (b := D V)).1 e.ge
  omega

end G
end PadicSections
