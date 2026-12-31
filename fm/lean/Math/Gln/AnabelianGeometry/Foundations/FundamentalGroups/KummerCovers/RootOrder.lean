import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.TotallyRamified
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

theorem eq_one_of_pow_eq_one_linearOrderedGroupWithZero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {n : ℕ}
    (hn : n ≠ 0) (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 hn).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 hn).ne'

theorem gLCovOrdY : KummerRootOrderEqCoeff := by
  intro k F F₁ _ _ _ _ _ _ _ _ hF hF₁ l hl hdim f y hf0 hy E hE hred V W hO t₁ ht₁
  obtain ⟨-, hu, hdv, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, -, hdv₁, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F₁ hF₁
  obtain ⟨t, ht⟩ := hu V
  have hfv := hE V t ht
  rcases hred V with h | h | h
  · rw [h] at hfv ⊢
    exact (kummer_totallyRamified_valuation_eq hdv hdv₁ hO hl hy hdim ht ht₁ (Or.inr rfl) hfv).2
  · rw [h, zpow_zero] at hfv ⊢
    have h1 := valuation_algebraMap_eq_one_of_liesOver hO hfv
    rw [← hy, map_pow] at h1
    exact eq_one_of_pow_eq_one_linearOrderedGroupWithZero hl.ne_zero h1
  · rw [h] at hfv ⊢
    exact (kummer_totallyRamified_valuation_eq hdv hdv₁ hO hl hy hdim ht ht₁ (Or.inl rfl) hfv).2

end G
end PadicSections
