import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections
namespace G

open B

section FunFieldAutRigidity

variable {kk F : Type} [Field kk] [Field F] [Algebra kk F]

theorem valuation_le_iff_of_place_fixed (ρ : F ≃+* F) (V : HPlace kk F) (hρ : ∀ a, a ∈ V.1 ↔ ρ a ∈ V.1) (a b : F)
    (hb : b ≠ 0) :
    V.1.valuation a ≤ V.1.valuation b ↔ V.1.valuation (ρ a) ≤ V.1.valuation (ρ b) := by
  have hb' : ρ b ≠ 0 := (map_ne_zero ρ).2 hb
  have e1 : V.1.valuation a ≤ V.1.valuation b ↔ V.1.valuation (a / b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
  have e2 : V.1.valuation (ρ a) ≤ V.1.valuation (ρ b) ↔ V.1.valuation (ρ a / ρ b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb'))]
  rw [e1, e2, ← map_div₀ ρ, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff]
  exact hρ _

theorem isUnif_map_of_place_fixed (ρ : F ≃+* F) (V : HPlace kk F) (hρ : ∀ a, a ∈ V.1 ↔ ρ a ∈ V.1) {t : F}
    (ht : IsUnif V t) : IsUnif V (ρ t) := by
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  refine ⟨?_, fun a ha => ?_⟩
  · have h1 := valuation_le_iff_of_place_fixed ρ V hρ 1 t ht0
    simp only [map_one] at h1
    exact lt_of_not_ge fun h => (not_le.2 ht.1) (h1.2 h)
  · obtain ⟨a0, rfl⟩ := ρ.surjective a
    by_cases ha0 : a0 = 0
    · subst ha0; simp
    · have h1 := valuation_le_iff_of_place_fixed ρ V hρ 1 a0 ha0
      simp only [map_one] at h1
      have ha1 : V.1.valuation a0 < 1 := lt_of_not_ge fun h => (not_le.2 ha) (h1.1 h)
      exact (valuation_le_iff_of_place_fixed ρ V hρ a0 t ht0).1 (ht.2 a0 ha1)

theorem valuation_map_eq_of_place_fixed (ρ : F ≃+* F) (V : HPlace kk F) (hρ : ∀ a, a ∈ V.1 ↔ ρ a ∈ V.1) {t : F}
    (ht : IsUnif V t) (a : F) (ha : a ≠ 0) (n : ℤ) (hn : V.1.valuation a = V.1.valuation t ^ n) :
    V.1.valuation (ρ a) = V.1.valuation a := by
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  have hu := isUnif_map_of_place_fixed ρ V hρ ht
  have heq : V.1.valuation (ρ t) = V.1.valuation t :=
    le_antisymm (ht.2 _ hu.1) (hu.2 _ ht.1)
  have hn' : V.1.valuation a = V.1.valuation (t ^ n) := by rw [map_zpow₀]; exact hn
  have htn : t ^ n ≠ 0 := zpow_ne_zero _ ht0
  have e1 := (valuation_le_iff_of_place_fixed ρ V hρ a (t ^ n) htn).1 hn'.le
  have e2 := (valuation_le_iff_of_place_fixed ρ V hρ (t ^ n) a ha).1 hn'.ge
  rw [le_antisymm e1 e2, map_zpow₀, map_zpow₀, heq, hn]

theorem exists_map_eq_const_mul_of_places_fixed [IsAlgClosed kk] (hF : IsFunField kk F) (ρ : F ≃+* F)
    (hρ : ∀ (V : HPlace kk F) (a : F), a ∈ V.1 ↔ ρ a ∈ V.1) (a : F) (ha : a ≠ 0) :
    ∃ c : kk, ρ a = algebraMap kk F c * a := by
  obtain ⟨-, hU, hD, hL, -⟩ := PadicSections.V.CBaseT_base kk F hF
  obtain ⟨D, hDa⟩ := hD a ha
  have h0 : IsDivOf kk F (ρ a / a) 0 := by
    intro V t ht
    rw [map_div₀, valuation_map_eq_of_place_fixed ρ V (hρ V) ht a ha (D V) (hDa V t ht),
      div_self ((Valuation.ne_zero_iff _).2 ha)]
    simp
  obtain ⟨c, hc⟩ := PadicSections.V.exists_eq_const_of_isDivOf_zero hL h0
  refine ⟨c, ?_⟩
  rw [← hc]
  field_simp

theorem ringEquiv_apply_eq_self_of_places_fixed [IsAlgClosed kk] (hF : IsFunField kk F) (ρ : F ≃+* F)
    (hρ : ∀ (V : HPlace kk F) (a : F), a ∈ V.1 ↔ ρ a ∈ V.1) (a : F) : ρ a = a := by
  have hnc : ∀ b : F, b ∉ Set.range (algebraMap kk F) → ρ b = b := by
    intro b hb
    have hb0 : b ≠ 0 := fun h => hb ⟨0, by rw [h, map_zero]⟩
    have hb1 : b + 1 ≠ 0 := fun h => hb ⟨-1, by rw [map_neg, map_one]; linear_combination -h⟩
    obtain ⟨c, hc⟩ := exists_map_eq_const_mul_of_places_fixed hF ρ hρ b hb0
    obtain ⟨c', hc'⟩ := exists_map_eq_const_mul_of_places_fixed hF ρ hρ (b + 1) hb1
    have e : algebraMap kk F c' * (b + 1) = algebraMap kk F c * b + 1 := by
      rw [← hc', ← hc, map_add, map_one]
    by_cases hcc : c' = c
    · subst hcc
      have e1 : algebraMap kk F c' = 1 := by linear_combination e
      rw [hc, e1, one_mul]
    · exfalso
      apply hb
      have hne : algebraMap kk F c' - algebraMap kk F c ≠ 0 := by
        rw [← map_sub]; exact (map_ne_zero _).2 (sub_ne_zero.2 hcc)
      refine ⟨(1 - c') / (c' - c), ?_⟩
      rw [map_div₀, map_sub, map_sub, map_one, div_eq_iff hne]
      linear_combination -e
  by_cases ha : a ∈ Set.range (algebraMap kk F)
  · obtain ⟨x, hx, -⟩ := hF.2.1
    have hxn : x ∉ Set.range (algebraMap kk F) := by
      rintro ⟨c, rfl⟩; exact hx (isAlgebraic_algebraMap c)
    have hxa : x + a ∉ Set.range (algebraMap kk F) := by
      rintro ⟨c, hc⟩
      obtain ⟨d, rfl⟩ := ha
      exact hxn ⟨c - d, by rw [map_sub, hc]; ring⟩
    have h1 := hnc _ hxa
    rw [map_add, hnc x hxn] at h1
    exact add_left_cancel h1
  · exact hnc a ha

end FunFieldAutRigidity

end G
end PadicSections

end
