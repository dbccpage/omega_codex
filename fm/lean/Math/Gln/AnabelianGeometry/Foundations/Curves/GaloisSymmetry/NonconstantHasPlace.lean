import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open B

section
variable {k L : Type} [Field k] [Finite k] [Field L] [Algebra k L]

theorem algebraMap_const_mem_valuationSubring (v : ValuationSubring L) (c : k) : algebraMap k L c ∈ v := by
  haveI := Fintype.ofFinite k
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact v.zero_mem
  have h1 : (algebraMap k L c) ^ (Fintype.card k - 1) = 1 := by
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one]
  have hn : Fintype.card k - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := k); omega
  rw [← v.valuation_le_one_iff]
  by_contra h
  have h2 := one_lt_pow₀ (not_le.1 h) hn
  rw [← map_pow, h1, map_one] at h2
  exact lt_irrefl _ h2

theorem exists_valuation_eq_zpow₃ (hL : IsFunField k L) (v : ValuationSubring L) (hv : v ≠ ⊤) :
    ∃ t : L, v.valuation t < 1 ∧ v.valuation t ≠ 0 ∧
      ∀ c : L, c ≠ 0 → ∃ m : ℤ, v.valuation c = (v.valuation t) ^ m := by
  let P : HPlace k L := ⟨v, fun c => algebraMap_const_mem_valuationSubring v c, hv⟩
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hL P
  refine ⟨t, ht.1, PadicSections.B.Voc_unif_ne_zero P ht, ?_⟩
  have hin : ∀ c : L, c ∈ v → c ≠ 0 → ∃ m : ℤ, v.valuation c = (v.valuation t) ^ m := by
    intro c hc hc0
    obtain ⟨m, u, hu, hu', rfl⟩ := exists_unit_mul_unif_pow hL P ht c hc hc0
    refine ⟨m, ?_⟩
    have hu1 : v.valuation u = 1 := by
      have a1 := (v.valuation_le_one_iff u).2 hu
      have a2 := (v.valuation_le_one_iff u⁻¹).2 hu'
      rw [map_inv₀] at a2
      have hu0 : v.valuation u ≠ 0 := by
        intro h; rw [h, inv_zero] at a2
        have : u ≠ 0 := by
          intro hz; rw [hz, zero_mul] at hc0; exact hc0 rfl
        exact this ((map_eq_zero _).1 h)
      exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hu0)).1 a2)
    rw [map_mul, hu1, one_mul, map_pow, zpow_natCast]
  intro c hc0
  by_cases hc : c ∈ v
  · exact hin c hc hc0
  · have hci : c⁻¹ ∈ v := (v.mem_or_inv_mem c).resolve_left hc
    obtain ⟨m, hm⟩ := hin c⁻¹ hci (inv_ne_zero hc0)
    refine ⟨-m, ?_⟩
    rw [map_inv₀] at hm
    rw [zpow_neg, ← hm, inv_inv]

theorem exists_valuation_ne_one_of_notMem_range (hL : IsFunField k L) (x : L) (hx : x ∉ Set.range (algebraMap k L)) :
    ∃ v : ValuationSubring L, v ≠ ⊤ ∧ v.valuation x ≠ 1 := by
  have hxR : x ∉ (integralClosure k L).toSubring := by
    intro h
    exact hx (hL.2.2 x (IsIntegral.isAlgebraic h))
  obtain ⟨V, -, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  refine ⟨V, fun h => hV (h ▸ ValuationSubring.mem_top x), fun h1 => hV ?_⟩
  exact (V.valuation_le_one_iff x).1 h1.le

end

end Hzk
end G
end PadicSections
