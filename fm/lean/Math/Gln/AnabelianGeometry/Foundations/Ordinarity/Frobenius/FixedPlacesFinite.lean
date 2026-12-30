import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V Polynomial

theorem exists_frobenius_fixed_not_mem_range {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (m : FrobeniusModel q k F) :
    ∃ x : F, m.pi.σ x = x ∧ x ∉ Set.range (algebraMap k F) := by
  by_contra h
  push Not at h
  have h1 : IntermediateField.adjoin k {x : F | m.pi.σ x = x} = ⊥ := by
    rw [IntermediateField.adjoin_eq_bot_iff]
    intro x hx
    exact IntermediateField.mem_bot.2 (h x hx)
  obtain ⟨-, ⟨t, ht, -⟩, -⟩ := hF
  have h2 : t ∈ (⊥ : IntermediateField k F) := by
    rw [← h1, m.gen]; exact IntermediateField.mem_top
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 h2
  exact ht (isAlgebraic_algebraMap c)

theorem pow_sub_self_ne_zero_of_not_const {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hF : IsFunField k F) {Q : ℕ} (hQ : 1 < Q) {x : F}
    (hx : x ∉ Set.range (algebraMap k F)) : x ^ Q - x ≠ 0 := by
  intro h
  apply hx
  apply hF.2.2
  refine ⟨X ^ Q - X, FiniteField.X_pow_card_sub_X_ne_zero k hQ, ?_⟩
  rw [map_sub, map_pow, aeval_X, h]

theorem valuation_pow_sub_self_ne_one_of_fixed {q : ℕ} {k F : Type u} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (m : FrobeniusModel q k F) {x : F} (hx : m.pi.σ x = x)
    (V : HPlace k F) (hV : HPlace.push m.pi V = V) (hQ : 1 < q ^ m.s) :
    V.1.valuation (x ^ (q ^ m.s) - x) ≠ 1 := by
  by_cases hxV : x ∈ V.1
  · obtain ⟨c, hc⟩ := CPDeg1_value hF V hxV
    have hs : m.pi.σ (x - algebraMap k F c) = x - algebraMap k F (c ^ (q ^ m.s)) := by
      rw [map_sub, hx, m.const]
    have h1 := HPlace.push_lt_iff m.pi V (x - algebraMap k F (c ^ (q ^ m.s))) 1
    have e0 : m.pi.σ.symm (x - algebraMap k F (c ^ (q ^ m.s))) = x - algebraMap k F c := by
      rw [← hs, RingEquiv.symm_apply_apply]
    rw [hV, e0] at h1
    simp only [map_one] at h1
    have h2 : V.1.valuation (x - algebraMap k F (c ^ (q ^ m.s))) < 1 := h1.2 hc
    have h3 : V.1.valuation (algebraMap k F (c ^ (q ^ m.s) - c)) < 1 := by
      have e : algebraMap k F (c ^ (q ^ m.s) - c) =
          (x - algebraMap k F c) - (x - algebraMap k F (c ^ (q ^ m.s))) := by
        rw [map_sub]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc h2)
    have h4 : c ^ (q ^ m.s) = c := by
      by_contra hne
      have e := CPDeg1_vconst V (sub_ne_zero.2 hne)
      rw [e] at h3; exact lt_irrefl _ h3
    have h5 : x ^ (q ^ m.s) - x =
        (x ^ (q ^ m.s) - algebraMap k F c ^ (q ^ m.s)) - (x - algebraMap k F c) := by
      rw [← map_pow, h4]; ring
    have h6 : V.1.valuation (x ^ (q ^ m.s) - algebraMap k F c ^ (q ^ m.s)) < 1 := by
      rw [← geom_sum₂_mul, map_mul]
      have hz : (∑ i ∈ Finset.range (q ^ m.s),
          x ^ i * algebraMap k F c ^ (q ^ m.s - 1 - i)) ∈ V.1 :=
        sum_mem fun i _ => mul_mem (pow_mem hxV _) (pow_mem (V.2.1 c) _)
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hz)) hc
    rw [h5]
    exact ne_of_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h6 hc))
  · have h1 : 1 < V.1.valuation x := by
      rw [← not_le, V.1.valuation_le_one_iff]; exact hxV
    have h2 : V.1.valuation x < V.1.valuation (x ^ (q ^ m.s)) := by
      rw [map_pow]; exact lt_self_pow₀ h1 hQ
    rw [Valuation.map_sub_eq_of_lt_left _ h2, map_pow]
    exact ne_of_gt (one_lt_pow₀ h1 (by omega))

theorem finite_places_fixed_by_frobenius {q : ℕ} {k F : Type u} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hB : CurveBasicProperties.{u}) (hq : q.Prime) (hF : IsFunField k F) (m : FrobeniusModel q k F) :
    {V : HPlace k F | HPlace.push m.pi V = V}.Finite := by
  obtain ⟨x, hx, hxk⟩ := exists_frobenius_fixed_not_mem_range hF m
  have hQ : 1 < q ^ m.s := Nat.one_lt_pow m.s_pos.ne' hq.one_lt
  have hy := pow_sub_self_ne_zero_of_not_const hF hQ hxk
  obtain ⟨-, hU, hD, -⟩ := hB k F hF
  obtain ⟨D, hDy⟩ := hD _ hy
  refine D.support.finite_toSet.subset fun V hV => ?_
  obtain ⟨t, ht⟩ := hU V
  have h1 := hDy V t ht
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  rw [h0, zpow_zero] at h1
  exact valuation_pow_sub_self_ne_one_of_fixed hF m hx V hV hQ h1

theorem frobeniusFixedPlacesFinite_of_curveFacts (q : ℕ) (hB : CurveBasicProperties.{u}) : FrobeniusFixedPlacesFinite₃.{u} q := by
  intro k F _ _ _ _ _ hq _ hF m n hn
  exact finite_places_fixed_by_frobenius hB hq hF (m.pow n hn)

end O
end PadicSections
