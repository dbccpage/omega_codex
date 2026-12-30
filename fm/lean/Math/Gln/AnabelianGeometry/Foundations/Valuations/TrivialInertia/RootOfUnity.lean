import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.Defs

noncomputable section

namespace PadicSections
namespace G

theorem grdOneK1Root_holds : RootOfUnityResidueNeOne := by
  intro k₁ _ p hp hc O m ζ hζm hζ1 hpm
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := fun h => hpm (h ▸ dvd_zero p)
  have hζv : O.valuation ζ = 1 := by
    have h1 : O.valuation ζ ^ m = 1 := by rw [← map_pow, hζm, map_one]
    exact (pow_eq_one_iff.1 h1).resolve_right hm0
  have hζO : ζ ∈ O := (O.valuation_le_one_iff ζ).1 hζv.le
  have hle : O.valuation (ζ - 1) ≤ 1 := (O.valuation_le_one_iff _).2 (sub_mem hζO O.one_mem)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hsum : ∑ i ∈ Finset.range m, ζ ^ i = 0 := by
      rw [geom_sum_eq hζ1 m, hζm, sub_self, zero_div]
    have hterm : ∀ i ∈ Finset.range m, O.valuation (1 - ζ ^ i) < 1 := by
      intro i _
      have e : 1 - ζ ^ i = -((∑ j ∈ Finset.range i, ζ ^ j) * (ζ - 1)) := by
        rw [geom_sum_mul]; ring
      rw [e, Valuation.map_neg, map_mul]
      have hs : O.valuation (∑ j ∈ Finset.range i, ζ ^ j) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (sum_mem (fun j _ => pow_mem hζO j))
      calc O.valuation (∑ j ∈ Finset.range i, ζ ^ j) * O.valuation (ζ - 1)
          ≤ 1 * O.valuation (ζ - 1) := mul_le_mul' hs le_rfl
        _ = O.valuation (ζ - 1) := one_mul _
        _ < 1 := hlt
    have hm : (m : k₁) = ∑ i ∈ Finset.range m, (1 - ζ ^ i) := by
      rw [Finset.sum_sub_distrib, hsum, sub_zero]; simp
    have hmv : O.valuation (m : k₁) < 1 := by
      rw [hm]; exact Valuation.map_sum_lt _ one_ne_zero hterm
    have hmz : (m : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpm
    have hpow : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hmz
    have hpow' : (m : k₁) ^ (p - 1) = 1 := by
      have := congrArg (ZMod.castHom (dvd_refl p) k₁) hpow
      rwa [map_pow, map_natCast, map_one] at this
    have hv1 : O.valuation (m : k₁) = 1 := by
      have h1 : O.valuation (m : k₁) ^ (p - 1) = 1 := by rw [← map_pow, hpow', map_one]
      exact (pow_eq_one_iff.1 h1).resolve_right (by have := hp.two_le; omega)
    rw [hv1] at hmv
    exact lt_irrefl _ hmv
  · exact heq

end G
end PadicSections
