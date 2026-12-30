import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.ValuationBasic

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace PlaceChartPoint

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem sqrt [IsAlgClosed K] (V : PadicSections.B.HPlace K F) {z : F} {c : K}
    (h : V.1.valuation (z ^ 2 - algebraMap K F c) < 1) :
    ∃ w : K, w ^ 2 = c ∧ V.1.valuation (z - algebraMap K F w) < 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) two_pos
  have hz : V.1.valuation z ≤ 1 := le_one_of_sq V (le_of_lt_sub V h)
  have h1 : V.1.valuation (z - algebraMap K F w) ≤ 1 :=
    (V.1.valuation.map_sub _ _).trans (max_le hz (cle V w))
  have e : z ^ 2 - algebraMap K F c = (z - algebraMap K F w) * (z + algebraMap K F w) := by
    rw [← hw, map_pow]; ring
  rcases lt_or_eq_of_le h1 with h1' | h1'
  · exact ⟨w, hw, h1'⟩
  · refine ⟨-w, by rw [neg_sq, hw], ?_⟩
    have : V.1.valuation (z + algebraMap K F w) < 1 := by
      rw [e, map_mul, h1', one_mul] at h; exact h
    simpa [map_neg, sub_neg_eq_add] using this

theorem split [IsAlgClosed K] (V : PadicSections.B.HPlace K F) {h : F} {p : K[X]} (hp : p ≠ 0)
    (hv : V.1.valuation (aeval h p) < 1) : ∃ c : K, V.1.valuation (h - algebraMap K F c) < 1 := by
  by_contra H
  push Not at H
  have hr := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have e : aeval h p = algebraMap K F p.leadingCoeff *
      (p.roots.map fun a => h - algebraMap K F a).prod := by
    conv_lhs => rw [← hr]
    simp [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def]
  have hl : V.1.valuation (algebraMap K F p.leadingCoeff) = 1 :=
    cval V _ (leadingCoeff_ne_zero.2 hp)
  have hprod : 1 ≤ V.1.valuation ((p.roots.map fun a => h - algebraMap K F a).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.one_le_prod_of_one_le ?_
    intro x hx
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
    exact H a
  rw [e, map_mul, hl, one_mul] at hv
  exact absurd (hprod.trans_lt hv) (lt_irrefl _)

end PlaceChartPoint
end K
end PadicSections

end
