import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.GaussCoefficients

noncomputable section

namespace PadicSections
namespace G
namespace MonicSmallRootsCoeff

open Polynomial

theorem coeff_lt_one_of_roots {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Wt : ValuationSubring Ω)
    (N : Polynomial Ω) (hN : N.Monic) (hr : ∀ y, N.eval y = 0 → Wt.valuation y < 1) :
    ∀ i < N.natDegree, Wt.valuation (N.coeff i) < 1 := by
  intro i hi
  have hs := IsAlgClosed.splits N
  have hcard : N.natDegree = Multiset.card N.roots := hs.natDegree_eq_card_roots
  have e := hs.eq_prod_roots_of_monic hN
  rw [show N.coeff i = ((N.roots.map fun t => X - C t).prod).coeff i from congrArg (·.coeff i) e,
    Multiset.prod_X_sub_C_coeff _ (by omega)]
  simp only [map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  unfold Multiset.esymm
  refine Multiset.sum_induction (fun x => Wt.valuation x < 1) _
    (fun a b ha hb => lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)) (by simp) ?_
  intro a ha
  obtain ⟨s', hs', rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨hle, hc⟩ := Multiset.mem_powersetCard.mp hs'
  have hne : s' ≠ ∅ := by
    intro h0
    have : Multiset.card s' = 0 := by rw [h0]; rfl
    omega
  refine Multiset.prod_induction_nonempty (fun x => Wt.valuation x < 1)
    (fun a b ha hb => by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ha.le) hb) hne ?_
  intro y hy
  have hy' := Multiset.mem_of_le hle hy
  rw [Polynomial.mem_roots hN.ne_zero] at hy'
  exact hr y hy'

end MonicSmallRootsCoeff
end G
end PadicSections
