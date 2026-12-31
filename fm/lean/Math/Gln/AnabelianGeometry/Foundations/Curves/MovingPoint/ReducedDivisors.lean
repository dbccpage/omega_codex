import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_uniformizer_zpow_le_zpow (V : HPlace k F) (t : F) (ht : IsUnif V t) (a b : ℤ) (h : a ≤ b) :
    V.1.valuation t ^ b ≤ V.1.valuation t ^ a := by
  have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  have hb : b = a + c := by omega
  rw [hb, zpow_add₀ h0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' ht.1.le c)

theorem mem_riemannRochSpace_of_div_add_nonneg (f : F) (E D : HDiv k F) (hE : IsDivOf k F f E) (hpos : ∀ V, 0 ≤ E V + D V) :
    f ∈ LSp D := by
  apply Submodule.subset_span
  intro V t ht
  rw [hE V t ht]
  exact valuation_uniformizer_zpow_le_zpow V t ht _ _ (by have := hpos V; omega)

open Classical in
theorem exists_enumeration_of_reduced_divisor (D : HDiv k F) (hdeg : ∀ V : HPlace k F, V.deg = 1)
    (h01 : ∀ V, D V = 0 ∨ D V = 1) (N : ℕ) (hN : D.deg = N) :
    ∃ Z : Fin N → HPlace k F, Function.Injective Z ∧ (∀ j, D (Z j) = 1) ∧
      ∑ j, Finsupp.single (Z j) (1 : ℤ) = D := by
  have hsum : D.deg = (D.support.card : ℤ) := by
    unfold HDiv.deg Finsupp.sum
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    show D V * (V.deg : ℤ) = _
    rw [hdeg V]
    rcases h01 V with h | h
    · exact absurd h (Finsupp.mem_support_iff.1 hV)
    · simp [h]
  have hc : D.support.card = N := by omega
  let e := D.support.equivFin.trans (finCongr hc)
  refine ⟨fun j => (e.symm j).1, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro j
    have hm := (e.symm j).2
    rcases h01 (e.symm j).1 with h | h
    · exact absurd h (Finsupp.mem_support_iff.1 hm)
    · exact h
  · have : ∑ j, Finsupp.single ((e.symm j).1) (1 : ℤ) =
        ∑ V ∈ D.support, Finsupp.single V (1 : ℤ) := by
      rw [← Finset.sum_coe_sort D.support]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [this]
    ext V
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hV : V ∈ D.support
    · rw [if_pos hV]
      rcases h01 V with h | h
      · exact absurd h (Finsupp.mem_support_iff.1 hV)
      · exact h.symm
    · rw [if_neg hV]; exact (Finsupp.notMem_support_iff.1 hV).symm

end G
end PadicSections

end
