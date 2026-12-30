import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.SimplePoles

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_eq_sum_support_of_deg_one (h1 : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F) :
    E.deg = ∑ V ∈ E.support, E V := by
  unfold HDiv.deg Finsupp.sum
  simp [h1]

theorem card_support_le_deg_of_nonneg (h1 : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F) (hE : ∀ P, 0 ≤ E P) :
    (E.support.card : ℤ) ≤ E.deg := by
  rw [deg_eq_sum_support_of_deg_one h1, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun V hV => ?_
  have := Finsupp.mem_support_iff.1 hV
  have := hE V
  simp only [Nat.cast_one]
  omega

theorem divisor_eq_zero_of_nonneg_of_deg_zero (h1 : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F) (hE : ∀ P, 0 ≤ E P)
    (h0 : E.deg = 0) : E = 0 := by
  have := card_support_le_deg_of_nonneg h1 E hE
  rw [h0] at this
  have hc : E.support.card = 0 := by omega
  rw [Finset.card_eq_zero, Finsupp.support_eq_empty] at hc
  exact hc

theorem invariantDivisor_apply_push_iterate (s : ConstantPreservingAut₃ k F) (E : HDiv k F) (hs : ∀ P, E (HPlace.push s P) = E P)
    (P : HPlace k F) (j : ℕ) : E ((HPlace.push s)^[j] P) = E P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', hs, ih]

theorem push_iterate_sub_eq_self (s : ConstantPreservingAut₃ k F) (P : HPlace k F) {i j : ℕ} (hij : i < j)
    (h : (HPlace.push s)^[i] P = (HPlace.push s)^[j] P) : (HPlace.push s)^[j - i] P = P := by
  have e : (HPlace.push s)^[j] P = (HPlace.push s)^[i] ((HPlace.push s)^[j - i] P) := by
    rw [← Function.iterate_add_apply]; congr 1; omega
  rw [e] at h
  exact ((HPlace.push_injective s).iterate i h).symm

theorem exists_push_iterate_eq_self_of_ne_zero (h1 : ∀ V : HPlace k F, V.deg = 1) (s : ConstantPreservingAut₃ k F) (S : HDiv k F) (N : ℕ)
    (E : HDiv k F) (hE : E ∈ grdEff s S N) (P : HPlace k F) (hP : E P ≠ 0) :
    ∃ r, 1 ≤ r ∧ r ≤ N ∧ (HPlace.push s)^[r] P = P := by
  classical
  obtain ⟨hnn, hs, _, hdeg⟩ := hE
  have hc := card_support_le_deg_of_nonneg h1 E hnn
  rw [hdeg] at hc
  have hmaps : ∀ j ∈ Finset.range (N + 1), (HPlace.push s)^[j] P ∈ E.support := fun j _ => by
    rw [Finsupp.mem_support_iff, invariantDivisor_apply_push_iterate s E hs]; exact hP
  have hlt : E.support.card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]; omega
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨j - i, by omega, by omega, push_iterate_sub_eq_self s P h heq⟩
  · exact ⟨i - j, by omega, by omega, push_iterate_sub_eq_self s P h heq.symm⟩

end G
end PadicSections
