import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.PointIsolation

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem vl_algebraMap (hF : B.IsFunField k L) (x : B.HPlace k L) (a : k) : vl x (algebraMap k L a) = a :=
  vl_eq_of_isFunField_of_valuation_lt_one hF x _ a (by simp)

theorem vl_add₂ (hF : B.IsFunField k L) (x : B.HPlace k L) (f g : L) (hf : f ∈ x.1) (hg : g ∈ x.1) :
    vl x (f + g) = vl x f + vl x g := by
  apply vl_eq_of_isFunField_of_valuation_lt_one hF
  have e : f + g - algebraMap k L (vl x f + vl x g) =
      (f - algebraMap k L (vl x f)) + (g - algebraMap k L (vl x g)) := by rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (valuation_sub_vl_lt_one hF x f hf) (valuation_sub_vl_lt_one hF x g hg))

theorem vl_neg₂ (hF : B.IsFunField k L) (x : B.HPlace k L) (f : L) (hf : f ∈ x.1) :
    vl x (-f) = -vl x f := by
  apply vl_eq_of_isFunField_of_valuation_lt_one hF
  have e : -f - algebraMap k L (-vl x f) = -(f - algebraMap k L (vl x f)) := by rw [map_neg]; ring
  rw [e, Valuation.map_neg]; exact valuation_sub_vl_lt_one hF x f hf

theorem sum_mem_and_vl_sum (hF : B.IsFunField k L) (x : B.HPlace k L) {ι : Type} (s : Finset ι) (F : ι → L)
    (hF' : ∀ i ∈ s, F i ∈ x.1) : (∑ i ∈ s, F i) ∈ x.1 ∧ vl x (∑ i ∈ s, F i) = ∑ i ∈ s, vl x (F i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simpa using vl_algebraMap hF x 0⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hF' i (Finset.mem_insert_of_mem hi)
    have h3 := hF' a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨x.1.add_mem _ _ h3 h1, by rw [vl_add₂ hF x _ _ h3 h1, h2]⟩

theorem inv_mem_and_vl_inv (hF : B.IsFunField k L) (x : B.HPlace k L) (f : L) (hf : f ∈ x.1) (h0 : vl x f ≠ 0) :
    f⁻¹ ∈ x.1 ∧ vl x f⁻¹ = (vl x f)⁻¹ := by
  have hv : x.1.valuation f = 1 := by
    have h1 := valuation_sub_vl_lt_one hF x f hf
    have e : f = algebraMap k L (vl x f) + (f - algebraMap k L (vl x f)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [place_valuation_const_eq_one₉ x _ h0]; exact h1), place_valuation_const_eq_one₉ x _ h0]
  have hf0 : f ≠ 0 := by intro h; rw [h, map_zero] at hv; exact zero_ne_one hv
  have hi : f⁻¹ ∈ x.1 := (x.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hv, inv_one])
  refine ⟨hi, ?_⟩
  have := vl_mul_of_isFunField hF x f f⁻¹ hf hi
  rw [mul_inv_cancel₀ hf0, vl_eq_of_isFunField_of_valuation_lt_one hF x 1 1 (by simp)] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
