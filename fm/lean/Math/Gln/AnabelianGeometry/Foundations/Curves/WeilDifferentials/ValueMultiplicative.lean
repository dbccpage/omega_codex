import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.RegularLocalPart

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots Polynomial

section
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem vl_eq_of_isFunField_of_valuation_lt_one (hF : B.IsFunField k L) (x : B.HPlace k L) (f : L) (a : k)
    (h : x.1.valuation (f - algebraMap k L a) < 1) : vl x f = a := by
  have hf : f ∈ x.1 := by
    have h1 : f - algebraMap k L a ∈ x.1 := (x.1.valuation_le_one_iff _).1 h.le
    simpa using x.1.add_mem _ _ h1 (x.2.1 a)
  have hb := valuation_sub_vl_lt_one hF x f hf
  by_contra hne
  have hv : x.1.valuation (algebraMap k L (a - vl x f)) < 1 := by
    have : algebraMap k L (a - vl x f) = (f - algebraMap k L (vl x f)) - (f - algebraMap k L a) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb h)
  rw [place_valuation_const_eq_one₉ x _ (sub_ne_zero.2 (Ne.symm hne))] at hv
  exact lt_irrefl _ hv

theorem vl_mul_of_isFunField (hF : B.IsFunField k L) (x : B.HPlace k L) (f g : L) (hf : f ∈ x.1) (hg : g ∈ x.1) :
    vl x (f * g) = vl x f * vl x g := by
  apply vl_eq_of_isFunField_of_valuation_lt_one hF
  have h1 := valuation_sub_vl_lt_one hF x f hf
  have h2 := valuation_sub_vl_lt_one hF x g hg
  have e : f * g - algebraMap k L (vl x f * vl x g) =
      f * (g - algebraMap k L (vl x g)) + algebraMap k L (vl x g) * (f - algebraMap k L (vl x f)) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((x.1.valuation_le_one_iff _).2 hf)) h2
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((x.1.valuation_le_one_iff _).2 (x.2.1 _))) h1

theorem vl_pow₂ (hF : B.IsFunField k L) (x : B.HPlace k L) (f : L) (hf : f ∈ x.1) (n : ℕ) :
    vl x (f ^ n) = vl x f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact vl_eq_of_isFunField_of_valuation_lt_one hF x 1 1 (by simp)
  | succ n ih => rw [pow_succ, vl_mul_of_isFunField hF x _ _ (x.1.pow_mem hf n) hf, ih, pow_succ]

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
