import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.DivisorLemmas
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.DegreeOfPoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsModPrime.PrincipalDivisors

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem exists_algebraMap_eq_of_isDivOf_zero (hL : Module.finrank k (LSp (0 : HDiv k E)) = 1) {w : E}
    (hw : IsDivOf k E w 0) : ∃ a : k, algebraMap k E a = w := by
  have h1 : (1 : E) ∈ LSp (0 : HDiv k E) :=
    Submodule.subset_span (fun V t _ => by simp)
  have hw' : w ∈ LSp (0 : HDiv k E) :=
    Submodule.subset_span (fun V t ht => by rw [hw V t ht]; simp)
  have hne : (⟨1, h1⟩ : LSp (0 : HDiv k E)) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hL ⟨w, hw'⟩
  refine ⟨a, ?_⟩
  have := congrArg Subtype.val ha
  simpa [Algebra.smul_def] using this

theorem adjoin_mobius_quotient_eq_adjoin (y : E) (hy : ∀ b : k, y ≠ algebraMap k E b) (c c' : k) (hcc : c ≠ c') :
    IntermediateField.adjoin k {(y - algebraMap k E c) / (y - algebraMap k E c')} =
      IntermediateField.adjoin k {y} := by
  have hyc : y - algebraMap k E c' ≠ 0 := sub_ne_zero.2 (hy c')
  set w := (y - algebraMap k E c) / (y - algebraMap k E c') with hwdef
  have hw1 : w - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero, hwdef, div_eq_one_iff_eq hyc] at h
    exact hcc ((algebraMap k E).injective (sub_right_injective h))
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hy' := IntermediateField.mem_adjoin_simple_self k y
    exact div_mem (sub_mem hy' (IntermediateField.algebraMap_mem _ c))
      (sub_mem hy' (IntermediateField.algebraMap_mem _ c'))
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hw := IntermediateField.mem_adjoin_simple_self k w
    have e : y = (w * algebraMap k E c' - algebraMap k E c) / (w - 1) := by
      rw [eq_div_iff hw1, hwdef]
      field_simp
      ring
    rw [e]
    exact div_mem (sub_mem (mul_mem hw (IntermediateField.algebraMap_mem _ c'))
      (IntermediateField.algebraMap_mem _ c)) (sub_mem hw (one_mem _))

end G
end PadicSections

end
