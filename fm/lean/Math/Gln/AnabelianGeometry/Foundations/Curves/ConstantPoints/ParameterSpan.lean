import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.FiniteReductions
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra k A] [Field F]
  [Algebra A F] [Algebra L F]

theorem exists_eq_unif_mul_of_valuation_lt_one₂ (V : HPlace k L) {t : L} (ht : IsUnif V t) {m : L}
    (hm : V.1.valuation m < 1) : ∃ w ∈ V.1, m = t * w := by
  have ht0 : t ≠ 0 := by
    intro h; apply Voc_unif_ne_zero V ht; rw [h, map_zero]
  refine ⟨m / t, ?_, by field_simp⟩
  rw [← V.1.valuation_le_one_iff, map_div₀]
  have hv0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  exact div_le_one_of_le₀ (ht.2 m hm) zero_le

theorem mem_of_isUnif_place (V : HPlace k L) {t : L} (ht : IsUnif V t) : t ∈ V.1 :=
  (V.1.valuation_le_one_iff t).1 ht.1.le

theorem unif_mul_mem_span_place (V : HPlace k L) {t : L} (ht : IsUnif V t) {d : F}
    (hd : d ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L))) :
    algebraMap L F t * d ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L)) := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨t * v, V.1.mul_mem _ _ (mem_of_isUnif_place V ht) hv, by rw [map_mul]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

end G
end PadicSections
