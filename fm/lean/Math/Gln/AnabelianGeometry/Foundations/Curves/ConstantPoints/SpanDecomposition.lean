import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.ParameterSpan

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra k A] [Field F]
  [Algebra A F] [Algebra L F]

theorem exists_eq_const_add_unif_mul
    (hkc : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (V : HPlace k L) (hV : V.deg = 1) {t : L} (ht : IsUnif V t) {d : F}
    (hd : d ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L))) :
    ∃ c : A, ∃ d' ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L)),
      d = algebraMap A F c + algebraMap L F t * d' := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨c, hc⟩ := TowResFinA_val1 V hV v hv
    obtain ⟨w, hw, hvw⟩ := exists_eq_unif_mul_of_valuation_lt_one₂ V ht hc
    refine ⟨algebraMap k A c, algebraMap L F w, Submodule.subset_span ⟨w, hw, rfl⟩, ?_⟩
    rw [hkc, ← map_mul, ← hvw, ← map_add, add_sub_cancel]
  | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, d1, hd1, e1⟩ := hx
    obtain ⟨c2, d2, hd2, e2⟩ := hy
    refine ⟨c1 + c2, d1 + d2, Submodule.add_mem _ hd1 hd2, ?_⟩
    rw [e1, e2, map_add]; ring
  | smul a x _ hx =>
    obtain ⟨c1, d1, hd1, e1⟩ := hx
    refine ⟨a * c1, a • d1, Submodule.smul_mem _ a hd1, ?_⟩
    rw [e1, Algebra.smul_def, Algebra.smul_def, map_mul]; ring

end G
end PadicSections
