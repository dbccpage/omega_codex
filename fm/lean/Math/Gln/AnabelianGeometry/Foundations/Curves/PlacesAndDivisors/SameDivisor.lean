import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials

noncomputable section

namespace PadicSections
namespace G
namespace FunctionsWithSameDivisor

open PadicSections.B PadicSections.G.PrincipalDivisorValuation

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem mem_riemannRochSpace_iff₃ {D : HDiv ka K} {f : K} : f ∈ LSp D ↔ InL D f := by
  constructor
  · intro hf
    refine Submodule.span_induction (p := fun x _ => InL D x) (fun x hx => hx) ?_ ?_ ?_ hf
    · intro V t _; simp
    · intro x y _ _ hx hy V t ht
      exact (V.1.valuation.map_add _ _).trans (max_le (hx V t ht) (hy V t ht))
    · intro c x _ hx V t ht
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hx V t ht)
  · intro h; exact Submodule.subset_span h

theorem const_of_div_zero (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {a : K} (ha : IsDivOf ka K a 0) :
    ∃ c : ka, a = algebraMap ka K c := by
  have hx : a ∈ LSp (0 : HDiv ka K) :=
    mem_riemannRochSpace_iff₃.2 ((mem_riemannRoch_iff_of_isDivOf hb.1 ha 0).2 fun V => by simp)
  have h1 : (⟨1, Submodule.subset_span (fun V t _ => by simp)⟩ : LSp (0 : HDiv ka K)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hb.2.2.2.1 ⟨a, hx⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

theorem same_div (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {a b : K} (hb0 : b ≠ 0) {P : HDiv ka K}
    (ha : IsDivOf ka K a P) (hbP : IsDivOf ka K b P) : ∃ c : ka, a = algebraMap ka K c * b := by
  have h := div_mul ha (div_inv hbP)
  rw [add_neg_cancel] at h
  obtain ⟨c, hc⟩ := const_of_div_zero hb h
  refine ⟨c, ?_⟩
  rw [← hc, mul_assoc, inv_mul_cancel₀ hb0, mul_one]

end FunctionsWithSameDivisor
end G
end PadicSections
