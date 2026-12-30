import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Tower
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G

variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

def ConstantInConstExt (c : closureConstantSubfield ka K) : ConstantFieldCompositum₃ ka K := ⟨c, glCst_le ka K c.2⟩

variable {ka K}

theorem isIntegral_closureConstantSubfield (c : closureConstantSubfield ka K) : IsIntegral ka (c : AlgebraicClosure K) := by
  have h : (c : AlgebraicClosure K) ∈ (closureConstantSubfield ka K : Set (AlgebraicClosure K)) := c.2
  rw [coe_closureConstantSubfield_eq_algebraicClosure] at h
  exact (mem_algebraicClosure_iff.1 h).isIntegral

theorem mem_closureConstantSubfield_of_isIntegral {x : AlgebraicClosure K} (hx : IsIntegral ka x) : x ∈ closureConstantSubfield ka K :=
  Subfield.subset_closure (ConstantsAlgebraicClosure.mem_const_of_int hx)

theorem constantInConstExt_mem_valuationSubring (W : ValuationSubring (ConstantFieldCompositum₃ ka K)) (c : closureConstantSubfield ka K) : ConstantInConstExt ka K c ∈ W := by
  obtain ⟨n, hn, hc⟩ := exists_constant_pow_card_pow_eq_self ka K c
  refine ConstantsAlgebraicClosure.mem_valSub W (N := Nat.card ka ^ n) ?_ ?_
  · have h1 := ConstantsAlgebraicClosure.one_lt_card (ka := ka)
    calc 2 ≤ Nat.card ka := h1
      _ ≤ Nat.card ka ^ n := Nat.le_self_pow (by omega) _
  · apply Subtype.ext
    simp only [ConstantInConstExt, IntermediateField.coe_pow]
    exact hc

theorem valuation_constantInConstExt (W : ValuationSubring (ConstantFieldCompositum₃ ka K)) (c : closureConstantSubfield ka K) (hc : c ≠ 0) :
    W.valuation (ConstantInConstExt ka K c) = 1 := by
  have h1 := constantInConstExt_mem_valuationSubring W c
  have h2 := constantInConstExt_mem_valuationSubring W c⁻¹
  have hm : ConstantInConstExt ka K c⁻¹ * ConstantInConstExt ka K c = 1 := by
    apply Subtype.ext
    simp only [ConstantInConstExt, IntermediateField.coe_mul, IntermediateField.coe_one]
    rw [← Subfield.coe_mul, inv_mul_cancel₀ hc, Subfield.coe_one]
  have hu : IsUnit (⟨_, h1⟩ : W) := IsUnit.of_mul_eq_one (⟨_, h2⟩ : W)
    (Subtype.ext (by show ConstantInConstExt ka K c * ConstantInConstExt ka K c⁻¹ = 1; rw [mul_comm]; exact hm))
  exact (ValuationSubring.valuation_eq_one_iff W _).1 hu

theorem constantInConstExt_add (c d : closureConstantSubfield ka K) : ConstantInConstExt ka K (c + d) = ConstantInConstExt ka K c + ConstantInConstExt ka K d :=
  Subtype.ext rfl

theorem constantInConstExt_mul (c d : closureConstantSubfield ka K) : ConstantInConstExt ka K (c * d) = ConstantInConstExt ka K c * ConstantInConstExt ka K d :=
  Subtype.ext rfl

theorem constantInConstExt_sub (c d : closureConstantSubfield ka K) : ConstantInConstExt ka K (c - d) = ConstantInConstExt ka K c - ConstantInConstExt ka K d :=
  Subtype.ext rfl

end G
end PadicSections

end
