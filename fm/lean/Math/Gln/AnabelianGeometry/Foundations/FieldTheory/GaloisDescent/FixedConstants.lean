import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedDescent.FixedField

noncomputable section

namespace PadicSections
namespace G

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}
  {S : Finset (B.HPlace ka K)}

theorem mem_hcM_of_mem_Kk (c : AlgebraicClosure K) (hc : c ∈ ConstantFieldCompositum₃ ka K) :
    c ∈ hcM ka K l S := by
  have := IntermediateField.algebraMap_mem (hcProL ka K l S) (⟨c, hc⟩ : ConstantFieldCompositum₃ ka K)
  exact this

theorem aut_fixes_constantFieldCompositum (g : hcGal ka K l S) (hg : hcActsAs ka K l S g 0)
    (c : AlgebraicClosure K) (hc : c ∈ ConstantFieldCompositum₃ ka K) (hm : c ∈ hcM ka K l S) :
    ((g ⟨c, hm⟩ : hcM ka K l S) : AlgebraicClosure K) = c := by
  let F : IntermediateField K (AlgebraicClosure K) :=
    (IntermediateField.fixedField (Subgroup.closure {g})).map (hcM ka K l S).val
  have hF : ConstantFieldCompositum₃ ka K ≤ F := by
    refine IntermediateField.adjoin_le_iff.2 fun y hy => ?_
    have hyK : y ∈ ConstantFieldCompositum₃ ka K := IntermediateField.subset_adjoin _ _ hy
    have hym : y ∈ hcM ka K l S := mem_hcM_of_mem_Kk y hyK
    refine ⟨⟨y, hym⟩, ?_, rfl⟩
    change (⟨y, hym⟩ : hcM ka K l S) ∈ IntermediateField.fixedField (Subgroup.closure {g})
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem f hf =>
      rw [Set.mem_singleton_iff.1 hf]
      have := hg ⟨y, hym⟩ hy
      simpa using this
    | one => rfl
    | mul a b _ _ ha hb => rw [AlgEquiv.mul_apply, hb, ha]
    | inv a _ ha => nth_rw 1 [← ha]; rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
  obtain ⟨z, hz, hze⟩ := hF hc
  have e : (⟨c, hm⟩ : hcM ka K l S) = z := Subtype.ext hze.symm
  rw [e]
  change z ∈ IntermediateField.fixedField (Subgroup.closure {g}) at hz
  rw [IntermediateField.mem_fixedField_iff] at hz
  rw [hz g (Subgroup.subset_closure rfl)]
  exact hze

end

end G
end PadicSections

end
