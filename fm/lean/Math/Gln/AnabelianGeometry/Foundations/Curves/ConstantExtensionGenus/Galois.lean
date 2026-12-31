import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Tower

noncomputable section

namespace PadicSections
namespace G

open B ConstantElementsSubfield ConstantsAlgebraicClosure

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem isSeparable_constantFieldCompositum : Algebra.IsSeparable K (ConstantFieldCompositum₃ ka K) := by
  show Algebra.IsSeparable K (IntermediateField.adjoin K (constSet ka (AlgebraicClosure K)))
  rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
  intro x hx
  have hi : IsIntegral ka x := int_of_mem_const hx
  have hs : IsSeparable ka x := PerfectField.separable_of_irreducible (minpoly.irreducible hi)
  exact hs.tower_top K

def ConstantMinpoly (x : AlgebraicClosure K) : Polynomial K :=
  (minpoly ka x).map (algebraMap ka K)

theorem constantFieldCompositum_eq_iSup_adjoin_rootSet : ConstantFieldCompositum₃ ka K = ⨆ x : constSet ka (AlgebraicClosure K),
    IntermediateField.adjoin K ((ConstantMinpoly ka K x).rootSet (AlgebraicClosure K)) := by
  apply le_antisymm
  · show IntermediateField.adjoin K (constSet ka (AlgebraicClosure K)) ≤ _
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have hi : IsIntegral ka x := int_of_mem_const hx
    refine le_iSup (fun x : constSet ka (AlgebraicClosure K) =>
      IntermediateField.adjoin K ((ConstantMinpoly ka K x).rootSet (AlgebraicClosure K))) ⟨x, hx⟩ ?_
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨?_, ?_⟩
    · exact (minpoly.monic hi).map (algebraMap ka K) |>.ne_zero
    · rw [ConstantMinpoly, Polynomial.aeval_map_algebraMap]
      exact minpoly.aeval ka x
  · refine iSup_le fun x => ?_
    rw [IntermediateField.adjoin_le_iff]
    intro r hr
    rw [Polynomial.mem_rootSet] at hr
    have hi : IsIntegral ka (x : AlgebraicClosure K) := int_of_mem_const x.2
    have hr2 : Polynomial.aeval r (minpoly ka (x : AlgebraicClosure K)) = 0 := by
      have := hr.2
      rwa [ConstantMinpoly, Polynomial.aeval_map_algebraMap] at this
    have hri : IsIntegral ka r := ⟨minpoly ka (x : AlgebraicClosure K), minpoly.monic hi, by
      rw [← Polynomial.aeval_def]; exact hr2⟩
    exact IntermediateField.subset_adjoin K _ (mem_const_of_int hri)

theorem normal_constantFieldCompositum : Normal K (ConstantFieldCompositum₃ ka K) := by
  rw [constantFieldCompositum_eq_iSup_adjoin_rootSet]
  haveI : ∀ x : constSet ka (AlgebraicClosure K), Normal K
      (IntermediateField.adjoin K ((ConstantMinpoly ka K x).rootSet (AlgebraicClosure K))) :=
    fun x => Normal.of_isSplittingField (hFEp := IntermediateField.adjoin_rootSet_isSplittingField
      (IsAlgClosed.splits _))
  infer_instance

theorem isGalois_constantFieldCompositum : IsGalois K (ConstantFieldCompositum₃ ka K) := by
  haveI := isSeparable_constantFieldCompositum ka K
  haveI := normal_constantFieldCompositum ka K
  exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

end

end G
end PadicSections

end
