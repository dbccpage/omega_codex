import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Reduction
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.ReductionRange
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.ReductionKernel
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.Torsion

noncomputable section

namespace PadicSections
namespace G
namespace ReductionFromResidue

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel TruncatedWittResidueMap

theorem wittLiftReduction_of_teichmullerResidue (h1 : TeichmullerLiftProperties.WRes) : RdK := by
  intro p _ k K _ _ _ _ _ hK y Fs th Fb hM om ha q hq κ
  obtain ⟨π, hπ1, hπ2⟩ := h1 p k om ha q hq
  exact ⟨rd om q π κ y Fs th Fb hM.1 hπ1 hM.2.2.2.2.2.1,
    rd_yk_eq om q π κ y Fs th Fb hM.1 hπ1 hM.2.2.2.2.2.1,
    rd_thk_eq om q π κ y Fs th Fb hM.1 hπ1 hM.2.2.2.2.2.1,
    rd_algebraMap_tk_eq om q π κ y Fs th Fb hM.1 hπ1 hM.2.2.2.2.2.1,
    fun a => WittLiftReductionKernel.rd_eq_zero_iff_mem_span_prime om q π κ y Fs hM.1 hπ2 th Fb hπ1 hM.2.2.2.2.2.1 hM a,
    TruncatedWittReductionRange.range_rd_eq_adjoin om q π κ y Fs hM.1 hπ1 th Fb hM.2.2.2.2.2.1,
    fun i a h => TruncatedWittTorsion.f1 om q κ Fs Fb hM.2.2.2.1 i a h⟩

end ReductionFromResidue
end G
end PadicSections
