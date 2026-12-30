import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.Reduction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter
import Gln.AnabelianGeometry.Foundations.LFunctions.PoleChebotarev.ContinuityConstants

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cFGEt0L_holds : ConstExtUnramifiedCharacter := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK f K1 hCE _ _
  obtain ⟨u, hu⟩ := exists_unit_orderOf_eq l f hCE.1
  obtain ⟨et0, hiff, hopen, hin, -⟩ := existsDegreeCharacter_holds l p hp ka K hK f hCE.1 u hu
  have hker : et0.ker = K1.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, hiff, hCE.2 g]
  refine ⟨et0, hker, ?_, hin⟩
  rw [← hker]
  exact hopen

end FunctionFieldLFunctionRoots
end G
end PadicSections
