import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.CaseTwo
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Restriction

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cComapNeTop_holds : ComapPlaceNeTop := by
  intro K C _ _ _ _ w hw
  haveI : Algebra.IsAlgebraic K (HE.Cl C) := Algebra.IsAlgebraic.trans K C (HE.Cl C)
  exact PadicSections.H.LNormA_comap_ne_top (F' := K) (F := HE.Cl C) w hw

end FunctionFieldLFunctionRoots
end G
end PadicSections
