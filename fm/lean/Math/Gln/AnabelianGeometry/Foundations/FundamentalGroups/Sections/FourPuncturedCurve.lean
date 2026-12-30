import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.ClosureEmbedding
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.CuspsOfLine

noncomputable section

namespace PadicSections
namespace G
namespace FourPointedCurve

open HR B

private theorem a4_norm {K : Type} [Field K] (la : HE.Cl K) (h0 : la ≠ 0) (h1 : la ≠ 1) :
    PtNorm (RationalSubfieldSection.a4 la) := by
  refine ⟨?_, fun i => ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [RationalSubfieldSection.a4, eq_comm]
  · fin_cases i <;> simp [RationalSubfieldSection.a4]

end FourPointedCurve

theorem fourPointedCurve_holds : RationalSubfieldSection.FourCuspGenusZeroCurve := by
  intro p ka K _ _ _ _ _ _ _ la h0 h1
  refine ⟨HR.lineCuspPlace (RationalSubfieldSection.a4 la), fun i => HR.overPt_lineCuspPlace _ i, ?_⟩
  exact HR.isHyperbolicCurveData_lineCuspPlace (by norm_num) _ (FourPointedCurve.a4_norm la h0 h1)

end G
end PadicSections
