import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Assembly
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Extension
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.PointEquivalence
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.Main
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Statements

namespace PadicSections
namespace G

open B

theorem GrdOne2R4HeartTwo_holds : FreeActionTwoFieldBound :=
  freeActionTwoFieldBound_of_extension_of_equivalence gaussRingAndPointExtension_holds pointClassEquivalenceOnPoints_holds

theorem GrdOne2R4Cnt_holds : UnramifiedKernelIndex := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfg S hC hG O hO hIn N hN gN hgN
  refine ⟨?_, (GrdOne2A0_holds hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn N hN gN hgN).2⟩
  apply Subgroup.topologicalClosure_minimal _ _ (IntermediateField.fixingSubgroup_isClosed N)
  rw [Subgroup.closure_le]
  rintro x ((⟨h, hh, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨hx, -⟩)
  · exact Subgroup.pow_mem _ hh _
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) (Subgroup.inv_mem _ ha))
      (Subgroup.inv_mem _ hb)
  · exact hx

end G
end PadicSections
