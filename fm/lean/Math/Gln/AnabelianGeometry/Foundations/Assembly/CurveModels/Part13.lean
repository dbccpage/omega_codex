import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnTerms.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_N_of
    (hSd_Ax : PadicSections.G.SectionDatumSenTheory.AxLemma₄)
    (hL1 : PadicSections.G.LocalCurveModels.L1)
    (hN4 : PadicSections.G.LocalCurveModels.N4)
    (hU5u : PadicSections.G.LocalCurveModels.U5u) :
    PadicSections.G.LocalCurveModels.CorrespondenceStatementB ∧
    PadicSections.G.LocalCurveModels.O6f ∧
    PadicSections.G.LocalCurveModels.O6 ∧
    PadicSections.G.LocalCurveModels.U5 := by
  have hBS : PadicSections.G.LocalCurveModels.CorrespondenceStatementB := PadicSections.G.LocalCurveModels.correspondenceStatementB_holds
  have hO6f : PadicSections.G.LocalCurveModels.O6f := PadicSections.G.LocalCurveModels.substitution_on_terms
  have hO6 : PadicSections.G.LocalCurveModels.O6 := PadicSections.G.LocalCurveModels.disc_automorphisms_of_substitution_on_terms hL1 hSd_Ax hN4 hO6f
  have hU5 : PadicSections.G.LocalCurveModels.U5 := PadicSections.G.LocalCurveModels.U5_of_u hL1 hN4 hU5u
  exact ⟨hBS, hO6f, hO6, hU5⟩
end PadicSections.G.LocalCurveModels
