import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.ResidueField
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.CoverComparison
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem y0_of_pt (hX0 : X0) (hM0 : M0) (hL0 : L0) (hL2 : L2) (hW2 : W2) (hN1 : N1) (hP : DiscPointsClassMap) : Y0 :=
  y0_of_parts hX0 (residue_field_alg_closure_of hM0) (tilt_cover_comparison_of hM0 hL0 hL2 hW2 hN1) hP
end PadicSections.G.LocalCurveModels
