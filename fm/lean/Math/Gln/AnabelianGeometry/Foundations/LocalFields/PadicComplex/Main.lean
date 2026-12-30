import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.RootsOfUnitySystem
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem G0_holds : G0 := by
  intro l _
  refine ⟨nonempty_Ep l, fun K f hK => exists_isometric_aut_extending K f hK, fun σ h =>
    ⟨G0_A_fixQ σ h, fun m n z hz hc => G0_A_chi σ m n z hz hc⟩,
    fun N => ⟨G0_B_fin l N, fun σ h => ⟨G0_B_ofFix N σ, isometry_fixes_of_norm_chi_sub_one_le N σ h⟩⟩,
    fun k => exists_stable_field_transversal k⟩

end PadicSections.G.SectionDatumSenTheory
