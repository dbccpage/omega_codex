import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Assembly
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Image
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Basic
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem aux_statement_of_prior_facts (L : BaseFacts) : SectionsOverOpenSubgroups := fun e κ _ K _ x hx =>
  haveI : Nonempty (unitInterval → ℍ) := ⟨fun _ => I⟩
  closure_joint_param_fibre_product (fun k γ q => e.IsModuliLoopAtRest γ (x k) q) (fun _ => profinitePathMap (fg .inl)) (fun _ => (profinitePathMap _).continuous)
    (fun k l γ q q' h h' => forget_inl_eq_of_same_base_path e (x k) (x l) γ q q' h h')
    (fun k => injOn_forget_of_base_I L e (K k) (x k) (hx k).1 (hx k).2) (iInter_closure_discreteImages_subset L e κ K x hx)

end PadicSections.GrothendieckTeichmullerTheory.R
