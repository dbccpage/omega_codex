import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part15
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem rk_of (L : BaseFacts) : ForgetTransportLiftCompatibility := fun e K _ x u =>
  ⟨fun y => mem_fibreImage_iff_pointPushing L e K x u y, monodromy_image_pointPushing L e K x u, fun K' _ j x' i h => monodromy_forget_subtuple e K x K' j x' i h,
    fun x' p hp y hy => monodromy_conj_path e K x x' u p hp y hy⟩

end PadicSections.GrothendieckTeichmullerTheory.R
