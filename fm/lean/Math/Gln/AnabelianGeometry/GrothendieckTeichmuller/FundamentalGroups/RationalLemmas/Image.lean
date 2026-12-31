import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem forget_inl_eq_of_same_base_path (e : El) {K K' : Type} [Finite K] [Finite K'] (x : X K) (x' : X K')
    (γ : unitInterval → ℍ) (q : G (MM K)) (q' : G (MM K')) (hq : e.IsModuliLoopAtRest γ x q) (hq' : e.IsModuliLoopAtRest γ x' q') :
    profinitePathMap (fg .inl) q = profinitePathMap (fg .inl) q' := by
  obtain ⟨y, p, hp, -, rfl⟩ := hq
  obtain ⟨y', p', hp', -, rfl⟩ := hq'
  rw [forget_valueMap_factor_upperHalfPlane, forget_valueMap_factor_upperHalfPlane, gmap_cls_eq_cls_map (UpperHalfPlaneProj K), gmap_cls_eq_cls_map (UpperHalfPlaneProj K')]
  exact congrArg _ (cls_congr _ _ fun s => (hp s).1.trans (hp' s).1.symm)

end PadicSections.GrothendieckTeichmullerTheory.R
