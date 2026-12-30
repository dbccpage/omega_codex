import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.KummerReduction

namespace PadicSections
namespace G

section
variable {D D' A : Type} [Group D] [TopologicalSpace D] [Group D'] [TopologicalSpace D']
  [AddCommGroup A] [DistribMulAction D' A] [TopologicalSpace A]

def finiteModuleLimitComap (al : D ≃ₜ* D') (L : FiniteModuleLimit D' A) :
    @FiniteModuleLimit D _ _ A _ (DistribMulAction.compHom A al.toMulEquiv.toMonoidHom) _ :=
  letI : DistribMulAction D A := DistribMulAction.compHom A al.toMulEquiv.toMonoidHom
  { I := L.I
    pre := L.pre
    dir := L.dir
    ne := L.ne
    X := L.X
    grp := L.grp
    fin := L.fin
    act := fun a => DistribMulAction.compHom (L.X a) al.toMulEquiv.toMonoidHom
    stab_open := fun a x => (L.stab_open a x).preimage al.continuous
    p := L.p
    p_smul := fun a g m => L.p_smul a (al g) m
    t := L.t
    t_smul := fun a b h g x => L.t_smul a b h (al g) x
    t_surj := L.t_surj
    t_p := L.t_p
    sep := L.sep
    lim := L.lim
    top := L.top
    nhds0 := L.nhds0 }

theorem augmentation_compHom_eq (al : D ≃ₜ* D') :
    @AugmentationSubgroupClosure D A _ _ (DistribMulAction.compHom A al.toMulEquiv.toMonoidHom) _ = AugmentationSubgroupClosure D' A := by
  letI : DistribMulAction D A := DistribMulAction.compHom A al.toMulEquiv.toMonoidHom
  unfold AugmentationSubgroupClosure
  congr 3
  ext x
  constructor
  · rintro ⟨g, m, h⟩
    exact ⟨al g, m, h⟩
  · rintro ⟨g, m, h⟩
    refine ⟨al.symm g, m, ?_⟩
    show x = al (al.symm g) • m - m
    rw [al.apply_symm_apply]
    exact h

end

end G
end PadicSections
