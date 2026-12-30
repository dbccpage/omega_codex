import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.PullbackAction

namespace PadicSections
namespace G

theorem augmentationCuspViaIso_holds : AugmentationCuspViaIso := by
  intro hAx2 hAx3 l D hl hRes D' _ _ _ al A _ _ _ L hL Y iF0 iE0 iM0 pt C hint hpt hC hfix hN hk hst
  letI iA : DistribMulAction (DatumQuotientGroup D) A := DistribMulAction.compHom A al.toMulEquiv.toMonoidHom
  letI iF : ∀ a : (finiteModuleLimitComap al L).I, Fintype (Y a) := iF0
  letI iE : ∀ a : (finiteModuleLimitComap al L).I, DecidableEq (Y a) := iE0
  letI iY : ∀ a : (finiteModuleLimitComap al L).I, MulAction (DatumQuotientGroup D) (Y a) := fun a =>
    letI := iM0 a
    MulAction.compHom (Y a) al.toMulEquiv.toMonoidHom
  have key := augmentationCusp_graded hAx2 hAx3 D hl hRes A (finiteModuleLimitComap al L) hL Y pt C hint hpt
    (fun a g y m hm => hC a (al g) y m hm) (fun a g => hfix a (al g))
    (fun a => by
      obtain ⟨N, hN1, hN2, hN3⟩ := hN a
      exact ⟨N.comap al.toMulEquiv.toMonoidHom, hN1.comap _, hN2.preimage al.continuous,
        fun g hg x => hN3 _ hg x⟩)
    hk
    (fun a N'' hn ho => by
      have hmo : IsOpen ((N''.map al.toMulEquiv.toMonoidHom : Subgroup D') : Set D') := by
        rw [Subgroup.coe_map]
        exact al.toHomeomorph.isOpenMap _ ho
      obtain ⟨b, hab, hb⟩ := hst a (N''.map al.toMulEquiv.toMonoidHom)
        (hn.map _ al.surjective) hmo
      refine ⟨b, hab, fun y hy g hg => ?_⟩
      have hg' : al g ∈ MulAction.stabilizer D' y :=
        MulAction.mem_stabilizer_iff.mpr
          (show al g • y = y from MulAction.mem_stabilizer_iff.mp hg)
      obtain ⟨g', hg'', he⟩ := Subgroup.mem_map.mp (hb y hy hg')
      have : g' = g := al.injective he
      exact this ▸ hg'')
  refine ⟨fun n => (key.1 n).trans ?_, key.2⟩
  rw [augmentation_compHom_eq al]

end G
end PadicSections
