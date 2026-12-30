import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.DivisibleTorsionGroups.TorsionEmbedding
import Gln.AnabelianGeometry.Foundations.GroupTheory.DivisibleTorsionGroups.ElementaryTorsion
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Statement

noncomputable section

namespace PadicSections
namespace G

theorem divisible_primary_structure_card : DivisiblePrimaryStructureCard := by
  intro l _ J _ hprim hdiv hfin
  obtain ⟨r, hcard, ⟨e⟩⟩ := torsion_card_eq_pow_and_equiv_zmod_pi l J hfin
  refine ⟨r, hcard, ?_⟩
  let g : NsmulTorsion J l →+ (Fin r → PadicQuotientInt l) := (zmodToPruferPi l r).comp e.toAddMonoidHom
  have hg : Function.Injective g := (zmodToPruferPi_inj l r).comp e.injective
  obtain ⟨ψ, hψ⟩ := exists_extension_pi_padicQuotientInt l r (NsmulTorsion J l).subtype Subtype.val_injective g
  have hψx : ∀ x : NsmulTorsion J l, ψ (x : J) = g x := fun x => DFunLike.congr_fun hψ x
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, hc⟩ := hprim x
    induction c generalizing x with
    | zero => rw [pow_zero, one_smul] at hc; exact hc
    | succ c ih =>
      have h1 : l • x = 0 := ih (l • x) (by rw [map_nsmul, hx, smul_zero])
        (by rw [smul_smul, ← pow_succ]; exact hc)
      have h2 : g ⟨x, h1⟩ = g 0 := by rw [← hψx, map_zero]; exact hx
      exact congrArg Subtype.val (hg h2)
  have hsurj : Function.Surjective ψ := by
    intro d
    obtain ⟨c, hc⟩ := zmodToPruferPi_prim l r d
    induction c generalizing d with
    | zero => rw [pow_zero, one_smul] at hc; exact ⟨0, by rw [map_zero, hc]⟩
    | succ c ih =>
      obtain ⟨j, hj⟩ := ih (l • d) (by rw [smul_smul, ← pow_succ]; exact hc)
      obtain ⟨j', rfl⟩ := hdiv j
      have hd : l • (d - ψ j') = 0 := by rw [smul_sub, ← map_nsmul, hj, sub_self]
      obtain ⟨a, ha⟩ := zmodToPruferPi_tors l r _ hd
      refine ⟨j' + ((e.symm a : NsmulTorsion J l) : J), ?_⟩
      rw [map_add, hψx]
      show ψ j' + zmodToPruferPi l r (e (e.symm a)) = d
      rw [AddEquiv.apply_symm_apply, ha, add_sub_cancel]
  exact ⟨AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩⟩

end G
end PadicSections
