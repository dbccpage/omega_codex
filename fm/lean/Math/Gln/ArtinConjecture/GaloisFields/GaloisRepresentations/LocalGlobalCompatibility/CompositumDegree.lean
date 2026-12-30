import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.HeckeStatement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.RelativeDegree

set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeWeakInduction
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam

theorem relIndex_cos {N : ℕ} {k L : Fld} {t : Fin N → AbsGaloisRat} (hc : ArtinGalois.Data.Cosets k L t) :
    (Gal L).relIndex (Gal k) = N := by
  unfold Subgroup.relIndex Subgroup.index
  let f : Fin N → (Gal k ⧸ (Gal L).subgroupOf (Gal k)) := fun a => QuotientGroup.mk ⟨t a, hc.1 a⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have := QuotientGroup.eq.1 hab
      exact hc.2.1 a b this
    · intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨a, ha⟩ := hc.2.2 g.1 g.2
        refine ⟨a, QuotientGroup.eq.2 ?_⟩
        exact ha
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem compositum_degree_eq_p : ArtinGalois.Fam.HeckeWeakInduction.CompositumDegreeEqP := by
  unfold ArtinGalois.Fam.HeckeWeakInduction.CompositumDegreeEqP
  intro B D A _
  letI := (IntermediateField.inclusion (le_sup_left : D.K ≤ D.K ⊔ A.M)).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ D.K ↥(D.K ⊔ A.M) := IsScalarTower.of_algebraMap_eq (fun x => by
    apply Subtype.ext
    simp [RingHom.algebraMap_toAlgebra])
  refine ⟨Module.Finite.of_restrictScalars_finite ℚ _ _, ?_⟩
  rw [ArtinGaloisProofs.LocalInductionOfCharacter.finrank_rel (le_sup_left : D.K ≤ D.K ⊔ A.M)]
  exact relIndex_cos A.cos

end ArtinGaloisProofs.HeckeWeakInduction
