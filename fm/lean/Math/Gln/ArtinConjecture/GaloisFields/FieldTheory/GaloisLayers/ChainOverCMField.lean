import Gln.ArtinConjecture.GaloisFields.FieldTheory.GaloisLayers.PrimeStepIndex
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.FieldConstruction
set_option autoImplicit false
open DworkFamily.St NumberField
noncomputable section
namespace ArtinGaloisProofs.layer

theorem numberField_of_fin {E : Fld} (h : FiniteDimensional ℚ E) : NumberField E := ⟨⟩

theorem totComplex {k E : Fld} [NumberField k] [IsCMField k] [NumberField E] (h : k ≤ E) :
    NumberField.IsTotallyComplex E := by
  letI := ArtinGalois.alg h
  exact NumberField.isTotallyComplex_of_algebra (F := k) E

theorem chain {k M : Fld} [NumberField k] [IsCMField k] [NumberField M] (hkM : k ≤ M) {F : Fld}
    (hc : Relation.ReflTransGen ArtinGalois.GaloisTowerLayers.IsPrimeDegreeGaloisStep ⊥ F) : ArtinGalois.TopFieldSteps.StepsTC M (M ⊔ F) := by
  induction hc with
  | refl => rw [sup_bot_eq]; exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨hle, hfin, hgal, hp⟩ := hbc
    have : NumberField c := numberField_of_fin hfin
    have : NumberField b := ArtinGaloisProofs.layerMult.numberField_of_le hle
    have : NumberField ↥(M ⊔ b) := numberField_of_fin inferInstance
    have e : M ⊔ c = (M ⊔ b) ⊔ c := by rw [sup_assoc, sup_eq_right.2 hle]
    refine ih.trans ?_
    rw [e]
    obtain ⟨hn, h1 | hpr⟩ := step_index hle (le_sup_right : b ≤ M ⊔ b) hgal hp
    · have h2 : (M ⊔ b) ⊔ c ≤ M ⊔ b := le_of_gal (Subgroup.relIndex_eq_one.1 h1)
      rw [le_antisymm h2 le_sup_left]
    · have : NumberField ↥((M ⊔ b) ⊔ c) := numberField_of_fin inferInstance
      exact Relation.ReflTransGen.single ⟨le_sup_left, inferInstance, inferInstance,
        totComplex (hkM.trans le_sup_left), ArtinGaloisProofs.layerMult.field_step le_sup_left hn hpr⟩

end ArtinGaloisProofs.layer
