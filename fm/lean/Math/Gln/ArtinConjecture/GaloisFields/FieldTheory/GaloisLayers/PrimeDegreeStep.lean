import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
set_option autoImplicit false
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.layerMult

theorem gal_eq (A : Fld) : DworkFamily.St.Gal A = CharactersWithLocalConditions.Gal A := rfl

theorem normal_of_normal {A B : Fld} (hAB : A ≤ B)
    (hn : ((DworkFamily.St.Gal B).subgroupOf (DworkFamily.St.Gal A)).Normal) :
    Normal A (IntermediateField.extendScalars hAB) := by
  rw [IntermediateField.normal_iff_forall_map_le']
  intro σ x hx
  obtain ⟨b, hb, rfl⟩ := hx
  have hbB : b ∈ B := hb
  set s : AbsGaloisRat := σ.restrictScalars ℚ with hs
  have hsA : s ∈ DworkFamily.St.Gal A := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha =>
    σ.commutes ⟨a, ha⟩
  have hBA : DworkFamily.St.Gal B ≤ DworkFamily.St.Gal A := IntermediateField.fixingSubgroup_antitone hAB
  show σ b ∈ B
  rw [← InfiniteGalois.fixedField_fixingSubgroup B]
  intro τ
  have hτ : ((⟨(τ : AbsGaloisRat), hBA τ.2⟩ : DworkFamily.St.Gal A)) ∈ (DworkFamily.St.Gal B).subgroupOf (DworkFamily.St.Gal A) :=
    Subgroup.mem_subgroupOf.2 τ.2
  have hc := hn.conj_mem _ hτ (⟨s, hsA⟩⁻¹)
  rw [Subgroup.mem_subgroupOf] at hc
  have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hc b hbB
  have e1 : (s⁻¹ * (τ : AbsGaloisRat) * s) b = b := by simpa using hfix
  have e2 : (τ : AbsGaloisRat) (s b) = s b := by
    have := congrArg s e1
    simpa [mul_apply] using this
  exact e2

theorem finrank_eq {A B : Fld} [NumberField A] [NumberField B] (hAB : A ≤ B) :
    (letI := ArtinGalois.alg hAB; Module.finrank A B) = (DworkFamily.St.Gal B).relIndex (DworkFamily.St.Gal A) := by
  rw [gal_eq, gal_eq, ← TotallyRealFunctoriality.QuadraticStepLifting.rf hAB, IntermediateField.relfinrank_eq_finrank_of_le hAB]
  rfl

theorem field_step {A B : Fld} [NumberField A] [NumberField B] (hAB : A ≤ B)
    (hn : ((DworkFamily.St.Gal B).subgroupOf (DworkFamily.St.Gal A)).Normal) (hp : ((DworkFamily.St.Gal B).relIndex (DworkFamily.St.Gal A)).Prime) :
    letI := ArtinGalois.alg hAB; IsGalois A B ∧ (Module.finrank A B).Prime := by
  letI := ArtinGalois.alg hAB
  refine ⟨?_, (finrank_eq hAB) ▸ hp⟩
  have hN : Normal A (IntermediateField.extendScalars hAB) := normal_of_normal hAB hn
  have hN' : Normal A B := hN
  exact isGalois_iff.2 ⟨inferInstance, hN'⟩

end ArtinGaloisProofs.layerMult
