import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
set_option autoImplicit false
open scoped NumberField
open NumberField DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.StepWeightsRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem stepW_nodup (b κ : ℕ) (hκ : 0 < κ) : (stepWeights b κ).Nodup := by
  unfold stepWeights
  refine Multiset.Nodup.map_on ?_ (Finset.Icc (-(b : ℤ)) b).nodup
  intro x _ y _ h
  have hk : (κ : ℤ) ≠ 0 := by exact_mod_cast hκ.ne'
  exact mul_right_cancel₀ hk h

theorem stepW_card (b κ : ℕ) : (stepWeights b κ).card = 2 * b + 1 := by
  unfold stepWeights
  rw [Multiset.card_map, Finset.card_val, Int.card_Icc]
  omega

theorem regGeom (b κ : ℕ) (hp : p = 2 * b + 1) (hκ : 0 < κ) {K : Fld} {r : Rep p p} (hrep : IsRep K r)
    (hunr : RegularReciprocity.St.IsUnramifiedAlmostEverywhere K r) (hst : HasStepHodgeTateWeights K b κ r) : RegularReciprocity.St.RegGeom .dR K (fun _ => stepWeights b κ) r where
  rep := hrep
  unr := hunr
  loc := fun P hP hpP => ⟨trivial, fun j hj => ⟨(hst P ⟨hP, hpP⟩ j hj).1, (hst P ⟨hP, hpP⟩ j hj).2 1⟩⟩
  reg := fun _ => ⟨stepW_nodup b κ hκ, by rw [stepW_card, hp]⟩

theorem aut_of (hR : RegularReciprocity.St.ReciprocityCompatibleEverywhere) (b κ : ℕ) (hp : p = 2 * b + 1) (hκ : 0 < κ) (K : Fld) [NumberField K]
    [IsCMField K] (ι : Ql p ≃+* ℂ) {r : Rep p p} (hrep : IsRep K r)
    (hunr : RegularReciprocity.St.IsUnramifiedAlmostEverywhere K r) (hst : HasStepHodgeTateWeights K b κ r) (hirr : RegularReciprocity.St.Irr K r) :
    RegularReciprocity.St.Aut K ι (fun _ => stepWeights b κ) r :=
  hR.1.1.2.1.1 .dR p p K ι _ r (Or.inr inferInstance) (Nat.Prime.pos Fact.out) (regGeom b κ hp hκ hrep hunr hst) hirr

end ArtinGaloisProofs.StepWeightsRepresentation
