import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.FlatConfigurations
import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.FlippedIntegrand
import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFamilies.ExponentialSelection
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnnestingProof
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly ArtinGaloisProofs.LoneResidue
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem rkL_mems_eq_kindRank (ξ : KindPoint B) : rkL (kindPointMembers ξ) = kindRank ξ.1 := by
  rcases ξ with ⟨π | ⟨π, π', z⟩, s⟩ <;> simp [rkL, kindPointMembers, kindRank]

theorem rkL_flatMap_mems (l : List (KindPoint B)) : rkL (l.flatMap kindPointMembers) = (l.map fun ξ => kindRank ξ.1).sum := by
  induction l with
  | nil => simp [rkL]
  | cons ξ l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih, ← rkL_mems_eq_kindRank]
    simp [rkL, List.map_append, List.sum_append]

theorem rkG_groupsOfFlatConfig {k : ℕ} (ms : Fin k → ℕ) (α : Fin k → ℂ) (ξ : Fin (∑ j, ms j) → KindPoint B) :
    rkG (groupsOfFlatConfig ms α ξ) = ∑ a, kindRank (ξ a).1 := by
  simp only [rkG, groupsOfFlatConfig, List.map_ofFn, List.sum_ofFn, Function.comp_def, rkL_flatMap_mems]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]

end ArtinGaloisProofs.UnnestingProof
