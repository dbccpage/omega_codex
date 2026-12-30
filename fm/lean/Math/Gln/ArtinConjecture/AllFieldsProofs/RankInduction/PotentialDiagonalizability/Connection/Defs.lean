import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def IsFiniteSubextensionGroup (M : PField p) (H : Subgroup (PadicHodge.Γ p)) : Prop := IsOpen (H : Set (PadicHodge.Γ p)) ∧ M.fixingSubgroup ≤ H

def IsResiduallyTrivialOn (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p n) : Prop :=
  ∀ g ∈ H, ∀ i j : Fin n, ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ < 1

def ConjStepM (M : PField p) (ρ ρ' : PadicHodge.LRep p n) : Prop :=
  ∃ (H : Subgroup (PadicHodge.Γ p)) (X : GL (Fin n) (PadicHodge.Qp p)), IsFiniteSubextensionGroup M H ∧ PadicHodge.Crys H ρ ∧ IsResiduallyTrivialOn H ρ ∧ IsResiduallyTrivialOn H ρ' ∧
    ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹

def FamStepM (M : PField p) (ρ ρ' : PadicHodge.LRep p n) : Prop :=
  ∃ (H : Subgroup (PadicHodge.Γ p)) (X : Type) (𝒜 : Subalgebra (PadicHodge.Qp p) (X → ℂ_[p])) (r : X → PadicHodge.LRep p n)
    (Mw : PadicHodge.Γ p → Multiset ℤ) (x y : X), IsFiniteSubextensionGroup M H ∧ IsDomain 𝒜 ∧
    (∀ f : X → ℂ_[p], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜) ∧
    (∀ g ∈ H, ∀ i j : Fin n, (fun x : X => ((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j : ℂ_[p])) ∈ 𝒜) ∧
    (∃ c < (1 : ℝ), ∀ x : X, ∀ g ∈ H, ∀ i j : Fin n, ‖((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ c) ∧
    (∀ ε > 0, ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ ∀ g ∈ U, g ∈ H → ∀ (x : X) (i j : Fin n),
      ‖((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ ε) ∧
    (∀ x : X, PadicHodge.Crys H (r x) ∧ PadicHodge.DeR H (r x) ∧ ∀ γ : PadicHodge.Γ p, PadicHodge.HasHT H (r x) γ (Mw γ)) ∧ r x = ρ ∧ r y = ρ'

def ConnectsWithin (M : PField p) : PadicHodge.LRep p n → PadicHodge.LRep p n → Prop :=
  Relation.ReflTransGen fun ρ ρ' => ConjStepM M ρ ρ' ∨ FamStepM M ρ ρ'

end ArtinAllFieldsProofs.PotentialDiagonalisability
