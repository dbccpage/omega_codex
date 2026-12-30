import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def ResOn (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p n) : Prop :=
  ∀ g ∈ H, ∀ i j : Fin n, ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ < 1

def ConjStepOn (H : Subgroup (PadicHodge.Γ p)) (ρ ρ' : PadicHodge.LRep p n) : Prop :=
  ∃ X : GL (Fin n) (PadicHodge.Qp p), PadicHodge.Crys H ρ ∧ ResOn H ρ ∧ ResOn H ρ' ∧ ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹

def FamStepOn (H : Subgroup (PadicHodge.Γ p)) (ρ ρ' : PadicHodge.LRep p n) : Prop :=
  ∃ (X : Type) (𝒜 : Subalgebra (PadicHodge.Qp p) (X → ℂ_[p])) (r : X → PadicHodge.LRep p n) (Mw : PadicHodge.Γ p → Multiset ℤ) (x y : X),
    IsDomain 𝒜 ∧ (∀ f : X → ℂ_[p], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜) ∧
    (∀ g ∈ H, ∀ i j : Fin n, (fun x : X => ((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j : ℂ_[p])) ∈ 𝒜) ∧
    (∃ c < (1 : ℝ), ∀ x : X, ∀ g ∈ H, ∀ i j : Fin n, ‖((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ c) ∧
    (∀ ε > 0, ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ ∀ g ∈ U, g ∈ H → ∀ (x : X) (i j : Fin n),
      ‖((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ ε) ∧
    (∀ x : X, PadicHodge.Crys H (r x) ∧ PadicHodge.DeR H (r x) ∧ ∀ γ : PadicHodge.Γ p, PadicHodge.HasHT H (r x) γ (Mw γ)) ∧ r x = ρ ∧ r y = ρ'

def RelOn (H : Subgroup (PadicHodge.Γ p)) : PadicHodge.LRep p n → PadicHodge.LRep p n → Prop :=
  Relation.ReflTransGen fun ρ ρ' => ConjStepOn H ρ ρ' ∨ FamStepOn H ρ ρ'

structure Realises (𝒦' : PField p) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) : Prop where
  at' : ArtinGalois.Loc.IsPadicPlace p k P
  ind : DworkFamily.St.Ind j P
  loc : DworkFamily.St.localGaloisSubgroup j k P = 𝒦'.fixingSubgroup

def Carries (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p n) (σ : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) : Prop :=
  ∀ s ∈ H, AutomorphyLiftingStatement.gen σ (DworkFamily.St.res j s) = ρ s

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
