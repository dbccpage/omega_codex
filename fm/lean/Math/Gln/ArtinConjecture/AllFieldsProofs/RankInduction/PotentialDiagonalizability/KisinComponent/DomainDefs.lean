import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def DomConn (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (σ σ' : AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.Ol p)) : Prop :=
  ∃ h : LocalLiftingRing.HodgeTateWeightFamily p, PadicHodge.D.S k k P h σ ∧ ∀ E₀ : PField p, FiniteDimensional ℚ_[p] E₀ → ∃ E ≥ E₀, ∃ (B : Dom E)
    (τ : CharactersWithLocalConditions.G → ArtinAllFields.Gal.Mat n B), IsLift (fun g : AutomorphyLiftingStatement.loc k P => τ g) ∧
    (∀ b : B.Pt, ∃ σb : AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.Ol p), PadicHodge.D.S k k P h σb ∧
      ∀ g ∈ AutomorphyLiftingStatement.loc k P, (τ g).map b.f = (AutomorphyLiftingStatement.gen σb g : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p))) ∧
    ∀ s ∈ ({σ, σ'} : Set (AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.Ol p))), ∃ b : B.Pt, ∀ g ∈ AutomorphyLiftingStatement.loc k P,
      (τ g).map b.f = (AutomorphyLiftingStatement.gen s g : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p))

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
