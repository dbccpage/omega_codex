import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ConnectTransitivity.ConnectIntrinsic
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem trans (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (hA : ArtinGalois.Loc.IsPadicPlace p k P) (σ₁ σ₂ σ₃ : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p))
    (h₁ : ArtinGalois.Loc.Connect k P σ₁ σ₂) (h₂ : ArtinGalois.Loc.Connect k P σ₂ σ₃) : ArtinGalois.Loc.Connect k P σ₁ σ₃ := by
  obtain ⟨r₁₂, h, E, R, ρ, I, c, s₁, s₂, o⟩ := h₁
  obtain ⟨r₂₃, h', E', R', ρ', I', c', -, -, o'⟩ := h₂
  have d₁ := ArtinAllFieldsProofs.ConnectTransitive.conn_of hA (fun g hg => (r₁₂ g hg).1) c o
  have d₂ := ArtinAllFieldsProofs.ConnectTransitive.conn_ht hA s₂
    (ArtinAllFieldsProofs.ConnectTransitive.conn_of hA (fun g hg => (r₂₃ g hg).1) c' o')
  exact ArtinAllFieldsProofs.ConnectTransitive.of_conn hA c.fd c.large (fun g hg => (r₁₂ g hg).1) (fun g hg => (r₂₃ g hg).2)
    (ArtinAllFieldsProofs.ConnectTransitive.conn_trans hA d₁ d₂)

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
