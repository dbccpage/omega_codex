import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.UnramifiedPlaces
set_option autoImplicit false
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc
namespace ArtinGalois.AutomorphyLiftingGlobalData
def ConnMove : Prop := ∀ (p n : ℕ) [Fact p.Prime] (k k' : Fld) (P : Ideal Zb) (s : G) (ρ ρ' σ σ' : Rep n (Ol p))
  (X X' : GL (Fin n) (Ol p)), Loc.IsPadicPlace p k P → FiniteDimensional ℚ k' → (∀ g ∈ loc k' (s • P), s⁻¹ * g * s ∈ loc k P) →
  (∀ g ∈ loc k' (s • P), σ g = X * ρ (s⁻¹ * g * s) * X⁻¹) → (∀ g ∈ loc k' (s • P), σ' g = X' * ρ' (s⁻¹ * g * s) * X'⁻¹) →
  Connect k P ρ ρ' → Connect k' (s • P) σ σ'
def LargeFieldChoiceOfConjugation : Prop := Claims → PiLoc → UnramifiedSatakeCompatibility → ConnMove → ArtinGalois.Data.SlopesRes → ArtinGalois.Lift.ProjFacts → ApproxFacts →
  ArtinGalois.BMid.PropB5_3 → LargeFieldPreliminary → LargeFieldChoice
end ArtinGalois.AutomorphyLiftingGlobalData
