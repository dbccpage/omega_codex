import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

def CentralCharacterExists : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n), ∃ ω : x.Kˣ →* ℂˣ, σ.IsCentralCharacter ω
def JShiftSt : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n m : ℕ) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (P Pd ε : ℂ → ℂ),
  0 < m → m < n → σ.Generic → τ.Generic → LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε → ∀ ω, τ.IsCentralCharacter ω →
  ∀ V ∈ σ.Wh D.ψ, ∀ W' ∈ τ.Wh D.ψ⁻¹, ∃ e e' : ℂ → ℂ,
    LocalCorrespondence.Quot x P (LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - m - 1) V W') e ∧ LocalCorrespondence.Quot x Pd (LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V)) (LocalCorrespondence.tilde W')) e' ∧
    ∀ s, e' (1 - s) = (ω (-1) : ℂ) ^ (n - 1) * ε s * e s
def CentralCharacterExistence : Prop := CentralCharacterExists
def JShift : Prop := CentralCharacterExists → JShiftSt
def RankinSelbergEquationOfShift : Prop := CentralCharacterExists → JShiftSt → RankinSelbergFunctionalEquationOddRank
end ArtinGalois.EllipticWhittakerLocal
