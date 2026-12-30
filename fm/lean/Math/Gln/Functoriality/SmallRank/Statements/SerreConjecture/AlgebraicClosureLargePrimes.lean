import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OddDeterminant
open NumberField IsDedekindDomain Filter
open scoped Pointwise
noncomputable section
namespace TotallyRealModularity
abbrev PadicAlgClValuationRing (p : ℕ) [Fact p.Prime] : ValuationSubring (PadicAlgCl p) :=
  (Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring
abbrev PadicAlgClResidueField₂ (p : ℕ) [Fact p.Prime] : Type := IsLocalRing.ResidueField (PadicAlgClValuationRing p)
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (r : Γ F →* GL (Fin 2) (PadicAlgClResidueField₂ p))
def IsContinuousWithLargeImage : Prop := IsOpen (r.ker : Set (Γ F)) ∧ ∃ Y : GL (Fin 2) (PadicAlgClResidueField₂ p), ∀ s : GL (Fin 2) (PadicAlgClResidueField₂ p), s.val.det = 1 →
  (∀ i j, s.val i j ∈ (⊥ : Subfield (PadicAlgClResidueField₂ p))) → Y * s * Y⁻¹ ∈ r.range
def NotSt (P : Ideal (𝓞 (AlgebraicClosure F))) : Prop := ∀ X : GL (Fin 2) (PadicAlgClResidueField₂ p),
  (∀ σ : Γ F, σ • P = P → (X * r σ * X⁻¹).val 1 0 = 0 ∧ ∀ n : ℕ, (∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → σ ζ = ζ ^ n) →
    (X * r σ * X⁻¹).val 0 0 = n * (X * r σ * X⁻¹).val 1 1) →
  ∃ b, ∀ σ : Γ F, σ • P = P → (X * r σ * X⁻¹).val 0 1 = b * ((X * r σ * X⁻¹).val 0 0 - (X * r σ * X⁻¹).val 1 1)
def SerreBar : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (PadicAlgClResidueField₂ p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → 8 < Module.finrank F (CyclotomicField p F) →
  IsContinuousWithLargeImage r → TotOdd r →
  (∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsMaximal → (p : 𝓞 (AlgebraicClosure F)) ∈ P → NotSt r P) →
  ∃ φ : GT.G F → ℂ, IsWeightTwoCuspFormWithCharacter φ ∧ ∀ᶠ v in cofinite, ∃ c : PadicAlgClValuationRing p, IsSphericalHeckeEigenvector φ v (ι c) ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, IsLocalRing.residue (PadicAlgClValuationRing p) c = (r Φ.σ).val.trace
end TotallyRealModularity
