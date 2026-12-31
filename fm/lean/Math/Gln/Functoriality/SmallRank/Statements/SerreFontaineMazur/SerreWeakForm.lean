import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.ResiduallyIrreducible
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureTame
open NumberField IsDedekindDomain Filter
open scoped Matrix
noncomputable section
namespace TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements
def SerreIrrAny : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (PadicAlgClResidueField₂ p)) (ι : PadicAlgCl p ≃+* ℂ), 24 < p → IsOpen (r.ker : Set (Γ F)) → TotOdd r →
  (∀ v : Fin 2 → PadicAlgClResidueField₂ p, v ≠ 0 → ∃ σ : Γ F, (∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → σ ζ = ζ) ∧ ∀ c : PadicAlgClResidueField₂ p, (r σ).val *ᵥ v ≠ c • v) →
  (∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ v.asIdeal → IsTameInertiaOrNormPlusMinusOne r v) →
  ∃ φ : GT.G F → ℂ, IsWeightTwoCuspFormWithCharacter φ ∧ ∀ᶠ v in cofinite, ∃ c : PadicAlgClValuationRing p, IsSphericalHeckeEigenvector φ v (ι c) ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, IsLocalRing.residue (PadicAlgClValuationRing p) c = (r Φ.σ).val.trace
end TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements
