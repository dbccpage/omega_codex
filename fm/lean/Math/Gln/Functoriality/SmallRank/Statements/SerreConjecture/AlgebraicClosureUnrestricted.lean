import Gln.Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureLargePrimes
open NumberField IsDedekindDomain Filter
noncomputable section
namespace TotallyRealModularity
def SerreBarAll : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (PadicAlgClResidueField₂ p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → 8 < Module.finrank F (CyclotomicField p F) →
  IsContinuousWithLargeImage r → TotOdd r → ∃ φ : GT.G F → ℂ, IsWeightTwoCuspFormWithCharacter φ ∧ ∀ᶠ v in cofinite, ∃ c : PadicAlgClValuationRing p, IsSphericalHeckeEigenvector φ v (ι c) ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, IsLocalRing.residue (PadicAlgClValuationRing p) c = (r Φ.σ).val.trace
end TotallyRealModularity
