import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OddDeterminant
open NumberField IsDedekindDomain Filter
noncomputable section
namespace TotallyRealModularity
def SerreAll : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → 8 < Module.finrank F (CyclotomicField p F) →
  Large r → TotOdd r → ∃ φ : GT.G F → ℂ, IsWeightTwoCuspFormWithCharacter φ ∧ ∀ᶠ v in cofinite, ∃ c : ℂ, IsSphericalHeckeEigenvector φ v c ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1
end TotallyRealModularity
