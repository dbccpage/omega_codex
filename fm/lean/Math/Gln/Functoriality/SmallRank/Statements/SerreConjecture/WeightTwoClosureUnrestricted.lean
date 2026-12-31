import Mathlib
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.WeightTwoAlgebraicClosure
open NumberField IsDedekindDomain Filter
open scoped NNReal Pointwise
noncomputable section
namespace SerreModularityOrdinary
open TotallyRealEllipticStatement GT

def SerreBarAll : Prop :=
  ∃ C : ℕ, ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : ℕ) [Fact p.Prime], C < p → CycloBig F L p →
  ∀ (r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField p)), ContinuousBar r → BigImageBar r → OddBar r →
  ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ φ : G F → ℂ, IsHilbertForm φ ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ c : ℂ,
      UnramifiedAt φ v ∧ HeckeEigen φ v c ∧
      ∀ Φ : ArtinSatoTate.FrobAt L v, CongBar (ι.symm c) (r (Φ.σ : Gal(L/F))).val.trace
end SerreModularityOrdinary
