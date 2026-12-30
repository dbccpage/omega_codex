import Mathlib
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.WeightTwoBigImage
open NumberField IsDedekindDomain Filter
noncomputable section
namespace SerreModularityOrdinary
open TotallyRealEllipticStatement GT

def CycloBig (F L : Type) [Field F] [Field L] [Algebra F L] (p : ℕ) : Prop :=
  8 < Module.finrank F (IntermediateField.adjoin F {ζ : L | ζ ^ p = 1})

def SerreAll : Prop :=
  ∃ C : ℕ, ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : ℕ) [Fact p.Prime], C < p → CycloBig F L p →
  ∀ (r : Gal(L/F) →* GL (Fin 2) (ZMod p)), BigImage r → OddDet r →
  ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ φ : G F → ℂ, IsHilbertForm φ ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ c : ℂ,
      UnramifiedAt φ v ∧ HeckeEigen φ v c ∧
      ∀ Φ : ArtinSatoTate.FrobAt L v, Cong (ι.symm c) (r (Φ.σ : Gal(L/F))).val.trace
end SerreModularityOrdinary
