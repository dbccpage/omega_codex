import Mathlib
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.WeightTwoBigImage
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.WeightTwoClosureUnrestricted
open NumberField IsDedekindDomain Filter
open scoped NNReal Pointwise
noncomputable section
namespace SerreModularityOrdinary
open TotallyRealEllipticStatement GT

def TameOrUnitBar {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {p : ℕ}
    [Fact p.Prime] (r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField p)) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ v.asIdeal →
    (∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Nat.Coprime (Nat.card ((P.inertia Gal(L/F)).map r)) p) ∨
    (Ideal.absNorm v.asIdeal : ZMod p) = 1 ∨ (Ideal.absNorm v.asIdeal : ZMod p) = -1

def SerreBarAny : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : ℕ) [Fact p.Prime], 24 < p →
  ∀ (r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField p)), ContinuousBar r → BigImageBar r → OddBar r →
    TameOrUnitBar r →
  ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ φ : G F → ℂ, IsHilbertForm φ ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ c : ℂ,
      UnramifiedAt φ v ∧ HeckeEigen φ v c ∧
      ∀ Φ : ArtinSatoTate.FrobAt L v, CongBar (ι.symm c) (r (Φ.σ : Gal(L/F))).val.trace
end SerreModularityOrdinary
