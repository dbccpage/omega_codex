import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LinearForm
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def HeadTestInv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
    ∀ (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)), IsOpenIn U → ∀ a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1, (∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) →
    ∀ (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ), Cont (G := Gal K S) χ → IsCrit ι E ιE χ k →
      (∀ y, hA ι S (P ι E ιE K) U a χ k y ≠ 0 → ∀ w ∈ P ι E ιE K ∪ ConjugateTypePlaces ι E ιE K, Valued.v ((y 0 0) w) = 1) ∧
      ∀ γ : Kˣ, ArtinGalois.Z.iK K 1 (gl1 γ) ∈ U →
        ArtinSoluble.X.Katz.move 1 (gl1 γ) (ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) (ArtinSoluble.X.Katz.ft (P ι E ιE K) (hA ι S (P ι E ιE K) U a χ k))
          (katzMonomialSymbol E ιE K k)) =
        ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) (ArtinSoluble.X.Katz.ft (P ι E ιE K) (hA ι S (P ι E ιE K) U a χ k)) (katzMonomialSymbol E ιE K k)

end ArtinAllFieldsProofs.Z.X
