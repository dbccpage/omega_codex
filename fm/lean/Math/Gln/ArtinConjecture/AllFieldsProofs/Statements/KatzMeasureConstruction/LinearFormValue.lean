import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LinearForm
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.TestFunctionInvariance
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def HeadFormValue : Prop :=
  HeadTestSplit → HeadTestInv → HeadCycle →
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K],
      ArtinSoluble.X.Katz.Cocycle ι (Φ E ιE K) (P ι E ιE K) 1 (fun _ => Ω ι E ιE) →
    ∀ (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
    ∀ (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)), IsOpenIn U → ∀ (A : Finset (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)), (∀ a ∈ A, ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) →
    ∀ (n : ℕ) (u : Fin n → Kˣ), n + 1 = ArtinSoluble.L.Op.top K 1 → (∀ i, ArtinGalois.Z.iK K 1 (gl1 (u i)) ∈ U) →
    ∃ μ : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 → List (GL (Fin 1) K × GL (Fin 1) K) → (ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
      (∀ a t, ArtinSoluble.X.Katz.IsDist (μ a t)) ∧
      ∀ (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ), Cont (G := Gal K S) χ → IsCrit ι E ιE χ k →
        thetaForm ι (Φ E ιE K) S (P ι E ιE K) U A u μ (fun g => (χ g : ℂ_[p])) =
          ArtinSoluble.X.Katz.per ι (Φ E ιE K) 1 (fun _ => Ω ι E ιE) (degOf E ιE K k) *
            ι (∑ a ∈ A, ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
              ArtinSoluble.X.Katz.gau (pr1 (stdList u π))
                (ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) (ArtinSoluble.X.Katz.ft (P ι E ιE K) (hA ι S (P ι E ιE K) U a χ k)) (katzMonomialSymbol E ιE K k)))

end ArtinAllFieldsProofs.Z.X
