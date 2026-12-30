import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzCocycleTransfer.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix NumberField IsDedekindDomain
open ArtinSoluble.X.Katz
open ArtinSoluble.Z.K (padicEmb Induces)
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def HeadPolyExp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (X : ArtinSoluble.Z.K.CMTypeData E p), IsStdX ι E ιE X →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (n : Type) [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1),
    ∀ (Q : (K →+* ℂ) → MvPolynomial (Fin 1 × Fin 1) ℂ) (nQ : (K →+* ℂ) → ℕ), (∀ σ, (Q σ).IsHomogeneous (nQ σ)) →
      ∃ (S : Finset (n → (E →+* ℂ) → ℕ)) (coef : (n → (E →+* ℂ) → ℕ) → ℂ),
        (∀ y : n → ArtinSoluble.Z.K.Af E, ∏ σ, ev ι ((B.pt (EmbeddingInducedPlaces ι E ιE) y).map (padicEmb ι σ)) (Q σ) =
          ∑ e ∈ S, ι (coef e) * ∏ i, ∏ τ, padicEmb ι τ (y i) ^ e i τ) ∧
        (∀ (c : ℂ) (F : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ), F 0 = 0 →
          conv ιE B X c (polynomialWeightFraction (Φ E ιE K) F Q) = ∑ e ∈ S, (c * coef e) • X.frac (F ∘ MatrixCoordinates₂.lin B.b) e) ∧
        ∀ e ∈ S, X.per e = per ι (Φ E ιE K) 1 (fun _ => Ω ι E ιE) nQ

end ArtinAllFieldsProofs.Z.X
