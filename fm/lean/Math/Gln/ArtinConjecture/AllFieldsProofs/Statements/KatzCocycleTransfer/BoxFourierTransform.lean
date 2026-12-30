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

def FourierTransformOfBoxes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (X : ArtinSoluble.Z.K.CMTypeData E p), IsStdX ι E ιE X →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (n : Type) [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1),
    ∀ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → n → ArtinSoluble.Z.K.Af E) (mm : Fin m → ℕ), (∀ j, mm j ≠ 0) → ∀ y : n → ArtinSoluble.Z.K.Af E,
      ft (P ι E ιE K) (∑ j, c j • (B.pt (EmbeddingInducedPlaces ι E ιE) '' ArtinSoluble.Z.K.box .univ (x j) (mm j : E)).indicator 1) (MatrixCoordinates₂.lin B.b y) =
        B.vol (EmbeddingInducedPlaces ι E ιE) * ∑ j, c j * ArtinSoluble.Z.K.schwartz (EmbeddingInducedPlaces ι E ιE) (x j) (mm j) y

end ArtinAllFieldsProofs.Z.X
