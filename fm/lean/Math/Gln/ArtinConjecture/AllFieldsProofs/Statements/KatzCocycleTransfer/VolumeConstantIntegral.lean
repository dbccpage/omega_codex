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

def HeadUnit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (X : ArtinSoluble.Z.K.CMTypeData E p), IsStdX ι E ιE X →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (n : Type) [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1),
    w0 ι ιE B X ∈ ArtinSoluble.Z.K.Witt p ∧ cA ιE B X * B.vol (EmbeddingInducedPlaces ι E ιE) ≠ 0

end ArtinAllFieldsProofs.Z.X
