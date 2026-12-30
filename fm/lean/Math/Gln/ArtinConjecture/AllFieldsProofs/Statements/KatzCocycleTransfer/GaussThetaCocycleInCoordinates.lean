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

def GaussThetaCocycleInCoordinates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (X : ArtinSoluble.Z.K.CMTypeData E p), IsStdX ι E ιE X →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (n : Type) [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1),
    ∃ ε : ℤˣ, ∀ (v : Fin (ArtinSoluble.Z.K.dim E n) → GL (Fin 1) K × GL (Fin 1) K) (α : Fra (Φ E ιE K) 1),
      gau (List.ofFn v) α = ((ε : ℤ) : ℂ) * ArtinSoluble.Z.K.gauss (fun a => metricSubfieldCoords ιE B X (v ((X.ord n).symm a))) (conv ιE B X (cA ιE B X) α)

end ArtinAllFieldsProofs.Z.X
