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

def HeadMetricE : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (X : ArtinSoluble.Z.K.CMTypeData E p), IsStdX ι E ιE X →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (n : Type) [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1),
    ∀ (a a' : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (G : ArtinSoluble.Z.K.Config E n) (eV : (GL (Fin 1) K × GL (Fin 1) K) ≃ G.V)
      (eΓ : (↥(MatrixCoordinates₂.stab a) × ↥(MatrixCoordinates₂.stab a')) ≃* G.Γ), CfgFor ι ιE B a a' G eV eΓ →
      ArtinSoluble.Z.K.IsMetric (X.gl.comp G.ρ) (fun v => metricSubfieldCoords ιE B X (eV.symm v))

end ArtinAllFieldsProofs.Z.X
