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

def HeadGaussLinE : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (X : ArtinSoluble.Z.K.CMTypeData E p), IsStdX ι E ιE X → ∀ (n : Type) [Fintype n] [DecidableEq n] (G : ArtinSoluble.Z.K.Config E n),
    G.Fits X → ∀ H : G.V → Matrix (n × X.Φ) (n × X.Φ) ℂ, ArtinSoluble.Z.K.IsMetric (X.gl.comp G.ρ) H →
    ∀ (v : Fin (ArtinSoluble.Z.K.dim E n) → G.V) (m : ℕ) (c : Fin m → ℂ) (x : Fin m → n → ArtinSoluble.Z.K.Af E) (mm : Fin m → ℕ)
      (e : Fin m → n → (E →+* ℂ) → ℕ), (∀ j, mm j ≠ 0 ∧ ArtinSoluble.Z.K.box .univ (x j) (mm j : E) ⊆ G.supp) →
      ArtinSoluble.Z.K.gauss (fun a => H (v ((X.ord n).symm a)))
          (∑ j, c j • X.frac (ArtinSoluble.Z.K.schwartz (insert G.w₂ X.conn) (x j) (mm j)) (e j)) =
        ∑ j, c j * ArtinSoluble.Z.K.gauss (fun a => H (v ((X.ord n).symm a)))
          (X.frac (ArtinSoluble.Z.K.schwartz (insert G.w₂ X.conn) (x j) (mm j)) (e j))

end ArtinAllFieldsProofs.Z.X
