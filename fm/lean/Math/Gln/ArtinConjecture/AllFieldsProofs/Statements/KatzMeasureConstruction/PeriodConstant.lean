import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialFourierDefs
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def degOf (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ) (K : Type) [Field K] [NumberField K] [Algebra E K]
    (k : (K →+* ℂ) → ℤ) (σ : K →+* ℂ) : ℕ :=
  if σ ∈ Φ E ιE K then (k σ - 1).toNat else (-k σ).toNat

def HeadPerConst : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (k : (K →+* ℂ) → ℤ),
      (∀ σ, (σ ∈ Φ E ιE K → 1 ≤ k σ) ∧ (σ ∉ Φ E ιE K → k σ ≤ 0)) →
      (∏ σ ∈ Φ E ιE K, (((k σ - 1).toNat.factorial : ℕ) : ℂ_[p])) *
          ArtinSoluble.X.Katz.per ι (Φ E ιE K) 1 (fun _ => Ω ι E ιE) (degOf E ιE K k) = Per ι E ιE k

end ArtinAllFieldsProofs.Z.X
