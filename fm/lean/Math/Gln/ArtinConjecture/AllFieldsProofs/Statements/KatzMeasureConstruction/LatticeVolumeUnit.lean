import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialFourierDefs
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def completionEmbedding₃ {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (w : FinitePlaceType K)
    (x : w.adicCompletion K) : ℂ_[p] :=
  limUnder ((𝓝 x).comap (algebraMap K (w.adicCompletion K))) fun y => ι (σ y)

def Φw {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)
    (K : Type) [Field K] [NumberField K] [Algebra E K] (w : FinitePlaceType K) : Finset (K →+* ℂ) :=
  (Φ E ιE K).filter fun σ => ArtinSoluble.Z.K.Induces ι σ w

def HeadUnitP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (w : FinitePlaceType K), w ∈ P ι E ιE K →
    ∀ (n : ℕ) (e : Fin n ≃ Φw ι E ιE K w) (a : Fin n → w.adicCompletion K),
      closure ((AddSubgroup.closure (Set.range a) : AddSubgroup (w.adicCompletion K)) : Set (w.adicCompletion K)) =
        {x | ∃ y ∈ w.adicCompletionIntegers K, x = (p : w.adicCompletion K) * y} →
      let L : Set (w.adicCompletion K) :=
        {x | ∀ y ∈ w.adicCompletionIntegers K, localAdditiveCharacter w (x * ((p : w.adicCompletion K) * y)) = 1}
      let vol : ℂ := (ArtinSoluble.X.Katz.selfDual (K := K) {w} : ℂ) * mean w (L.indicator 1)
      let x : ℂ_[p] := (ι vol)⁻¹ * (Matrix.of fun i j : Fin n => completionEmbedding₃ ι (e j).1 w (a i)).det
      x ∈ ArtinSoluble.Z.K.Witt p ∧ ‖x‖ = 1

end ArtinAllFieldsProofs.Z.X
