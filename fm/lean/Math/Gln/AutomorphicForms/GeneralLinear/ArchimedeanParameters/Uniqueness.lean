import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SquareIntegral
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def St_cls : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (c : ℤ)
  (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (L : ι → List CharacterEntry), IsSelfDualMeasure μ → (c = 1 ∨ c = -1) → IsClosedInvariantFormSpace f M 𝒰 → HasPrincipalSeriesWhittakerModel μ A c L 𝒰 → (∀ i, (L i).length = f.n) →
  ∀ v : G k f.n → ℂ, InCuspidalClass f v → ∀ i, GG μ (jA A i) (L i) v
def ArchimedeanExponentsDependOnClass : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f g : Form k) (L L' : ι → List CharacterEntry),
  IsSelfDualMeasure μ → Eigen f → Same f g → IsArchimedeanParameterList μ A f L → IsArchimedeanParameterList μ A g L' → ∀ i, (L i : Multiset CharacterEntry).map (rA 𝕜) = (L' i : Multiset CharacterEntry).map (rA 𝕜) ∧ (L i : Multiset CharacterEntry).map (rB 𝕜) = (L' i : Multiset CharacterEntry).map (rB 𝕜)
structure ArchimedeanParameterBasics {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k ℂ ι) (μ : Measure ℂ) (Φ : Form k → ι → Multiset CharacterEntry) : Prop where
  same : ∀ f g, Same f g → Φ f = Φ g
  zero : ∀ f, ¬ Eigen f → Φ f = 0
  chr : ∀ f L, Eigen f → IsArchimedeanParameterList μ A f L → ∀ w, IsUnlinkedRearrangement (L w) (Φ f w)
  mdl : ∀ (f : Form k) (L : ι → List CharacterEntry), Eigen f → (∀ w, (L w : Multiset CharacterEntry) = Φ f w) → IsArchimedeanParameterList μ A f L ∧
    ∀ (c : ℤ) M (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), c = 1 ∨ c = -1 → IsClosedInvariantFormSpace f M 𝒰 → 𝒰 ≠ ⊥ → HasPrincipalSeriesWhittakerModel μ A c L 𝒰
def BasicComplexParametersExist : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k ℂ ι) (μ : Measure ℂ), IsSelfDualMeasure μ → ∃ Φ, ArchimedeanParameterBasics A μ Φ
def WhittakerAsymptoticLowerBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (c : 𝕜) (L : List CharacterEntry) (x : CharacterEntry), c ≠ 0 → (L ++ [x]).length = n → ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (L ++ [x]),
  ∃ (U : Set (GL (Fin n) 𝕜)) (C r₀ : ℝ), IsOpen U ∧ 1 ∈ U ∧ 0 < C ∧ 0 < r₀ ∧ ∀ (t : 𝕜ˣ), ∀ η ∈ U, md t.val < r₀ → C * md t.val ^ (x.2.re + ((n : ℝ) - 1) / 2) ≤ ‖Wf μ c (L ++ [x]) f (blockScalarDiagonal 1 t * η)‖
def HeightBoundOfSquareIntegrability : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (c : 𝕜) (L : List CharacterEntry) (x : CharacterEntry), NuK ν → c ≠ 0 → (L ++ [x]).length = n →
  (∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (L ++ [x]), IsWeightedSquareIntegrable μ ν (Wf μ c (L ++ [x]) f)) → -1 / 2 < x.2.re
def ArchimedeanExponentsOfDual : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (f g : Form k) (L L' : ι → List CharacterEntry), IsSelfDualMeasure μ → IsArchimedeanParameterList μ A f L → IsArchimedeanParameterList μ A g L' →
  (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ (a.map (·⁻¹))) → ∀ w, (L' w : Multiset CharacterEntry).map (rA 𝕜) = ((L w : Multiset CharacterEntry).map (rA 𝕜)).map (fun z => -z) ∧
    (L' w : Multiset CharacterEntry).map (rB 𝕜) = ((L w : Multiset CharacterEntry).map (rB 𝕜)).map fun z => -z
def ArchimedeanListsOfTwist : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (f g χ : Form k) (L : ι → List CharacterEntry) (x : ι → CharacterEntry),
  IsSelfDualMeasure μ → IsArchimedeanParameterList μ A f L → IsArchimedeanParameterList μ A χ (fun w => [x w]) → (∀ᶠ v in cofinite, ∃ a e, Sat v f.φ a ∧ Sat v χ.φ {e} ∧ Sat v g.φ (a.map (· * e))) → IsArchimedeanParameterList μ A g fun w => (L w).map fun y => y + x w
def ArchimedeanExponentsOfCentralCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (f g : Form k) (L L' : ι → List CharacterEntry), IsSelfDualMeasure μ → IsArchimedeanParameterList μ A f L → IsArchimedeanParameterList μ A g L' →
  (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ {a.prod}) → ∀ w, (L' w : Multiset CharacterEntry).map (rA 𝕜) = {((L w : Multiset CharacterEntry).map (rA 𝕜)).sum} ∧ (L' w : Multiset CharacterEntry).map (rB 𝕜) = {((L w : Multiset CharacterEntry).map (rB 𝕜)).sum}
def ComplexExponentsNegativeConjugate : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k ℂ ι) (μ : Measure ℂ) (f : Form k) (L : ι → List CharacterEntry), IsSelfDualMeasure μ → Eigen f → IsArchimedeanParameterList μ A f L →
  ∀ w, ((L w : Multiset CharacterEntry).map (rA ℂ)).map (fun z => -conj z) = (L w : Multiset CharacterEntry).map (rB ℂ)
def UnlinkedRearrangementSymmetries : Prop := (∀ L Φ, IsUnlinkedRearrangement L Φ → IsUnlinkedRearrangement (L.map fun x => -x) (Φ.map fun x => -x)) ∧ (∀ L Φ y, IsUnlinkedRearrangement L Φ → IsUnlinkedRearrangement (L.map fun x => x + y) (Φ.map fun x => x + y)) ∧
  (∀ L Φ, IsUnlinkedRearrangement L Φ → ((L : Multiset CharacterEntry).map (rA ℂ)).map (fun z => -conj z) = (L : Multiset CharacterEntry).map (rB ℂ) → IsUnlinkedRearrangement L (Φ.map fun x => (x.1, -conj x.2))) ∧ ∀ x : CharacterEntry, IsUnlinkedRearrangement [x] {x}

end GeneralLinearForms.ArchimedeanParameters
