import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WeakProductsAndTheta
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ComplexPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

def ArU {K : Type} [Field K] [NumberField K] (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) : Prop := ∀ (n : ℕ) (w : InfinitePlace K) (e : w.Completion ≃+* ℂ),
  Continuous e → (∀ x : K, e (algebraMap K _ x) = w.embedding x) → (jA A' w : GL (Fin n) ℂ →* G K n) = infinitePlaceEmbedding w e
def cjG (n : ℕ) : GL (Fin n) ℂ →* GL (Fin n) ℂ := GeneralLinearGroup.map (starRingEnd ℂ)

def InfinitesimalCharacterAlongConj : Prop := ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) ℂ →* H) (φ : H → ℂ) (l : Multiset ℂ), InfAt (j.comp (cjG n)) φ l ↔ ArchimedeanParameters.HasAntiholomorphicInfinitesimalCharacter j φ l
def TotallyComplexInfinitesimalChars : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)), ArU A' → ∀ (n : ℕ) (w : InfinitePlace K) (φ : G K n → ℂ) (l : Multiset ℂ),
  (HasInfinitesimalCharacter w.embedding φ l ↔ InfAt (jA A' w) φ l) ∧ (HasInfinitesimalCharacter (ComplexEmbedding.conjugate w.embedding) φ l ↔ ArchimedeanParameters.HasAntiholomorphicInfinitesimalCharacter (jA A' w) φ l)
def EigenformInfinitesimalCharsOfLists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (f : Form k) (L : ι → List CharacterEntry) (i : ι) (l : Multiset ℂ),
  IsSelfDualMeasure μ → Eigen f → IsArchimedeanParameterList μ A f L → (InfAt (jA A i) f.φ l → l = (L i : Multiset CharacterEntry).map (rA 𝕜)) ∧ (ArchimedeanParameters.HasAntiholomorphicInfinitesimalCharacter (jA A i) f.φ l → l = (L i : Multiset CharacterEntry).map (rB 𝕜))

end GeneralLinearForms.ComplexPlaces
