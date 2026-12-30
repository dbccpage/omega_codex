import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WeakProductsAndTheta
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.UnitaryWeakLifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def ExponentsAtInfinityAdditive : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (P : Form F → (F →+* ℂ) → Multiset (ℤ × ℂ)) (τ : F →+* ℂ),
  (∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e) →
  (∀ f L τ, Eigen f → IsArchimedeanParameterList volume A f L → pR (P f τ) = (L τ : Multiset CharacterEntry).map Prod.snd) → AdditiveExponentsAtInfinity F → AdP P τ

end GeneralLinearForms.ArchimedeanConverse
