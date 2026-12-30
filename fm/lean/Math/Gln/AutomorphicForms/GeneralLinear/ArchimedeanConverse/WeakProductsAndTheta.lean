import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProductParameters
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def CofinalWeakProductsExist : Prop := LiftsAndProducts → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ProductsOffCofinalSets F
def ThetaForRealParameters : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (P : Form F → (F →+* ℂ) → Multiset (ℤ × ℂ)), ArchimedeanParameterAssignment P → Theta F → ThP P
def ArT {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) : Prop :=
  ∀ (n : ℕ) (τ : F →+* ℂ), (gA A τ : G F n →* GL (Fin n) ℝ) = gr τ ∧ ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e

end GeneralLinearForms.ArchimedeanConverse
