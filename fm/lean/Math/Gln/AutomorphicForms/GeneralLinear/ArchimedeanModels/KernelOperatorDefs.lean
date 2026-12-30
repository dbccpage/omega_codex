import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SmoothRepresentationDefs
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel
import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ClassInnerProduct

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def RtH : G k n →* (AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) where
  toFun := RankinSelbergDefinitions.RightTranslationOperator₂
  map_one' := by ext φ g; simp [RankinSelbergDefinitions.RightTranslationOperator₂]
  map_mul' y y' := by ext φ g; simp [RankinSelbergDefinitions.RightTranslationOperator₂, mul_assoc]
def RepresentationAtInfinitePlace (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : GL (Fin n) 𝕜 →* (AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) := RtH.comp (jA A i)
def DerivativeWordsBound (A : UniformInfinitePlaces k 𝕜 ι) (N : ℕ) (v : AdelicBoundedContinuous k n) (B : ℝ) : Prop := ∀ w, w.length ≤ N → ∀ g, ‖archVectorFieldWord A w v g‖ ≤ B
def IsSymmetricBumpKernel (β : Mx n 𝕜 → ℝ) : Prop := Cpt (fun x => (β x : ℂ)) ∧ ContDiff ℝ (⊤ : ℕ∞) β ∧ (∀ x, 0 ≤ β x) ∧ 0 < β (1 : GL (Fin n) 𝕜).val ∧ ∀ x : GL (Fin n) 𝕜, β x⁻¹.val = β x.val
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def IsRapidlyIntegrableKernel (F : GL (Fin n) 𝕜 → ℂ) : Prop := Continuous F ∧ ∀ r : ℕ, IGc μ fun x => F x * (bn x ^ r : ℝ)
def cJ (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (F : GL (Fin n) 𝕜 → ℂ) (v : G k n → ℂ) (g : G k n) : ℂ := GeneralLinearIntegral μ fun x => F x * v (g * jA A i x)
def archKernelOperatorProd (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (v : G k n → ℂ) : G k n → ℂ := (Finset.univ : Finset ι).toList.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) v
def FunctionalEquationKernelDifference (kL kR : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (x : GL (Fin n) 𝕜) : ℂ := Ψ x.val * kL (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) -
  MatrixFourierTransform₂ μ Ψ x⁻¹.val * kR (a * dt x) * (md (dt x).val ^ (-((n : ℝ) + 1) / 2) : ℝ)

end GeneralLinearForms.ArchimedeanModels
