import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SchurLemma
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def CapelliCommutesWithRightTranslation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (f : GL (Fin n) 𝕜 → ℂ) (u : ℂ) (x y : GL (Fin n) 𝕜), SmoothAt (MonoidHom.id _) f → capelli (MonoidHom.id _) u (fun z => f (z * y)) x = capelli (MonoidHom.id _) u f (x * y)
def CapelliOperatorTranspose : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (κ : Mx n 𝕜 → ℂ) (u : ℂ), μ.IsAddHaarMeasure → Cpt κ → ContDiff ℝ (⊤ : ℕ∞) κ → ∃ κ' : Mx n 𝕜 → ℂ, Cpt κ' ∧ ContDiff ℝ (⊤ : ℕ∞) κ' ∧
  ∀ f : GL (Fin n) 𝕜 → ℂ, SmoothAt (MonoidHom.id _) f → GeneralLinearIntegral μ (fun x => κ x.val * capelli (MonoidHom.id _) u f x) = GeneralLinearIntegral μ fun x => κ' x.val * f x
def CapelliOperatorPolynomial : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (f : GL (Fin n) 𝕜 → ℂ), SmoothAt (MonoidHom.id _) f → (∀ u, SmoothAt (MonoidHom.id _) (capelli (MonoidHom.id _) u f)) ∧
  ∀ g, ∃ a : ℕ → ℂ, a n = f g ∧ ∀ u, capelli (MonoidHom.id _) u f g = ∑ j ∈ Finset.range (n + 1), u ^ j * a j

end GeneralLinearForms.ArchimedeanModels
