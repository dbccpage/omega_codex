import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

section
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) (n : ℕ)
def mG : Measure (GL (Fin n) 𝕜) := ((muM μ n n).withDensity fun x => ENNReal.ofReal ((md (of x).det)⁻¹ ^ n)).map gm
def mB : Measure (GL (Fin n) 𝕜) := ((Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => μ).prod
  ((Measure.pi fun _ : Fin n => μ).withDensity fun t => ENNReal.ofReal (∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)))).map
    fun p => nN p.1 * gm (of.symm (diagonal p.2))
end
def IsUpperTriangularGL {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (p : GL (Fin n) 𝕜) : Prop := ∀ a b : Fin n, b < a → p.val a b = 0

def IwasawaDecompositionBounds₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), IsCompact {o : GL (Fin n) 𝕜 | IsUnitaryGL o} ∧ IsUnitaryGL (1 : GL (Fin n) 𝕜) ∧
  (∀ o : GL (Fin n) 𝕜, IsUnitaryGL o → HasEntriesBoundedBy 1 o ∧ ‖o.val.det‖ = 1 ∧ IsUnitaryGL o⁻¹ ∧ ∀ o', IsUnitaryGL o' → IsUnitaryGL (o * o')) ∧
  (∀ (g : GL (Fin n) 𝕜) (C : ℝ), HasEntriesBoundedBy C g → ∃ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜), Uni y ∧ IsUnitaryGL o ∧ g = y * dg t * o ∧ ∀ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ n * C) ∧
  ∀ (y y' : GL (Fin n) 𝕜) (t t' : Fin n → 𝕜ˣ) (o o' : GL (Fin n) 𝕜), Uni y → Uni y' → IsUnitaryGL o → IsUnitaryGL o' → y * dg t * o = y' * dg t' * o' → ∀ j, ‖(t j).val‖ = ‖(t' j).val‖
def ExistsUnitaryProbabilityMeasure : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), ∃ ν : Measure (GL (Fin n) 𝕜), NuK ν
def St_hg : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ n : ℕ, IsFiniteMeasureOnCompacts (mG μ n) ∧ mG μ n ≠ 0 ∧
  (∀ g, (mG μ n).map (g * ·) = mG μ n ∧ (mG μ n).map (· * g) = mG μ n) ∧
  (∀ F : GL (Fin n) 𝕜 → ℂ, (IGc μ F ↔ Integrable F (mG μ n)) ∧ GeneralLinearIntegral μ F = ∫ x, F x ∂mG μ n) ∧
  ∀ F : GL (Fin n) 𝕜 → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂mG μ n = ∫⁻ x, F (gm x) * ENNReal.ofReal ((md (of x).det)⁻¹ ^ n) ∂muM μ n n
def UpperTriangularMeasureProperties : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ n : ℕ, IsFiniteMeasureOnCompacts (mB μ n) ∧ mB μ n ≠ 0 ∧ (∀ᵐ p ∂mB μ n, IsUpperTriangularGL p) ∧
  ∀ p : GL (Fin n) 𝕜, IsUpperTriangularGL p → (mB μ n).map (p * ·) = mB μ n ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ (mB μ n).map (· * p) = c • mB μ n
def IwasawaProductMeasureFormula : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)), NuK ν →
  ∃ c : ℝ, 0 < c ∧ ((mB μ n).prod ν).map (fun x => x.1 * x.2) = ENNReal.ofReal c • mG μ n
def St_inf : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)), NuK ν → ∃ c : ℝ, 0 < c ∧
  (∀ F : GL (Fin n) 𝕜 → ℝ≥0∞, Measurable F → ENNReal.ofReal c * ∫⁻ x, F x ∂mG μ n = ∫⁻ o, ∫⁻ t, ∫⁻ u,
    F (nN u * gm (of.symm (diagonal t)) * o) * ENNReal.ofReal (∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) ∂ν) ∧
  ∀ F : GL (Fin n) 𝕜 → ℂ, IGc μ F → INi μ ν (fun g => UnipotentIntegral₂ μ fun y => F (y * g)) ∧ c * GeneralLinearIntegral μ F = UnipotentQuotientIntegral₄ μ ν fun g => UnipotentIntegral₂ μ fun y => F (y * g)
