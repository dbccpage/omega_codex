import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.JacquetFunctionals

def TpB (μ : Measure ℝ) (n : ℕ) (L : List CharacterEntry) (e : ℕ → ℝ) : Prop := ∀ N : ℕ, ∃ (K : ℕ) (C : ℝ), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L, ∀ B, PBk K f B → ∀ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ),
  Uni y → IsUnitaryGL o → ‖Wf μ 1 L f (y * dg t * o)‖ * ∏ i : Fin n, (if i.val + 1 < n then (1 + ‖(rt t i).val‖) ^ N else 1) ≤ C * B * ∏ i : Fin n, md (t i).val ^ (e i.val + ((n : ℝ) - 1) / 2 - i.val)

def St_gr : Prop := ∀ (S : ℂ) (k : ℤ), (Gammaℂ (S + (k : ℂ) / 2))⁻¹ * (Gammaℂ (1 - S - (k : ℂ) / 2))⁻¹ = (-1) ^ k * ((Gammaℂ (S - (k : ℂ) / 2))⁻¹ * (Gammaℂ (1 - S + (k : ℂ) / 2))⁻¹)
def FourierBoundOfInversionForm : Prop := ∀ (k : ℕ) (η : ℝ), 0 < k → 0 < η → ∃ C : ℝ, ∀ (φ h : ℝ → ℂ) (A : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
  (∀ y : ℝ, 1 ≤ |y| → φ y = y ^ (k - 1) * h y⁻¹) → (∀ j ≤ k + 2, ∀ x : ℝ, |x| ≤ 1 → ‖iteratedDeriv j φ x‖ ≤ A ∧ ‖iteratedDeriv j h x‖ ≤ A) →
  Integrable (iteratedDeriv k φ) ∧ ∀ τ : ℝ, |τ| ≤ 1 → ‖∫ y, iteratedDeriv k φ y * exp (-(2 * Real.pi * I * τ * y))‖ ≤ C * A * |τ| ^ ((k : ℝ) - η)
def OneBlockSectionInversionForm : Prop := ∀ x : ℤ × ℂ, ∃ (K : ℕ) (A₀ : ℝ), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := 2) (pr x), ∀ B, PBk K f B → ∀ o : GL (Fin 2) ℝ, IsUnitaryGL o → ∃ h : ℝ → ℂ,
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℝ => f (wl 2 * nN (fun _ => y) * o)) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧
  (∀ y : ℝ, 1 ≤ |y| → f (wl 2 * nN (fun _ => y) * o) = y ^ (max x.1.natAbs 1 - 1) * h y⁻¹) ∧
  ∀ j ≤ max x.1.natAbs 1 + 2, ∀ y : ℝ, |y| ≤ 1 → ‖iteratedDeriv j (fun y : ℝ => f (wl 2 * nN (fun _ => y) * o)) y‖ ≤ A₀ * B ∧ ‖iteratedDeriv j h y‖ ≤ A₀ * B
def OneBlockWhittakerFourierIntegral : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ x : ℤ × ℂ, ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := 2) (pr x), ∀ (o : GL (Fin 2) ℝ) (τ : ℝˣ), IsUnitaryGL o →
  Integrable (iteratedDeriv (max x.1.natAbs 1) fun y : ℝ => f (wl 2 * nN (fun _ => y) * o)) → (2 * Real.pi * I * τ.val) ^ (max x.1.natAbs 1) * Wf μ 1 (pr x) f (dg ![τ, 1] * o) =
    ch (0, x.2 + (x.1.natAbs : ℂ) / 2) τ * mp τ.val (1 / 2) * ∫ y : ℝ, iteratedDeriv (max x.1.natAbs 1) (fun y : ℝ => f (wl 2 * nN (fun _ => y) * o)) y * exp (-(2 * Real.pi * I * τ.val * y))
def OneBlockTorusBound : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (x : ℤ × ℂ) (η : ℝ), 0 < η → TpB μ 2 (pr x) fun k => if k = 0 then x.2.re - η else x.2.re + η

end GeneralLinearForms.ArchimedeanRankinSelberg
