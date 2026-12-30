import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

section
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n l : ℕ}
def sL (k : 𝕜ˣ → ℂ) (φ : GL (Fin n) 𝕜 → ℂ) (a : 𝕜ˣ) (Ψ : Mx n 𝕜 → ℂ) : ℂ :=
  GeneralLinearIntegral μ fun x => Ψ x.val * φ x * k (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)
def sR (k : 𝕜ˣ → ℂ) (φ : GL (Fin n) 𝕜 → ℂ) (a : 𝕜ˣ) (Ψ : Mx n 𝕜 → ℂ) : ℂ :=
  GeneralLinearIntegral μ fun y => MatrixFourierTransform₂ μ Ψ y.val * φ y⁻¹ * k (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)
def dF (F : GL (Fin (1 + l)) 𝕜 → ℂ) (g : GL (Fin (1 + l)) 𝕜) (v : Fin l → Fin 1 → 𝕜) (h : GL (Fin l) 𝕜) : ℂ := F (bl 1 h * lo v * g) * mp h.val.det (1 / 2)
structure HasProductSlices (α : 𝕜 → ℂ) (ρ : (Fin 1 → Fin l → 𝕜) → ℂ) (η : (Fin l → Fin 1 → 𝕜) → ℂ) (Θ : 𝓢(Mx l 𝕜, ℂ)) (Ψ : 𝓢(Mx (1 + l) 𝕜, ℂ)) (a₀ : 𝓢(Mx 1 𝕜, ℂ)) : Prop where
  tr : ∀ τ, MatrixFourierTransform₂ μ a₀ τ = α (τ 0 0)
  le : ∀ v t h, Integrable (fun u => Ψ (cL t u v h)) (muM μ 1 l) ∧ ∫ u, Ψ (cL t u v h) ∂muM μ 1 l = η v * (∫ u, ρ u ∂muM μ 1 l) * a₀ t * Θ h
  ri : ∀ v τ h, Integrable (fun u => MatrixFourierTransform₂ μ Ψ (cR τ u v h)) (muM μ 1 l) ∧ ∫ u, MatrixFourierTransform₂ μ Ψ (cR τ u v h) ∂muM μ 1 l = η v * (∫ u, ρ u ∂muM μ 1 l) * α (τ 0 0) * MatrixFourierTransform₂ μ Θ h
end

def WeakEquationRightTranslate : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (kL kR : 𝕜ˣ → ℂ) (w : H → ℂ) (x₀ : GL (Fin n) 𝕜),
  FEk μ j kL kR w → FEk μ j kL kR fun g => w (g * j x₀)
def ExistsDescentSchwartzFunction : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (l : ℕ) (α : 𝕜 → ℂ) (ρ : (Fin 1 → Fin l → 𝕜) → ℂ) (η : (Fin l → Fin 1 → 𝕜) → ℂ) (Θ : 𝓢(Mx l 𝕜, ℂ)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α → HasCompactSupport α → 0 ∉ tsupport α → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ → HasCompactSupport ρ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η → HasCompactSupport η →
  ∃ Ξ : 𝓢(Mx (1 + l) 𝕜, ℂ), ∀ τ u v h, Ξ (cR τ u v h) = α (τ 0 0) * ρ u * η v * Θ h
def ExistsDescentTestFunction : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (l : ℕ) (α : 𝕜 → ℂ) (ρ : (Fin 1 → Fin l → 𝕜) → ℂ) (η : (Fin l → Fin 1 → 𝕜) → ℂ) (Θ : 𝓢(Mx l 𝕜, ℂ)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α → HasCompactSupport α → 0 ∉ tsupport α → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ → HasCompactSupport ρ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η → HasCompactSupport η → ∃ Ψ a₀, HasProductSlices μ α ρ η Θ Ψ a₀
def DescentLeftSideIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (l : ℕ) (x : CharacterEntry) (i : ℤ) (kL kR : 𝕜ˣ → ℂ) (F : GL (Fin (1 + l)) 𝕜 → ℂ), IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  LG (MonoidHom.id _) F → (∀ u g, F (hi u * g) = F g) → (∀ (t : GL (Fin 1) 𝕜) g, F (bl t 1 * g) = ch x (dt t) * mp t.val.det ((l : ℂ) / 2) * F g) →
  ∀ (α : 𝕜 → ℂ) (ρ : (Fin 1 → Fin l → 𝕜) → ℂ) (η : (Fin l → Fin 1 → 𝕜) → ℂ) (Θ : 𝓢(Mx l 𝕜, ℂ)) Ψ a₀, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α → HasCompactSupport α → 0 ∉ tsupport α → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η → HasCompactSupport η → HasProductSlices μ α ρ η Θ Ψ a₀ → ∀ (a : 𝕜ˣ) g,
  sL μ (cvU μ (fun t => leftFactorKernel (i + x.1) t / ch x t) kL) (fun y => F (y * g)) a Ψ = (∫ u, ρ u ∂muM μ 1 l) * ∫ v, η v * UnitsIntegral μ (fun τ => α τ.val * md τ.val / ch x τ *
    sL μ (cvU μ kL fun t => rightFactorKernel (i + x.1) t / ch x t) (dF F g v) (a / τ) Θ) ∂muM μ l 1
def DescentRightSideIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (l : ℕ) (x : CharacterEntry) (i : ℤ) (kL kR : 𝕜ˣ → ℂ) (F : GL (Fin (1 + l)) 𝕜 → ℂ), IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  LG (MonoidHom.id _) F → (∀ u g, F (hi u * g) = F g) → (∀ (t : GL (Fin 1) 𝕜) g, F (bl t 1 * g) = ch x (dt t) * mp t.val.det ((l : ℂ) / 2) * F g) →
  ∀ (α : 𝕜 → ℂ) (ρ : (Fin 1 → Fin l → 𝕜) → ℂ) (η : (Fin l → Fin 1 → 𝕜) → ℂ) (Θ : 𝓢(Mx l 𝕜, ℂ)) Ψ a₀, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α → HasCompactSupport α → 0 ∉ tsupport α → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η → HasCompactSupport η → HasProductSlices μ α ρ η Θ Ψ a₀ → ∀ (a : 𝕜ˣ) g,
  sR μ (cvU μ (fun t => leftFactorKernel (i + x.1) t / ch x t) kR) (fun y => F (y * g)) a Ψ = (∫ u, ρ u ∂muM μ 1 l) * ∫ v, η v * UnitsIntegral μ (fun τ => α τ.val * md τ.val / ch x τ *
    sR μ (cvU μ kR fun t => leftFactorKernel (i + x.1) t / ch x t) (dF F g v) (a / τ) Θ) ∂muM μ l 1
def DescentSidesContinuous : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (l : ℕ) (k : 𝕜ˣ → ℂ) (F : GL (Fin (1 + l)) 𝕜 → ℂ) g (Θ : 𝓢(Mx l 𝕜, ℂ)), IsRapidDecayAtZeroAndInfinity k → LG (MonoidHom.id _) F →
  Continuous (fun p : (Fin l → Fin 1 → 𝕜) × 𝕜ˣ => sL μ k (dF F g p.1) p.2 Θ) ∧ Continuous fun p : (Fin l → Fin 1 → 𝕜) × 𝕜ˣ => sR μ k (dF F g p.1) p.2 Θ

end GeneralLinearForms.ArchimedeanRankinSelberg
