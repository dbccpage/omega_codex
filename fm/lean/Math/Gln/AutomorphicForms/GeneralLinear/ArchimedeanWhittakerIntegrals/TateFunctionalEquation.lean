import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

section
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def F1 (Φ : 𝕜 → ℂ) (y : 𝕜) : ℂ := ∫ x, Φ x * ek (x * y) ∂μ
def Z1 (Φ : 𝕜 → ℂ) (x : CharacterEntry) : ℂ := UnitsIntegral μ fun t => Φ t.val * ch x t
end
def gau {𝕜 : Type} [RCLike 𝕜] (i : ℤ) (t : 𝕜) : ℂ := (if 0 ≤ i then conj (cc t) else cc t) ^ wt 𝕜 i * Real.exp (-Real.pi * dd 𝕜 * ‖t‖ ^ 2)

def St_f1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ Φ : 𝓢(𝕜, ℂ), ∃ Φ' : 𝓢(𝕜, ℂ),
  (∀ y, Φ' y = F1 μ Φ y) ∧ ∀ x, F1 μ Φ' x = Φ (-x)
def St_z1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ Φ : 𝓢(𝕜, ℂ),
  (∀ x : CharacterEntry, 0 < x.2.re → IUc μ fun t => Φ t.val * ch x t) ∧ ∀ a b : ℝ, 0 < a → ∃ C : ℝ, ∀ x : CharacterEntry, a ≤ x.2.re → x.2.re ≤ b →
    ‖Z1 μ Φ x‖ ≤ C
def TateIntegralSymmetry : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (Φ Φ' : 𝓢(𝕜, ℂ)) (v : 𝕜), v ≠ 0 →
  ∫ u, Φ (u * v) * F1 μ Φ' u ∂μ = ∫ u, Φ' (u * v) * F1 μ Φ u ∂μ
def St_t2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (Φ Φ' : 𝓢(𝕜, ℂ)) (x : CharacterEntry), 0 < x.2.re → x.2.re < 1 →
  Z1 μ Φ x * Z1 μ (F1 μ Φ') (-x.1, 1 - x.2) = Z1 μ (F1 μ Φ) (-x.1, 1 - x.2) * Z1 μ Φ' x
def GaussianIsSchwartz : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (i : ℤ), ∃ Φ : 𝓢(𝕜, ℂ), ∀ t, Φ t = gau i t
def WeightedGaussianFourier : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (i : ℤ) (y : 𝕜),
  F1 μ (gau i) y = I ^ wt 𝕜 i * gau (-i) y
def GaussianTateIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∃ c : ℂ, c ≠ 0 ∧ ∀ (i : ℤ) (s : ℂ), 0 < s.re →
  Z1 μ (gau i) (i, s) * iL 𝕜 (i, s) = c
def St_t1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (Φ : 𝓢(𝕜, ℂ)) (x : CharacterEntry), 0 < x.2.re → x.2.re < 1 →
  Z1 μ Φ x * iL 𝕜 x = Z1 μ (F1 μ Φ) (-x.1, 1 - x.2) * iR 𝕜 x
def St_tw : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (i : ℤ) (a : 𝕜ˣ) (Φ : 𝓢(𝕜, ℂ)),
  UnitsIntegral μ (fun t => Φ t.val * leftFactorKernel i (a * t)) = UnitsIntegral μ fun t => F1 μ Φ t.val * rightFactorKernel i (a / t) * md t.val
def TateWeakFunctionalEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ i : ℤ,
  FEk μ (MonoidHom.id (GL (Fin 1) 𝕜)) (leftFactorKernel i) (rightFactorKernel i) fun _ => 1
def MatrixSchwartzFourierInversion : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (Ψ : 𝓢(Mx n 𝕜, ℂ)), ∃ Ψ' : 𝓢(Mx n 𝕜, ℂ),
  (∀ y, Ψ' y = MatrixFourierTransform₂ μ Ψ y) ∧ ∀ x, MatrixFourierTransform₂ μ Ψ' x = Ψ (-x)
def ModerateGrowthTranslateBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ), LG j w → ∃ r : ℕ, ∀ g, ∃ B, ∀ x : GL (Fin n) 𝕜,
  ‖w (g * j x)‖ ≤ B * ((1 + ‖(fun a b => x.val a b : Mx n 𝕜)‖) * (1 + (md (dt x).val)⁻¹)) ^ r
def St_gi : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (H : Type) [Group H]
  (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ), LG j w → ∀ (ρ : ℝ) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : H), ∃ σ : ℝ, 0 < σ ∧
    IGc μ (fun x => Ψ x.val * w (g * j x) * (md (dt x).val ^ (σ + ρ) : ℝ)) ∧ IGc μ (fun x => Ψ x.val * w (g * j x⁻¹) * (md (dt x).val ^ (σ + ρ) : ℝ)) ∧
    ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IGc μ (fun x => Ψ x.val * w (g * j x) * k (dt x) * (md (dt x).val ^ ρ : ℝ)) ∧
      IGc μ fun x => Ψ x.val * w (g * j x⁻¹) * k (dt x)⁻¹ * (md (dt x).val ^ ρ : ℝ)
def WeakEquationConvolution : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (H : Type) [Group H]
  (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (k kL kR : 𝕜ˣ → ℂ), LG j w → IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR → FEk μ j kL kR w → FEk μ j (cvU μ k kL) (cvU μ k kR) w

end GeneralLinearForms.ArchimedeanWhittakerIntegrals
