import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.PrincipalSeriesZetaIntegrals

open Filter Complex Matrix MeasureTheory SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.GodementJacquet

section
variable (𝕜 : Type) [RCLike 𝕜]
def dd : ℕ := Module.finrank ℝ 𝕜
abbrev CharacterEntry : Type := ℤ × ℂ
def wt (i : ℤ) : ℕ := if dd 𝕜 = 1 then (i % 2).toNat else i.natAbs
def iL (x : CharacterEntry) : ℂ := if dd 𝕜 = 1 then (Gammaℝ (x.2 + wt 𝕜 x.1))⁻¹ else (Gammaℂ (x.2 + (wt 𝕜 x.1 : ℂ) / 2))⁻¹
def iR (x : CharacterEntry) : ℂ := I ^ (-(wt 𝕜 x.1 : ℤ)) * iL 𝕜 (-x.1, 1 - x.2)
def GaussianGammaProductLeft (L : Multiset CharacterEntry) (s : ℂ) : ℂ := (L.map fun x => exp ((s + x.2) ^ 2) * iL 𝕜 (x.1, s + x.2)).prod
def GaussianGammaProductRight (L : Multiset CharacterEntry) (s : ℂ) : ℂ := (L.map fun x => exp ((s + x.2) ^ 2) * iR 𝕜 (x.1, s + x.2)).prod
def IsLinkedBelow (x x' : CharacterEntry) : Prop := iL 𝕜 (x - x' + (0, 1)) = 0
def rA (x : CharacterEntry) : ℂ := x.2 + ((dd 𝕜 : ℂ) - 1) * x.1 / 2
def rB (x : CharacterEntry) : ℂ := x.2 - ((dd 𝕜 : ℂ) - 1) * x.1 / 2
end
def entrySums (L L' : Multiset CharacterEntry) : Multiset CharacterEntry := (L ×ˢ L').map fun p => p.1 + p.2
def IsEntireBoundedInStrips (E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C

variable {𝕜 : Type} [RCLike 𝕜]
def md (x : 𝕜) : ℝ := ‖x‖ ^ dd 𝕜
def cc (x : 𝕜) : ℂ := (RCLike.re x : ℂ) + RCLike.im x * I
def ek (x : 𝕜) : ℂ := exp (2 * Real.pi * I * dd 𝕜 * (RCLike.re x : ℝ))
def ch (x : CharacterEntry) (t : 𝕜ˣ) : ℂ := (cc t.val / ‖t.val‖) ^ x.1 * exp (x.2 * Real.log (md t.val))
def IsRapidDecayAtZeroAndInfinity (k : 𝕜ˣ → ℂ) : Prop := Continuous k ∧ ∀ σ : ℝ, ∃ C, ∀ t, ‖k t‖ ≤ C * md t.val ^ σ
def leftFactorKernel (i : ℤ) (t : 𝕜ˣ) : ℂ := ch (i, 0) t * ∫ y : ℝ, GaussianGammaProductLeft 𝕜 {(i, 0)} (y * I) * exp (y * I * Real.log (md t.val))
def rightFactorKernel (i : ℤ) (t : 𝕜ˣ) : ℂ := ch (i, 0) t * ∫ y : ℝ, GaussianGammaProductRight 𝕜 {(i, 0)} (y * I) * exp (y * I * Real.log (md t.val))

variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def IsSelfDualMeasure : Prop := μ.IsAddHaarMeasure ∧ ∫ x : 𝕜, Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) ∂μ = 1
def UnitsIntegral (k : 𝕜ˣ → ℂ) : ℂ := ∫ t : 𝕜, (if h : t = 0 then 0 else k (Units.mk0 t h)) / md t ∂μ
def IUc (k : 𝕜ˣ → ℂ) : Prop := Integrable (fun t : 𝕜 => (if h : t = 0 then 0 else k (Units.mk0 t h)) / md t) μ
def cvU (k k' : 𝕜ˣ → ℂ) (t : 𝕜ˣ) : ℂ := UnitsIntegral μ fun u => k u * k' (t / u)
def UnitsMellinTransform (k : 𝕜ˣ → ℂ) (x : CharacterEntry) : ℂ := UnitsIntegral μ fun t => k t / ch x t
def leftListKernel (i : ℤ) (k₀ : 𝕜ˣ → ℂ) : List CharacterEntry → 𝕜ˣ → ℂ
  | [] => k₀
  | x :: L => cvU μ (fun t => leftFactorKernel (i + x.1) t / ch x t) (leftListKernel i k₀ L)
def rightListKernel (i : ℤ) (k₀ : 𝕜ˣ → ℂ) : List CharacterEntry → 𝕜ˣ → ℂ
  | [] => k₀
  | x :: L => cvU μ (fun t => rightFactorKernel (i + x.1) t / ch x t) (rightListKernel i k₀ L)

variable {n : ℕ} {H : Type} [Group H]
def GeneralLinearIntegral (F : GL (Fin n) 𝕜 → ℂ) : ℂ := ∫ x : Mx n 𝕜, ex0 F x / md (of x).det ^ n ∂muM μ n n
def IGc (F : GL (Fin n) 𝕜 → ℂ) : Prop := Integrable (fun x : Mx n 𝕜 => ex0 F x / md (of x).det ^ n) (muM μ n n)
def MatrixFourierTransform₂ (Ψ : Mx n 𝕜 → ℂ) (y : Mx n 𝕜) : ℂ := ∫ x, Ψ x * ek (of x * of y).trace ∂muM μ n n
def dt (x : GL (Fin n) 𝕜) : 𝕜ˣ := Matrix.GeneralLinearGroup.det x
def FEk (j : GL (Fin n) 𝕜 →* H) (kL kR : 𝕜ˣ → ℂ) (w : H → ℂ) : Prop := ∀ (a : 𝕜ˣ) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : H),
  GeneralLinearIntegral μ (fun x => Ψ x.val * w (g * j x) * kL (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) =
    GeneralLinearIntegral μ fun y => MatrixFourierTransform₂ μ Ψ y.val * w (g * j y⁻¹) * kR (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)

end GeneralLinearForms.ArchimedeanWhittaker
