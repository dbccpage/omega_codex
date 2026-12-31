import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootConstantBol
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanWhittakerIntegrals
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsJointlySmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → GL (Fin n) 𝕜 → ℂ) : Prop := ∃ Φ : E × Mx n 𝕜 → ℂ,
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ {p | (of p.2).det ≠ 0} ∧ ∀ e (h : GL (Fin n) 𝕜), f e h = Φ (e, h.val)
def jn (x : Fin n → 𝕜) (y : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) (p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}) : 𝕜 :=
  Fin.cases (motive := fun _ => 𝕜) (Fin.cases (motive := fun _ => 𝕜) 0 x p.1.2)
    (fun a => Fin.cases (motive := fun _ => 𝕜) 0 (fun b => if h : a < b then y ⟨(a, b), h⟩ else 0) p.1.2) p.1.1

def LongestWeylUnipotentFactorisation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (x : Fin n → 𝕜) (y : {p : Fin n × Fin n // p.1 < p.2} → 𝕜), wl (n + 1) * nN (jn x y) = up (Nat.le_succ n) (wl n * nN y) * sg (n + 1) * ur x
def CellSectionSmoothFamily : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Φ : E × (Fin n → 𝕜) → GL (Fin n) 𝕜 → ℂ), IsJointlySmooth Φ → (∀ e, Φ e ∈ NormalisedPrincipalSeries L) →
  (∃ K, IsCompact K ∧ ∀ e ∉ K, Φ e = 0) → IsJointlySmooth (fun (e : E) g => TT L (Φ (e, cx g)) (fun _ => 1) g) ∧ (∀ e : E, (fun g => TT L (Φ (e, cx g)) (fun _ => 1) g) ∈ NormalisedPrincipalSeries (n := n + 1) L) ∧
    (∃ K : Set E, IsCompact K ∧ ∀ e ∉ K, (fun g => TT L (Φ (e, cx g)) (fun _ => 1) g) = 0) ∧ ∀ (e : E) x, res (fun g => TT L (Φ (e, cx g)) (fun _ => 1) g) x = Φ (e, x)
def BigCellBumpExtension : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : E × ({p : Fin n × Fin n // p.1 < p.2} → 𝕜) → ℂ), IsSmoothCompactlySupported φ →
  ∃ f : E → GL (Fin n) 𝕜 → ℂ, IsJointlySmooth f ∧ (∀ e, f e ∈ NormalisedPrincipalSeries L) ∧ (∃ K, IsCompact K ∧ ∀ e ∉ K, f e = 0) ∧ ∀ e x, f e (wl n * nN x) = φ (e, x)
def St_big1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (φ : ({p : Fin n × Fin n // p.1 < p.2} → 𝕜) → ℂ), IsSmoothCompactlySupported φ → ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ x, f (wl n * nN x) = φ x
def SignedSimpleRootBruhat : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (p q : Fin n) (y : 𝕜ˣ), p.val + 1 = q.val → ∃ (y₁ : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ), Uni y₁ ∧ (∀ i, i ≠ p → i ≠ q → t i = 1) ∧ t p = -y⁻¹ ∧ t q = y ∧
  transpositionMatrix₂ p q * ex (single p q y.val) * wl n = y₁ * dg t * wl n * ex (single (Fin.rev q) (Fin.rev p) (y⁻¹).val)
def OneVariableTateIntegralFormula : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜) (i : ℤ), IsSelfDualMeasure μ → c ≠ 0 → ∃ (e : 𝕜ˣ) (ε : ℂ), ε ≠ 0 ∧ ∀ (z : ℂ) (β : 𝕜 → ℂ), 0 < z.re → z.re < 1 / dd 𝕜 → IsSmoothCompactlySupported β →
  Integrable (fun τ => Z1 μ (fun t => deriv (fun r : ℝ => β (t + τ + (r : 𝕜) * star c)) 0) (i, z)) μ ∧
  iL 𝕜 (i, z) * ∫ τ, Z1 μ (fun t => deriv (fun r : ℝ => β (t + τ + (r : 𝕜) * star c)) 0) (i, z) * ek (-(c * τ)) ∂μ =
    ε * ch (-i, 1 - z) e * iR 𝕜 (i, z) * ∫ τ, deriv (fun r : ℝ => β (τ + (r : 𝕜) * star c)) 0 * ek (-(c * τ)) ∂μ
def ExistsBumpNonzeroIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜), μ.IsAddHaarMeasure → c ≠ 0 → ∃ β : 𝕜 → ℂ, IsSmoothCompactlySupported β ∧ ∫ τ, β τ ∂μ ≠ 0 ∧ ∫ τ, β τ * ek (-(c * τ)) ∂μ ≠ 0 ∧
  IsSmoothCompactlySupported (fun τ => deriv (fun r : ℝ => β (τ + (r : 𝕜) * star c)) 0) ∧ ∫ τ, deriv (fun r : ℝ => β (τ + (r : 𝕜) * star c)) 0 * ek (-(c * τ)) ∂μ ≠ 0
def St_Dct : Prop := ∀ (μ : Measure ℂ) (n : ℕ) (c : ℂ) (p q : Fin n) (k : ℕ) (L : List CharacterEntry) ℓ (a : ℂ), IsSelfDualMeasure μ → c ≠ 0 → p.val + 1 = q.val → 0 < k → rB ℂ (L.getD q 0) - rB ℂ (L.getD p 0) = k → IsLam (n := n) μ c (lam μ c) → IsIteratedDerivativeAtOne p q k ℓ →
  (∀ f ∈ NormalisedPrincipalSeries L, lam μ c (adL n p q k L) (functionalRightTranslate ℓ f) = a * lam μ c L f) → a ≠ 0

end GeneralLinearForms.JacquetFunctionals
