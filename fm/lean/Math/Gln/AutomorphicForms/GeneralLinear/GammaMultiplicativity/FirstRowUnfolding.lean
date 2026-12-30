import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ExponentRemoval

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms

def FirstRowUnfoldedIntegrand {k : Type} [Field k] [NumberField k] (v : Pl k) (m : ℕ) (R : ℝ) (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (e : ℤ)
    (p : v.adicCompletion k × Mx m (v.adicCompletion k)) : ℂ :=
  if Valued.v (p.1 * (of p.2).det) = WithZero.exp (-e) then
    (if ‖p.1‖ ≤ R then psi (ev v p.1) else 0) * TruncatedTraceCharacter₂ v m R p.2 * (‖(of p.2).det‖ : ℂ) *
      (if h : p.1 ≠ 0 ∧ IsUnit (of p.2) then f (blockScalarDiagonal 1 (Units.mk0 p.1 h.1) * lo (Nat.add_comm 1 m) h.2.unit) else 0)
  else 0

def FirstRowOperatorAsIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (t : v.adicCompletion k), t ≠ 0 → ‖t‖ < 1 →
  ∀ᶠ R : ℝ in atTop, ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ, HasLevelAlong v (MonoidHom.id _) t f →
    (∀ (x : Blk (m + 1) 1 → v.adicCompletion k) (τ : (v.adicCompletion k)ˣ) g, ‖τ.val‖ = 1 → f (uni x * blockScalarDiagonal 1 τ * g) = f g) →
    ∀ e : ℤ, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (m + 1) R)) f 1 = c₁ * ∫ p, FirstRowUnfoldedIntegrand v m R f e p ∂(μ.prod (muM μ m m))

def FirstRowIntegralShellSum : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (z : ℂ) (t : v.adicCompletion k) (R : ℝ), z ≠ 0 → t ≠ 0 → 0 < R →
  ∀ f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ, HasLevelAlong v (MonoidHom.id _) t f →
    (∀ (x : Blk (m + 1) 1 → v.adicCompletion k) τ g, f (uni x * blockScalarDiagonal 1 τ * g) = chU v [z] 0 τ * ((‖τ.val‖ ^ ((m : ℝ) / 2) : ℝ) : ℂ) * f g) →
    ∀ e : ℤ, ∫ p, FirstRowUnfoldedIntegrand v m R f e p ∂(μ.prod (muM μ m m)) = ∑ᶠ e₁ : ℤ, (z ^ e₁ * ((q v ^ (-(e₁ : ℝ) * m / 2) : ℝ) : ℂ) *
        (if q v ^ (-e₁) ≤ R then ∫ x in {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)}, psi (ev v x) ∂μ else 0)) *
      (((q v ^ (-((e - e₁ : ℤ) : ℝ) / 2) : ℝ) : ℂ) * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation (e - e₁) (TruncatedTraceCharacter₂ v m R)) (NormalizedBlockRestriction v (Nat.add_comm 1 m) f 1) 1)

def CauchyProductTateSeries : Prop := ∀ (q : ℝ) (z κ : ℂ) (d : ℤ) (B T : ℤ → ℂ), 1 < q → z ≠ 0 → (∃ e₀ : ℤ, ∀ e < e₀, B e = 0) →
  (∀ e, T e = κ * ∑ᶠ e₁ : ℤ, z ^ e₁ * (if d ≤ e₁ then 1 - (q : ℂ)⁻¹ else if e₁ + 1 = d then -(q : ℂ)⁻¹ else 0) * B (e - e₁)) →
  ls T = HahnSeries.single d (κ * z ^ d) * invGammaLaurentSeries q z * ls B

end GeneralLinearForms.GammaMultiplicativity
