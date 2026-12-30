import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemovalDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries

def FirstRowRamifiedCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (χ₀ : (v.adicCompletion k)ˣ → ℂ) (t : v.adicCompletion k) (R : ℝ), t ≠ 0 → 0 < R →
  (∀ x y, χ₀ (x * y) = χ₀ x * χ₀ y) → (∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ‖x.val‖ = 1 → χ₀ x = 1) → ∀ f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ, HasLevelAlong v (MonoidHom.id _) t f →
    (∀ (x : Blk (m + 1) 1 → v.adicCompletion k) τ g, f (uni x * blockScalarDiagonal 1 τ * g) = χ₀ τ * ((‖τ.val‖ ^ ((m : ℝ) / 2) : ℝ) : ℂ) * f g) →
    ∀ e : ℤ, ∫ p, FirstRowUnfoldedIntegrand v m R f e p ∂(μ.prod (muM μ m m)) = ∑ᶠ e₁ : ℤ, (((q v ^ (-(e₁ : ℝ) * m / 2) : ℝ) : ℂ) *
        (if q v ^ (-e₁) ≤ R then ∫ x in {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)}, psi (ev v x) * e0 v χ₀ x ∂μ else 0)) *
      (((q v ^ (-((e - e₁ : ℤ) : ℝ) / 2) : ℝ) : ℂ) * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation (e - e₁) (TruncatedTraceCharacter₂ v m R)) (NormalizedBlockRestriction v (Nat.add_comm 1 m) f 1) 1)
def GaussSumSingleShell : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (ξ : CharactersOfLevelTrivialAt v ϖ t), IsUniformiserAndLevel v ϖ t → ξ ≠ 1 → ∃ (d : ℤ) (γ : ℂ), γ ≠ 0 ∧
  ∀ e : ℤ, ∫ x in {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e)}, psi (ev v x) * e0 v (fun u => cx v ξ.1 u) x ∂μ = if e = d then γ else 0
def RamifiedFirstRowMonomialFactor : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (ξ : CharactersOfLevelTrivialAt v ϖ t) (m : ℕ) (z : ℂ) (t' : v.adicCompletion k), IsUniformiserAndLevel v ϖ t → ξ ≠ 1 → z ≠ 0 → t' ≠ 0 → ‖t'‖ < 1 →
  ∀ᶠ R : ℝ in atTop, ∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧ ∀ f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ, HasLevelAlong v (MonoidHom.id _) t' f →
    (∀ (x : Blk (m + 1) 1 → v.adicCompletion k) τ g, f (uni x * blockScalarDiagonal 1 τ * g) = cx v ξ.1 τ * chU v [z] 0 τ * ((‖τ.val‖ ^ ((m : ℝ) / 2) : ℝ) : ℂ) * f g) →
    sr v μ R f 1 = HahnSeries.single a C * sr v μ R (NormalizedBlockRestriction v (Nat.add_comm 1 m) f 1) 1
def FirstRowFactorAnyCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (x : CharactersOfLevelTrivialAt v ϖ t × ℂ) (m : ℕ) (t' : v.adicCompletion k), IsUniformiserAndLevel v ϖ t → x.2 ≠ 0 → t' ≠ 0 → ‖t'‖ < 1 →
  ∀ᶠ R : ℝ in atTop, ∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧ ∀ f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ, HasLevelAlong v (MonoidHom.id _) t' f →
    (∀ (r : Blk (m + 1) 1 → v.adicCompletion k) τ g, f (uni r * blockScalarDiagonal 1 τ * g) = cx v x.1.1 τ * chU v [x.2] 0 τ * ((‖τ.val‖ ^ ((m : ℝ) / 2) : ℝ) : ℂ) * f g) →
    sr v μ R f 1 = HahnSeries.single a C * characterInvGammaFactor v 1 x * sr v μ R (NormalizedBlockRestriction v (Nat.add_comm 1 m) f 1) 1

end GeneralLinearForms.GammaMultiplicativity
