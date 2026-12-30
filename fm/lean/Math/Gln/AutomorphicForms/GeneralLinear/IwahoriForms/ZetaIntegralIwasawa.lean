import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ElementarySymmetricMultisets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

def dE {k : Type} [Field k] [NumberField k] (v : Pl k) (z s : ℂ) (x : v.adicCompletion k) : ℂ := if x = 0 then 0 else z ^ ((-Real.log ‖x‖ / Real.log (q v) : ℝ) : ℂ) * exp ((s - 1) * Real.log ‖x‖)
def LevelFunctionExtensionMeasurable : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : v.adicCompletion k) (f : GL (Fin n) (v.adicCompletion k) → ℂ), t ≠ 0 → HasLevelAlong v (MonoidHom.id _) t f → Continuous f ∧ Measurable (ex0 f)
def St_pS : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : GL (Fin n) (v.adicCompletion k) → ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (s : ℂ),
  Integrable (fun x => ex0 f x * Ψ x * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)) (muM μ n n) →
  HasSum (fun e : ℤ => exp (-(s - (n + 1) / 2) * e * Real.log (q v)) * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e Ψ) f 1) (∫ x, ex0 f x * Ψ x * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖) ∂muM μ n n)
def MatrixIntegrationIwasawa : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ν, IsHaarProbabilityOn (KO v n) ν → ∃ c : ℝ, 0 < c ∧ ∀ H : Mx n (v.adicCompletion k) → ℂ, Measurable H →
  Integrable (fun x : (Tri n → v.adicCompletion k) × GL (Fin n) (v.adicCompletion k) => H (of.symm (tri x.1 * x.2.val)) * ((∏ i : Fin n, ‖x.1 (dgT i)‖ ^ i.val : ℝ) : ℂ)) ((Measure.pi fun _ => μ).prod ν) →
  Integrable H (muM μ n n) ∧ (c : ℂ) * ∫ x, H x ∂muM μ n n = ∫ x : (Tri n → v.adicCompletion k) × GL (Fin n) (v.adicCompletion k), H (of.symm (tri x.1 * x.2.val)) * ((∏ i : Fin n, ‖x.1 (dgT i)‖ ^ i.val : ℝ) : ℂ) ∂((Measure.pi fun _ => μ).prod ν)
def CharacterIntegralOverBall : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] χ ρ (R : ℝ) (u : v.adicCompletion k), Chr χ ρ →
  Integrable (fun x => if ‖x‖ ≤ R then χ (x * u) else 0) μ ∧ ∫ x, (if ‖x‖ ≤ R then χ (x * u) else 0) ∂μ = if ∀ x, ‖x‖ ≤ R → χ (x * u) = 1 then (μ.real (Metric.closedBall 0 R) : ℂ) else 0
def TateIntegralOverLargeBall : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] χ ρ, Chr χ ρ → ∃ (d : ℤ) (c₀ R₀ : ℝ), 0 < c₀ ∧ ∀ (z s : ℂ) (R : ℝ) (u : v.adicCompletion k), z ≠ 0 → ‖z * qs v s‖ < 1 → R₀ ≤ R →
  Integrable (fun x => if ‖x‖ ≤ R then χ (x * u) * dE v z s x else 0) μ ∧ (‖u‖ = 1 → ∫ x, (if ‖x‖ ≤ R then χ (x * u) * dE v z s x else 0) ∂μ = c₀ * (z * qs v s) ^ d * (1 - (q v * z * qs v s)⁻¹) / (1 - z * qs v s))

end GeneralLinearForms.IwahoriForms
