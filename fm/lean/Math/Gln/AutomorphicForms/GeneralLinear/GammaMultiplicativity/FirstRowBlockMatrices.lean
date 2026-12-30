import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowRadicalInvariant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms

def bk {K : Type} {m : ℕ} (r₀ : K) (r w : Fin m → K) (x : Mx m K) : Mx (m + 1) K := Fin.cons (Fin.cons r₀ r) fun a => Fin.cons (w a) (x a)

def BlockDecompositionMeasurePreserving : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ),
  MeasurePreserving (fun p : (v.adicCompletion k × (Fin m → v.adicCompletion k)) × ((Fin m → v.adicCompletion k) × Mx m (v.adicCompletion k)) => bk p.1.1 p.1.2 p.2.1 p.2.2)
    ((μ.prod (Measure.pi fun _ => μ)).prod ((Measure.pi fun _ => μ).prod (muM μ m m))) (muM μ (m + 1) (m + 1))
def FirstRowChangeOfVariables : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (F : Mx (m + 1) (v.adicCompletion k) → ℂ),
  Integrable F (muM μ (m + 1) (m + 1)) →
  Integrable (fun p : (v.adicCompletion k × Mx m (v.adicCompletion k)) × ((Fin m → v.adicCompletion k) × (Fin m → v.adicCompletion k)) =>
      (‖(of p.1.2).det‖ : ℂ) * F (bk (p.1.1 + p.2.2 ⬝ᵥ p.2.1) p.2.2 (of p.1.2 *ᵥ p.2.1) p.1.2)) ((μ.prod (muM μ m m)).prod ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))) ∧
  ∫ x, F x ∂muM μ (m + 1) (m + 1) = ∫ p : (v.adicCompletion k × Mx m (v.adicCompletion k)) × ((Fin m → v.adicCompletion k) × (Fin m → v.adicCompletion k)),
      (‖(of p.1.2).det‖ : ℂ) * F (bk (p.1.1 + p.2.2 ⬝ᵥ p.2.1) p.2.2 (of p.1.2 *ᵥ p.2.1) p.1.2) ∂((μ.prod (muM μ m m)).prod ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)))
def CharacterIntegralTruncatedRow : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (χ : v.adicCompletion k → ℂ) (ρ : ℝ), Chr χ ρ →
  ∀ᶠ R : ℝ in atTop, ∀ (τ : v.adicCompletion k) (u : Fin m → v.adicCompletion k),
    ∫ r : Fin m → v.adicCompletion k, (if ‖τ + r ⬝ᵥ u‖ ≤ R ∧ ‖r‖ ≤ R then χ (r ⬝ᵥ u) else 0) ∂(Measure.pi fun _ => μ) =
      if (∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ) ∧ ‖τ‖ ≤ R then (((Measure.pi fun _ : Fin m => μ) {r | ‖r‖ ≤ R}).toReal : ℂ) else 0
def FirstRowIntegrandIntegrable : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (n : ℕ) (t : v.adicCompletion k) (R : ℝ) (e : ℤ)
  (f : GL (Fin n) (v.adicCompletion k) → ℂ), t ≠ 0 → 0 < R → HasLevelAlong v (MonoidHom.id _) t f → Integrable (fun x => ex0 f x * restrictToDetValuation e (TruncatedTraceCharacter₂ v n R) x) (muM μ n n)
def MeasureBetweenBallsPosFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (S : Set (Fin m → v.adicCompletion k)) (a b : ℝ), 0 < a →
  {r | ‖r‖ ≤ a} ⊆ S → S ⊆ {r | ‖r‖ ≤ b} → 0 < ((Measure.pi fun _ : Fin m => μ) S).toReal

end GeneralLinearForms.GammaMultiplicativity
