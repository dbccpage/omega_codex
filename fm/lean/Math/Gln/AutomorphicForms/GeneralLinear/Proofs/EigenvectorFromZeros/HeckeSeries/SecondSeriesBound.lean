import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.TermBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem expKey (qq l d : ℝ) (hq : 0 < qq) (ν N j : ℕ) :
    Real.exp (((ν + N : ℕ) : ℝ) * (l + d - j * Real.log qq)) =
      Real.exp (ν * l) * Real.exp (N * l) * Real.exp (((ν + N : ℕ) : ℝ) * d) * ((qq ^ (ν + N))⁻¹) ^ j := by
  have e : qq ^ (ν + N) = Real.exp (((ν + N : ℕ) : ℝ) * Real.log qq) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
  rw [e, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring

def tm (X : Dat k m) (j : ℕ) (g : G k (m + 1)) : ℂ := X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (g * uh (tt X))

theorem unif (K : AdelicBasicFacts) (X : Dat k m) (hB : X.Bas) (hD : X.Dec) (C0 : ℝ) (hP : HeckeTermTranslateProperty X C0) (g₀ : G k (m + 1)) (hg : Ofs X.S g₀)
    (ν : ℕ) (b : ℝ) : ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ (j : ℕ) (y : GL (Fin (m + 1)) (EE k)) (h : G k m), lnd h ≤ b →
      ‖tm X j (uh h * (jE y * g₀))‖ ≤ (1 / 2) ^ j * (C * nm y ^ r * Real.exp (ν * lnd h)) := by
  have hC0 : 0 ≤ C0 := by
    obtain ⟨μ, -, h2, -⟩ := hP 1
    rw [pow_one] at h2
    exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) h2
  have hq2 : 2 ≤ q X.v := (K.q1 k).1 X.v
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (‖X.α‖⁻¹ * C0))
  have hA : 0 ≤ ‖X.α‖⁻¹ * C0 := by positivity
  have hw : (N : ℝ) ≤ q X.v ^ (ν + N) := by
    have h1 : ((ν + N : ℕ) : ℝ) ≤ 2 ^ (ν + N) := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2 : ℝ) ^ (ν + N) ≤ q X.v ^ (ν + N) := pow_le_pow_left₀ (by norm_num) hq2 _
    have h3 : (N : ℝ) ≤ ((ν + N : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
    linarith
  have hpos : 0 < q X.v ^ (ν + N) := by positivity
  have hρ : ‖X.α‖⁻¹ * C0 * (q X.v ^ (ν + N))⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  obtain ⟨C, r, hC, h⟩ := term K X hB hD C0 hP g₀ hg (ν + N) b
  refine ⟨C * Real.exp (((ν + N : ℕ) : ℝ) * lnd (tt X)) * Real.exp (N * b), r, by positivity, fun j y h' hh => ?_⟩
  have h1 := h j y h' hh
  rw [expKey _ _ _ (by linarith) ν N j] at h1
  have hn := nm0 y
  rw [tm, norm_mul, norm_pow, norm_inv]
  have he : Real.exp (N * lnd h') ≤ Real.exp (N * b) := Real.exp_le_exp.2 (by gcongr)
  calc ‖X.α‖⁻¹ ^ j * ‖hp (ep' X.v X.ϖ) m j X.Φ (uh h' * (jE y * g₀) * uh (tt X))‖
      ≤ ‖X.α‖⁻¹ ^ j * (C0 ^ j * (C * nm y ^ r * (Real.exp (ν * lnd h') * Real.exp (N * lnd h') *
          Real.exp (((ν + N : ℕ) : ℝ) * lnd (tt X)) * ((q X.v ^ (ν + N))⁻¹) ^ j))) := by gcongr
    _ = (‖X.α‖⁻¹ * C0 * (q X.v ^ (ν + N))⁻¹) ^ j * (C * nm y ^ r * (Real.exp (ν * lnd h') * Real.exp (N * lnd h') *
          Real.exp (((ν + N : ℕ) : ℝ) * lnd (tt X)))) := by rw [mul_pow, mul_pow]; ring
    _ ≤ (1 / 2) ^ j * (C * nm y ^ r * (Real.exp (ν * lnd h') * Real.exp (N * b) *
          Real.exp (((ν + N : ℕ) : ℝ) * lnd (tt X)))) := by gcongr
    _ = _ := by ring

theorem series_eq_mul_tsum_term (X : Dat k m) (g : G k (m + 1)) : X.B g = ((-X.α) ^ m)⁻¹ * √(q X.v) ^ m * ∑' j : ℕ, tm X j g := rfl

theorem part2 (K : AdelicBasicFacts) (X : Dat k m) (hB : X.Bas) (hD : X.Dec) (C0 : ℝ) (hP : HeckeTermTranslateProperty X C0) (g₀ : G k (m + 1)) (hg : Ofs X.S g₀)
    (ν : ℕ) (b : ℝ) : ∃ (C : ℝ) (r : ℕ), ∀ (y : GL (Fin (m + 1)) (EE k)) (h : G k m), lnd h ≤ b →
      ‖X.B (uh h * (jE y * g₀))‖ ≤ C * nm y ^ r * Real.exp (ν * lnd h) := by
  obtain ⟨C, r, -, h⟩ := unif K X hB hD C0 hP g₀ hg ν b
  refine ⟨‖((-X.α) ^ m)⁻¹ * (√(q X.v) : ℂ) ^ m‖ * 2 * C, r, fun y h' hh => ?_⟩
  rw [series_eq_mul_tsum_term, norm_mul]
  have h2 := tsum_of_norm_bounded (hasSum_geometric_two.mul_right (C * nm y ^ r * Real.exp (ν * lnd h'))) (fun j => h j y h' hh)
  calc _ ≤ ‖((-X.α) ^ m)⁻¹ * (√(q X.v) : ℂ) ^ m‖ * (2 * (C * nm y ^ r * Real.exp (ν * lnd h'))) := by gcongr
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence
