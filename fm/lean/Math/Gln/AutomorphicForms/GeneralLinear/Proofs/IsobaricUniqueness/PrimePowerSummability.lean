import Gln.AutomorphicForms.GeneralLinear.Proofs.IsobaricUniqueness.MaximalExponentMatching

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric Topology
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness

variable {k : Type} [Field k] [NumberField k]

theorem q_pow_rpow_neg_le_geometric (hq : NumberFieldPlaces.St_q1) (v : Pl k) (j : ℕ) (hj : 2 ≤ j) (x : ℝ) (hx : 0 < x) :
    (q v ^ j) ^ (-x) ≤ q v ^ (-(3 / 2 * x)) * ((2 : ℝ) ^ (-(x / 4))) ^ j := by
  have hq2 : (2 : ℝ) ≤ q v := (hq k).1 v
  have hq0 : 0 ≤ q v := by linarith
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rw [← Real.rpow_natCast_mul hq0, show (j : ℝ) * -x = -(3 / 4 * x * j) + -(x / 4 * j) by ring,
    Real.rpow_add (by linarith), ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply mul_le_mul
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  · rw [show -(x / 4) * (j : ℝ) = -(x / 4 * j) by ring]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hq2 (by nlinarith)
  · positivity
  · positivity

theorem summable_higher_prime_powers (hq : NumberFieldPlaces.St_q1) (hq2 : NumberFieldPlaces.St_q2) (S : Finset (Pl k)) (f : PlaceExponentPair k → ℂ)
    (hf : ∀ p : PlaceExponentPair k, p.1 ∉ S → ‖f p‖ ≤ 2 ∧ ((p.2 : ℕ) = 1 → f p = 0)) (x : ℝ) (hx : 9 / 10 < x) :
    Summable fun p : PlaceExponentPair k => ‖lw S f p‖ * Qp p ^ (-x) := by
  have hlog : ∀ v : Pl k, 0 ≤ Real.log (q v) := fun v => Real.log_nonneg (by linarith [(hq k).1 v])
  have hq0 : ∀ v : Pl k, 0 < q v := fun v => by linarith [(hq k).1 v]
  let A : Pl k → ℝ := fun v => 2 * Real.log (q v) * q v ^ (-(3 / 2 * x))
  let r : ℝ := (2 : ℝ) ^ (-(x / 4))
  have hA0 : 0 ≤ A := fun v => by
    have := hlog v; have := Real.rpow_nonneg (hq0 v).le (-(3 / 2 * x)); positivity
  have hA : Summable A := by
    have hs := (hq2 k (3 / 2 * x - 1 / 4) (by linarith)).mul_left 8
    refine Summable.of_nonneg_of_le hA0 (fun v => ?_) hs
    have hl := Real.log_le_rpow_div (hq0 v).le (by norm_num : (0 : ℝ) < 1 / 4)
    have e : q v ^ (-(3 / 2 * x - 1 / 4)) = q v ^ ((1 : ℝ) / 4) * q v ^ (-(3 / 2 * x)) := by
      rw [← Real.rpow_add (hq0 v)]; congr 1; ring
    show 2 * Real.log (q v) * q v ^ (-(3 / 2 * x)) ≤ 8 * q v ^ (-(3 / 2 * x - 1 / 4))
    rw [e]
    have := Real.rpow_nonneg (hq0 v).le (-(3 / 2 * x))
    nlinarith
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hB : Summable fun j : ℕ+ => r ^ (j : ℕ) := (summable_geometric_of_lt_one hr0 hr1).subtype _
  refine Summable.of_nonneg_of_le
    (fun p => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith [GeneralLinearForms.Proofs₂.IsobaricSumUniqueness.one_lt_placeNorm₄ hq p]) _)) (fun p => ?_)
    (hA.mul_of_nonneg hB hA0 (fun j => pow_nonneg hr0 _))
  obtain ⟨v, j⟩ := p
  have hAB : 0 ≤ A v * r ^ (j : ℕ) := mul_nonneg (hA0 v) (pow_nonneg hr0 _)
  by_cases hv : v ∈ S
  · simp [lw, hv, hAB]
  · obtain ⟨h2, h1⟩ := hf (v, j) hv
    simp only [lw, if_neg hv]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlog v)]
    by_cases hj1 : (j : ℕ) = 1
    · rw [h1 hj1]; simpa using hAB
    · have hj2 : 2 ≤ (j : ℕ) := by have := j.pos; omega
      have hb := q_pow_rpow_neg_le_geometric hq v j hj2 x (by linarith)
      have hQ : Qp (v, j) ^ (-x) = (q v ^ (j : ℕ)) ^ (-x) := rfl
      rw [hQ]
      have hnn : 0 ≤ (q v ^ (j : ℕ)) ^ (-x) := Real.rpow_nonneg (pow_nonneg (hq0 v).le _) _
      calc ‖f (v, j)‖ * Real.log (q v) * (q v ^ (j : ℕ)) ^ (-x)
          ≤ 2 * Real.log (q v) * (q v ^ (-(3 / 2 * x)) * r ^ (j : ℕ)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right h2 (hlog v)) hb hnn
            have := hlog v; positivity
        _ = A v * r ^ (j : ℕ) := by simp only [A]; ring

end GeneralLinearForms.Proofs₂.IsobaricSplitting
