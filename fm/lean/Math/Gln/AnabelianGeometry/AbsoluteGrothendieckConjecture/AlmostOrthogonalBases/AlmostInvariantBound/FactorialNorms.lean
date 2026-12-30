import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.FactorialNorm

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.R

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem val_fact_pow (r : ℕ) : (p - 1) * padicValNat p (p ^ r).factorial = p ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : p.Prime := Fact.out
    rw [pow_succ', padicValNat_factorial_mul, mul_add, ih]
    have h1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
    have h2 : 1 ≤ p := hp.one_le
    have h3 : 1 ≤ p * p ^ r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by positivity))
    zify [h1, h2, h3]
    ring

theorem norm_fact_pow_le (S : W4Base p Cp G) (r : ℕ) :
    ‖(((p ^ r).factorial : ℕ) : Cp)‖ ≤ expConvergenceRadius p ^ (p ^ r - 1) := by
  have hpr : p.Prime := Fact.out
  set m := (p ^ r).factorial with hmdef
  have hm0 : m ≠ 0 := Nat.factorial_ne_zero _
  set v := m.factorization p with hv
  have hsplit : p ^ v * (m / p ^ v) = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hnorm : ‖(m : Cp)‖ = (p : ℝ)⁻¹ ^ v * ‖((m / p ^ v : ℕ) : Cp)‖ := by
    conv_lhs => rw [← hsplit]
    rw [Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, S.norm_p]
  have hv' : v = padicValNat p m := by rw [hv, Nat.factorization_def m hpr]
  have hleg : (p - 1) * v = p ^ r - 1 := by rw [hv']; exact val_fact_pow r
  have hpR : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlegR : ((p : ℝ) - 1) * (v : ℝ) = ((p ^ r - 1 : ℕ) : ℝ) := by
    have h2 : (((p - 1 : ℕ) : ℝ)) * (v : ℝ) = ((p ^ r - 1 : ℕ) : ℝ) := by exact_mod_cast hleg
    rwa [Nat.cast_sub hpr.one_le, Nat.cast_one] at h2
  have hom : (p : ℝ)⁻¹ ^ v = expConvergenceRadius p ^ (p ^ r - 1) := by
    unfold expConvergenceRadius
    rw [← Real.rpow_natCast (x := (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))), ← Real.rpow_mul (by positivity),
      inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← hlegR]
    congr 1
    field_simp
  rw [hnorm, ← hom]
  calc (p : ℝ)⁻¹ ^ v * ‖((m / p ^ v : ℕ) : Cp)‖ ≤ (p : ℝ)⁻¹ ^ v * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one Cp _) (by positivity)
    _ = (p : ℝ)⁻¹ ^ v := mul_one _

theorem expSeriesOneVar_big (S : W4Base p Cp G) {b : Cp} (hb : expConvergenceRadius p < ‖b‖) :
    ∃ N : ℕ, 1 ≤ N ∧ 1 < ‖b ^ N / ((N.factorial : ℕ) : Cp)‖ := by
  have hpr : p.Prime := Fact.out
  have hom := expConvergenceRadius_pos₂ p
  set q := ‖b‖ / expConvergenceRadius p with hq
  have hq1 : 1 < q := by rw [hq, one_lt_div hom]; exact hb
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (expConvergenceRadius p)⁻¹ hq1
  set N := p ^ k with hN
  have hkN : k ≤ N := (Nat.lt_pow_self hpr.one_lt).le
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ hpr.pos
  refine ⟨N, hN1, ?_⟩
  have hf := norm_fact_pow_le S k
  have hfpos : 0 < ‖(((p ^ k).factorial : ℕ) : Cp)‖ := by
    rw [norm_pos_iff]; exact_mod_cast Nat.factorial_ne_zero _
  have hqN : q ^ k ≤ q ^ N := pow_le_pow_right₀ hq1.le hkN
  have hbN : ‖b‖ ^ N = expConvergenceRadius p * q ^ N * expConvergenceRadius p ^ (N - 1) := by
    have : ‖b‖ = q * expConvergenceRadius p := by rw [hq, div_mul_cancel₀ _ hom.ne']
    rw [this, mul_pow]
    have h2 : expConvergenceRadius p ^ N = expConvergenceRadius p * expConvergenceRadius p ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2]; ring
  rw [norm_div, norm_pow, lt_div_iff₀ hfpos, one_mul]
  calc ‖(((p ^ k).factorial : ℕ) : Cp)‖ ≤ expConvergenceRadius p ^ (N - 1) := hf
    _ = 1 * expConvergenceRadius p ^ (N - 1) := (one_mul _).symm
    _ < expConvergenceRadius p * q ^ N * expConvergenceRadius p ^ (N - 1) := by
        refine mul_lt_mul_of_pos_right ?_ (pow_pos hom _)
        have : (expConvergenceRadius p)⁻¹ < q ^ N := lt_of_lt_of_le hk hqN
        calc (1 : ℝ) = expConvergenceRadius p * (expConvergenceRadius p)⁻¹ := (mul_inv_cancel₀ hom.ne').symm
          _ < expConvergenceRadius p * q ^ N := mul_lt_mul_of_pos_left this hom
    _ = ‖b‖ ^ N := hbN.symm

end

end AbsoluteGrothendieck.UniformSenBounds.Core
