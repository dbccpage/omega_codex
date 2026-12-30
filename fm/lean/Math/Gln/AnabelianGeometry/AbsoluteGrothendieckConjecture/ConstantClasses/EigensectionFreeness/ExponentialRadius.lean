import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Defs

namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem expConvergenceRadius_pos₅ : 0 < expConvergenceRadius p := by
  unfold expConvergenceRadius
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  positivity

theorem norm_natCast_eq_one_of_not_dvd₄ (hpK : ‖(p : K)‖ < 1) {m : ℕ} (hm : ¬ p ∣ m) : ‖(m : K)‖ = 1 := by
  have hp : p.Prime := Fact.out
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K m) ?_
  by_contra h
  push Not at h
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hK : (a : K) * (p : K) + (b : K) * (m : K) = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have h1 : ‖(a : K) * (p : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(a : K)‖ * ‖(p : K)‖ ≤ 1 * ‖(p : K)‖ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one K a
      _ < 1 := by simpa using hpK
  have h2 : ‖(b : K) * (m : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(b : K)‖ * ‖(m : K)‖ ≤ 1 * ‖(m : K)‖ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one K b
      _ < 1 := by simpa using h
  have := IsUltrametricDist.norm_add_le_max ((a : K) * (p : K)) ((b : K) * (m : K))
  rw [hK, norm_one] at this
  exact absurd this (not_le.2 (max_lt h1 h2))

theorem norm_natCast_eq_rpow_neg_padicValNat (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {m : ℕ} (hm : m ≠ 0) :
    ‖(m : K)‖ = (p : ℝ) ^ (-(padicValNat p m : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpK1 : ‖(p : K)‖ < 1 := by rw [hpK]; exact inv_lt_one_of_one_lt₀ hp1
  have hdec := Nat.ordProj_mul_ordCompl_eq_self m p
  have hnd : ¬ p ∣ ordCompl[p] m := Nat.not_dvd_ordCompl hp hm
  conv_lhs => rw [← hdec]
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hpK, norm_natCast_eq_one_of_not_dvd₄ hpK1 hnd, mul_one,
    Nat.factorization_def m hp, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

theorem expConvergenceRadius_pow (k : ℕ) : expConvergenceRadius p ^ k = (p : ℝ) ^ (-((k : ℝ) / ((p : ℝ) - 1))) := by
  unfold expConvergenceRadius
  have : (0 : ℝ) ≤ p := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul this]
  congr 1
  ring

theorem fr_fact_ge (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (k : ℕ) : expConvergenceRadius p ^ k ≤ ‖((k.factorial : ℕ) : K)‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [norm_natCast_eq_rpow_neg_padicValNat hpK (Nat.factorial_ne_zero k), expConvergenceRadius_pow]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  have hleg := sub_one_mul_padicValNat_factorial (p := p) k
  have h1 : (p - 1) * padicValNat p k.factorial ≤ k := by rw [hleg]; exact Nat.sub_le _ _
  have h2 : ((p : ℝ) - 1) * (padicValNat p k.factorial : ℝ) ≤ k := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this
  have h3 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [neg_le_neg_iff, le_div_iff₀ h3]
  linarith

theorem fr_val_fact_pow (j : ℕ) : (p - 1) * padicValNat p (p ^ j).factorial = p ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : p.Prime := Fact.out
    rw [pow_succ', padicValNat_factorial_mul, mul_add, ih]
    have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
    have h2 : 1 ≤ p := hp.one_le
    have h3 : 1 ≤ p * p ^ j := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by positivity))
    zify [h1, h2, h3]
    ring

theorem fr_fact_pow (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (j : ℕ) :
    ‖(((p ^ j).factorial : ℕ) : K)‖ = expConvergenceRadius p ^ (p ^ j - 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [norm_natCast_eq_rpow_neg_padicValNat hpK (Nat.factorial_ne_zero _), expConvergenceRadius_pow]
  congr 1
  have h1 := fr_val_fact_pow (p := p) j
  have h2 : ((p : ℝ) - 1) * (padicValNat p (p ^ j).factorial : ℝ) = ((p ^ j - 1 : ℕ) : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) h1
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this
  have h3 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [neg_inj, eq_div_iff h3.ne', ← h2]
  ring

theorem fr_exp_conv (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {b : K} {t : ℝ} (ht : 0 ≤ t) (h : ‖b‖ * t < expConvergenceRadius p) :
    Tendsto (fun i : ℕ => ‖b ^ i / (i.factorial : K)‖ * t ^ i) atTop (𝓝 0) := by
  have hom := expConvergenceRadius_pos₅ (p := p)
  have hq0 : 0 ≤ ‖b‖ * t / expConvergenceRadius p := by positivity
  have hq1 : ‖b‖ * t / expConvergenceRadius p < 1 := by rwa [div_lt_one hom]
  refine squeeze_zero (fun i => by positivity) (fun i => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have hf := fr_fact_ge (K := K) hpK i
  have hpos : 0 < expConvergenceRadius p ^ i := pow_pos hom i
  rw [norm_div, norm_pow, div_pow, div_mul_eq_mul_div, mul_pow, ← mul_pow]
  exact div_le_div_of_nonneg_left (by positivity) hpos hf

theorem fr_exp_div (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {b : K} {t : ℝ} (ht : 0 ≤ t)
    (h : Tendsto (fun i : ℕ => ‖b ^ i / (i.factorial : K)‖ * t ^ i) atTop (𝓝 0)) : ‖b‖ * t < expConvergenceRadius p := by
  have hp : p.Prime := Fact.out
  have hom := expConvergenceRadius_pos₅ (p := p)
  by_contra hc
  push Not at hc
  have hsub : Tendsto (fun j : ℕ => p ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  have h2 := (h.comp hsub).eventually (gt_mem_nhds hom)
  obtain ⟨j, hj⟩ := h2.exists
  simp only [Function.comp] at hj
  have hi : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  rw [norm_div, norm_pow, fr_fact_pow hpK j] at hj
  have hpos : 0 < expConvergenceRadius p ^ (p ^ j - 1) := pow_pos hom _
  have hk : expConvergenceRadius p ^ (p ^ j) = expConvergenceRadius p * expConvergenceRadius p ^ (p ^ j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : expConvergenceRadius p ^ (p ^ j) ≤ (‖b‖ * t) ^ (p ^ j) := pow_le_pow_left₀ hom.le hc _
  rw [div_mul_eq_mul_div, ← mul_pow, div_lt_iff₀ hpos, ← hk] at hj
  linarith

end
end AbsoluteGrothendieck.ConstantClassPlane.Free
