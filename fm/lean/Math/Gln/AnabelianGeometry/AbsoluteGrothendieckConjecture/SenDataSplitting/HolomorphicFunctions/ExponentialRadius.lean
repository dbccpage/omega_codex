import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.FactorialBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.ExponentialEstimates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]

theorem fn_padic (io : ℂ_[p] →+* CC) (hio : ∀ a, ‖io a‖ = ‖a‖) : extendsPadicNorm CC p := by
  intro n
  rw [← map_natCast io n, hio, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]) n, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_algebraMap,
    ← Padic.eq_padicNorm]
  push_cast; rfl

theorem fn_val_pow (m : ℕ) : (p - 1) * padicValNat p (p ^ m).factorial + 1 = p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', padicValNat_factorial_mul]
    have h1 : 1 ≤ p := hp.out.one_lt.le
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith [ih]

theorem fn_norm_fact (hL : extendsPadicNorm CC p) (n : ℕ) :
    ‖((n.factorial : ℕ) : CC)‖ = ((p : ℝ)⁻¹) ^ padicValNat p n.factorial := by
  rw [hL, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast n.factorial_ne_zero),
    show padicValRat p ((n.factorial : ℕ) : ℚ) = ((padicValNat p n.factorial : ℕ) : ℤ) from padicValRat.of_nat]
  rw [Rat.cast_zpow, zpow_neg, zpow_natCast, Rat.cast_natCast, inv_pow]

theorem mul_norm_le_expConvergenceRadius (hL : extendsPadicNorm CC p) {r : ℝ} (hr : 0 < r) {μ : CC}
    (h : ∀ k, ‖μ‖ ^ k * r ^ k ≤ ‖((k.factorial : ℕ) : CC)‖) : r * ‖μ‖ ≤ expConvergenceRadius p := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos (p := p)
  have hom1 : expConvergenceRadius p ^ (p - 1) = (p : ℝ)⁻¹ := padicExpRadius_pow (p := p)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_contra hc
  push_neg at hc
  set x := r * ‖μ‖ with hx
  set q := x / expConvergenceRadius p with hq
  have hq1 : 1 < q := (one_lt_div hom).mpr hc
  have hxq : x = q * expConvergenceRadius p := by rw [hq]; field_simp
  obtain ⟨N, hN⟩ := exists_nat_gt ((p : ℝ) / (q - 1))
  have hNp : (N : ℝ) < (p : ℝ) ^ N := by exact_mod_cast Nat.lt_pow_self hp.out.one_lt
  set k := p ^ N with hk
  have hv : (p - 1) * padicValNat p k.factorial + 1 = k := fn_val_pow (p := p) N
  have h0 := h k
  rw [fn_norm_fact hL, ← mul_pow, mul_comm, ← hx] at h0
  have h2 := pow_le_pow_left₀ (by positivity) h0 (p - 1)
  rw [← pow_mul, ← pow_mul, hxq, mul_pow, mul_comm k (p - 1), pow_mul (expConvergenceRadius p), hom1] at h2
  have hvk : padicValNat p k.factorial * (p - 1) + 1 = k := by rw [mul_comm]; exact hv
  have hk1 : 1 ≤ k := Nat.one_le_pow _ _ hp.out.pos
  have hpk : ∀ a b : ℕ, a + 1 = b → ((p : ℝ)⁻¹) ^ a = (p : ℝ) * ((p : ℝ)⁻¹) ^ b := by
    intro a b hab; subst hab; rw [pow_succ, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
  rw [hpk _ _ hvk] at h2
  have hpos : 0 < ((p : ℝ)⁻¹) ^ k := by positivity
  have h3 : q ^ ((p - 1) * k) ≤ p := le_of_mul_le_mul_right (by linarith) hpos
  have h4 : q ^ k ≤ q ^ ((p - 1) * k) :=
    pow_le_pow_right₀ hq1.le (Nat.le_mul_of_pos_left _ (by have := hp.out.two_le; omega))
  have h5 : 1 + (k : ℝ) * (q - 1) ≤ (1 + (q - 1)) ^ k := one_add_mul_le_pow (by linarith) k
  rw [add_sub_cancel] at h5
  have h6 : (p : ℝ) < (k : ℝ) * (q - 1) := by
    rw [div_lt_iff₀ (by linarith)] at hN
    have := mul_lt_mul_of_pos_right hNp (sub_pos.mpr hq1)
    push_cast [hk]
    linarith
  linarith

theorem conv_es_of_extendsPadicNorm (hL : extendsPadicNorm CC p) {r : ℝ} (hr : 0 ≤ r) {y : CC} (hy : r * ‖y‖ < expConvergenceRadius p) :
    Conv r (es y) := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos (p := p)
  have hq0 : 0 ≤ r * ‖y‖ / expConvergenceRadius p := by positivity
  have hq1 : r * ‖y‖ / expConvergenceRadius p < 1 := (div_lt_one hom).mpr hy
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have hc : PowerSeries.coeff n (es y) = y ^ n / (n.factorial : CC) := by
    simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv, mul_comm]
  rw [hc]
  calc ‖y ^ n / (n.factorial : CC)‖ * r ^ n ≤ (‖y‖ / padicExpRadius p) ^ n * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_pow_div_factorial_le_div_radius_pow₂ hL y n) (pow_nonneg hr n)
    _ = (r * ‖y‖ / expConvergenceRadius p) ^ n := by
        rw [← mul_pow]; congr 1; unfold padicExpRadius expConvergenceRadius; ring
end
end AbsoluteGrothendieck.W71.Fn
