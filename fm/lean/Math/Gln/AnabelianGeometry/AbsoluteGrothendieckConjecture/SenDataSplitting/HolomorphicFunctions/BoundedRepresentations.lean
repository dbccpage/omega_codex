import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.DirectSumDecomposition

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}

structure fn_Set (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (r : ℝ) (Ξ : Finset (Fin h → ℤ_[p])) : Prop where
  hL : extendsPadicNorm CC p
  hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)
  hr : 0 < r
  hrω : ∀ a, r * ‖β a‖ ≠ expConvergenceRadius p
  hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ ∧ r * ‖β (a - ξ)‖ < expConvergenceRadius p

def fn_Bd (r c : ℝ) (g : PowerSeries CC) : Prop := ∀ n, ‖PowerSeries.coeff n g‖ * r ^ n ≤ c

def hasBoundedRep (β : (Fin h → ℤ_[p]) → CC) (r : ℝ) (Ξ : Finset (Fin h → ℤ_[p])) (F : PowerSeries CC) (c : ℝ) : Prop :=
  ∃ G, Rep β r F Ξ G ∧ ∀ ξ ∈ Ξ, fn_Bd r c (G ξ)

variable {r c c' : ℝ} {f g : PowerSeries CC}

theorem fn_Bd_mono (h1 : fn_Bd r c f) (hc : c ≤ c') : fn_Bd r c' f := fun n => (h1 n).trans hc
theorem fn_Bd_zero (hc : 0 ≤ c) : fn_Bd r c (0 : PowerSeries CC) := fun n => by simpa using hc
theorem fn_Bd_add (hr : 0 ≤ r) (h1 : fn_Bd r c f) (h2 : fn_Bd r c g) : fn_Bd r c (f + g) := fun n => by
  rw [map_add]
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr n)).trans ?_
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr n)]
  exact max_le (h1 n) (h2 n)
theorem fn_Bd_sum {ι : Type*} (hr : 0 ≤ r) (hc : 0 ≤ c) (s : Finset ι) (u : ι → PowerSeries CC)
    (h1 : ∀ i ∈ s, fn_Bd r c (u i)) : fn_Bd r c (∑ i ∈ s, u i) :=
  Finset.sum_induction u (fn_Bd r c) (fun _ _ => fn_Bd_add hr) (fn_Bd_zero hc) h1
theorem fn_Bd_mul (hr : 0 ≤ r) (hc : 0 ≤ c) (h1 : fn_Bd r c f) (h2 : fn_Bd r c' g) :
    fn_Bd r (c * c') (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  obtain ⟨q, hq, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := Finset.HasAntidiagonal.antidiagonal n) ⟨(0, n), by simp⟩
    (fun q : ℕ × ℕ => PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g)
  refine (mul_le_mul_of_nonneg_right hle (pow_nonneg hr n)).trans ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h1 _) (h2 _) (by positivity) hc
theorem weightBound_C_mul (a : CC) (h1 : fn_Bd r c f) : fn_Bd r (‖a‖ * c) (PowerSeries.C a * f) := fun n => by
  rw [PowerSeries.coeff_C_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 n) (norm_nonneg a)

theorem es_coeff_bound_one (hL : extendsPadicNorm CC p) (hr : 0 ≤ r) {y : CC} (hy : r * ‖y‖ < expConvergenceRadius p) :
    fn_Bd r 1 (es y) := fun n => by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hc : PowerSeries.coeff n (es y) = y ^ n / (n.factorial : CC) := by
    simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
  rw [hc]
  have hq1 : r * ‖y‖ / expConvergenceRadius p ≤ 1 := ((div_lt_one hom).mpr hy).le
  calc ‖y ^ n / (n.factorial : CC)‖ * r ^ n ≤ (‖y‖ / padicExpRadius p) ^ n * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_pow_div_factorial_le_div_radius_pow₂ hL y n) (pow_nonneg hr n)
    _ = (r * ‖y‖ / expConvergenceRadius p) ^ n := by
        rw [← mul_pow]; congr 1; unfold padicExpRadius expConvergenceRadius; ring
    _ ≤ 1 := pow_le_one₀ (by positivity) hq1

theorem es_sub_one_coeff_bound (hL : extendsPadicNorm CC p) (hr : 0 ≤ r) {y : CC} (hy : r * ‖y‖ < expConvergenceRadius p) :
    fn_Bd r (r * ‖y‖ / expConvergenceRadius p) (es y - 1) := fun n => by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h00 : PowerSeries.coeff 0 (es y - 1) = 0 := by
      rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, AbsoluteGrothendieck.W71.Ch.eigensection_constantCoeff_es]; simp
    rw [h00, norm_zero, zero_mul]; positivity
  have hc : PowerSeries.coeff n (es y - 1) = y ^ n / (n.factorial : CC) := by
    rw [map_sub, PowerSeries.coeff_one, if_neg hn.ne', sub_zero]
    simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
  rw [hc]
  have hq1 : r * ‖y‖ / expConvergenceRadius p ≤ 1 := ((div_lt_one hom).mpr hy).le
  calc ‖y ^ n / (n.factorial : CC)‖ * r ^ n ≤ (‖y‖ / padicExpRadius p) ^ n * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_pow_div_factorial_le_div_radius_pow₂ hL y n) (pow_nonneg hr n)
    _ = (r * ‖y‖ / expConvergenceRadius p) ^ n := by
        rw [← mul_pow]; congr 1; unfold padicExpRadius expConvergenceRadius; ring
    _ ≤ (r * ‖y‖ / expConvergenceRadius p) ^ 1 := pow_le_pow_of_le_one (by positivity) hq1 hn
    _ = _ := pow_one _
end
end AbsoluteGrothendieck.W71.Fn
