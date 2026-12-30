import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.TateAlgebra.Basic

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries Topology
variable {p : ℕ} [Fact p.Prime] {a φ ψ : ℕ → ℂ_[p]} {z t ρ : ℂ_[p]} {r M : ℝ}
theorem summable_of_norm_le_mul_pow_of_tendsto {ι : Type} {f : ι → ℂ_[p]} {d : ι → ℕ} (h : ∀ i, ‖f i‖ ≤ M * r ^ d i) (r0 : 0 ≤ r) (r1 : r < 1) (k : Tendsto d cofinite atTop) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm h (mul_zero M ▸ ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).comp k).const_mul M))
theorem hasSum_recentred_series_and_norm_le (h : ∀ k, ‖a k‖ * r ^ k ≤ M * (p : ℝ)⁻¹ ^ k) (hz : ‖z‖ ≤ r) (ht : ‖t‖ ≤ r) : HasSum (fun n => ser (fun k => ((k + n).choose n : ℂ_[p]) * a (k + n)) z * t ^ n) (ser a (z + t)) ∧ ∀ n, ‖ser (fun k => ((k + n).choose n : ℂ_[p]) * a (k + n)) z * t ^ n‖ ≤ M := by
  have r0 := (norm_nonneg _).trans hz
  have b (x : ℕ × ℕ) : ‖(x.2 + x.1).choose x.1 * a (x.2 + x.1) * z ^ x.2 * t ^ x.1‖ ≤ M * (p : ℝ)⁻¹ ^ (x.2 + x.1) := by
    refine le_trans ?_ (h _)
    simp only [norm_mul, norm_pow, pow_add, mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (by gcongr)
  have s := summable_of_norm_le_mul_pow_of_tendsto b (by positivity) l2_q1 (Nat.cofinite_eq_atTop ▸ Tendsto.cofinite_of_finite_preimage_singleton fun n => (Finset.HasAntidiagonal.antidiagonal n).finite_toSet.subset fun x m => by simpa [add_comm] using m)
  refine ⟨?_, fun n => ?_⟩
  · convert s.hasSum.prod_fiberwise fun n => (s.prod_factor n).hasSum using 1
    · exact funext fun n => tsum_mul_right.symm
    · refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 s.hasSum).sigma fun m => ?_).tsum_eq
      convert hasSum_fintype _ using 1
      rw [add_comm, (Commute.all t z).add_pow', Finset.mul_sum, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun x _ => by simp [add_comm x.1.2, Finset.HasAntidiagonal.mem_antidiagonal.1 x.2]; ring
  · rw [ser, ← tsum_mul_right]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le fun k => (b (n, k)).trans (mul_le_of_le_one_right (le_trans (by positivity) (by simpa using h 0 : ‖a 0‖ ≤ M)) (pow_le_one₀ (by positivity) l2_q1.le))
def raK (φ : ℕ → ℂ_[p]) (z : ℂ_[p]) (n : ℕ) : ℂ_[p] := ser (fun k => ((k + n).choose n : ℂ_[p]) * φ (k + n)) z
theorem dv_eq_raK_mul_succ (n : ℕ) : dv φ z n = raK φ z (n + 1) * (n + 1) := (tsum_congr fun k => by push_cast; ring_nf).trans tsum_mul_right
theorem hasSum_taylorCoeff_mul_pow (h : CurvesOverTowers.Bd φ r) (hz : ‖z‖ ≤ r) (ht : ‖t‖ ≤ r) : HasSum (fun n => raK φ z n * t ^ n) (ser φ (z + t)) ∧ ∀ n, ‖raK φ z n * t ^ n‖ ≤ 1 :=
  hasSum_recentred_series_and_norm_le (fun k => by rw [one_mul, inv_pow, ← one_div, le_div_iff₀ (pow_pos (Nat.cast_pos.2 (NeZero.pos p)) _), mul_assoc, ← mul_pow, mul_comm r]; exact h.2 k) hz ht
theorem coeffBound_theta_of_nonneg (h : CurvesOverTowers.Bd φ r) (r0 : 0 ≤ r) : CurvesOverTowers.Bd (th φ) r := ⟨by simp [th], fun k => (mul_le_mul_of_nonneg_right ((norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))) (by positivity)).trans (h.2 k)⟩
theorem series_theta_eq_mul_derivCoeff (h : CurvesOverTowers.Bd φ r) (hz : ‖z‖ ≤ r) : ser (th φ) z = z * dv φ z 0 := by
  rw [ser, (summable_coeff_mul_pow_of_bound (coeffBound_theta_of_nonneg h ((norm_nonneg _).trans hz)) hz).tsum_eq_zero_add, dv, ser, ← tsum_mul_left]
  simp only [th, Nat.cast_zero, zero_mul, zero_add]; exact tsum_congr fun k => by simp; ring
theorem hasSum_derivCoeff_mul_pow (h : CurvesOverTowers.Bd φ r) (r0 : 0 < r) (hz : ‖z‖ ≤ r) (ht : ‖t‖ ≤ r) : HasSum (fun n => dv φ z n * t ^ n) (dv φ (z + t) 0) := by
  convert (hasSum_recentred_series_and_norm_le (a := fun k => th φ (k + 1)) (M := (p * r)⁻¹) (fun k => by
    have : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
    rw [inv_pow, ← mul_inv, ← one_div, le_div_iff₀ (by positivity)]; exact le_of_eq_of_le (by ring) ((coeffBound_theta_of_nonneg h r0.le).2 (k + 1))) hz ht).1 using 2 with n
  · congr 1; exact tsum_congr fun k => by simp only [th]; rw [mul_comm (n + 1), ← Nat.add_one_mul_choose_eq]; push_cast; ring
  · exact tsum_congr fun k => by simp [th]
theorem series_theta_theta_sub_eq_sq_mul_derivCoeff (h : CurvesOverTowers.Bd φ r) (hz : ‖z‖ ≤ r) : ser (th (th φ)) z - ser (th φ) z = z ^ 2 * dv φ z 1 := by
  have a := coeffBound_theta_of_nonneg h ((norm_nonneg _).trans hz)
  have s := (summable_coeff_mul_pow_of_bound (coeffBound_theta_of_nonneg a ((norm_nonneg _).trans hz)) hz).hasSum.sub (summable_coeff_mul_pow_of_bound a hz).hasSum
  rw [ser, ser, ← s.tsum_eq, ← s.summable.sum_add_tsum_nat_add 2, dv, ser, ← tsum_mul_left]
  simp only [th, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, sub_self, zero_add]
  exact tsum_congr fun k => by rw [mul_comm (1 + 1), ← Nat.add_one_mul_choose_eq, Nat.choose_one_right]; push_cast; ring
theorem taylorCoeff_add_smul (h : CurvesOverTowers.Bd φ r) (k : CurvesOverTowers.Bd ψ r) (hz : ‖z‖ ≤ r) (r0 : 0 < r) (c : ℂ_[p]) (n : ℕ) : raK (ψ + c • φ) z n = raK ψ z n + c * raK φ z n := by
  have s {φ : ℕ → ℂ_[p]} (h : CurvesOverTowers.Bd φ r) : Summable fun k => ((k + n).choose n : ℂ_[p]) * φ (k + n) * z ^ k := summable_of_norm_le_mul_pow_of_tendsto (M := ((p * r) ^ n)⁻¹) (d := id) (fun k => by
    have : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
    rw [inv_pow, ← mul_inv, ← one_div, le_div_iff₀ (by positivity), mul_assoc, norm_mul, mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (le_trans ?_ (h.2 (k + n)))
    rw [norm_mul, norm_pow, mul_assoc, pow_add, mul_pow _ r k, id, mul_left_comm (_ ^ k), mul_comm _ (_ ^ n), mul_comm (_ ^ k)]; gcongr) (by positivity) (l2_q1 (p := p)) (Nat.cofinite_eq_atTop ▸ tendsto_id)
  rw [raK, raK, raK, ser, ser, ser, ← tsum_mul_left, ← (s k).tsum_add ((s h).mul_left c)]
  exact tsum_congr fun k => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
variable {f g K : ℂ_[p]⟦X⟧}
theorem exists_eq_C_add_X_sub_C_mul (h : HasCoeffNormBound f M) (l : ‖t‖ < 1) : ∃ g, HasCoeffNormBound g M ∧ f = C (∑' n, coeff n f * t ^ n) + (X - C t) * g := by
  have b n k : ‖coeff (k + n) f * t ^ k‖ ≤ M * ‖t‖ ^ k := by rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (h _) (by positivity)
  have e n : ∑' k, coeff (k + n) f * t ^ k = coeff n f + t * ∑' k, coeff (k + (n + 1)) f * t ^ k := by
    rw [(summable_of_norm_le_mul_pow_of_tendsto (d := id) (b n) (norm_nonneg _) l (Nat.cofinite_eq_atTop ▸ tendsto_id)).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [zero_add, pow_zero, mul_one]; exact congrArg _ (tsum_congr fun k => by ring_nf)
  refine ⟨mk fun n => ∑' k, coeff (k + (n + 1)) f * t ^ k, fun n => (congrArg _ (coeff_mk n _)).trans_le (IsUltrametricDist.norm_tsum_le_of_forall_le fun k => (b _ k).trans (mul_le_of_le_one_right h.z (pow_le_one₀ (norm_nonneg _) l.le))), PowerSeries.ext fun n => ?_⟩
  rw [sub_mul, map_add, map_sub, coeff_C_mul, coeff_mk]
  cases n with
  | zero => rw [coeff_zero_C, coeff_zero_X_mul]; linear_combination -e 0
  | succ n => rw [coeff_succ_C, coeff_succ_X_mul, coeff_mk]; linear_combination -e (n + 1)
theorem succ_mul_coeff_mul_pow_sub_coeff_derivative (K g : ℂ_[p]⟦X⟧) (n : ℕ) : (n + 1) * (coeff (n + 1) (K * g ^ (n + 1)) - coeff n (K * PowerSeries.derivative (R := _) g * g ^ n)) = coeff n (PowerSeries.derivative (R := _) K * g ^ (n + 1)) := by
  have := coeff_derivative (K * g ^ (n + 1)) n
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_comm K, map_add, map_nsmul] at this
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm (g ^ _), ← mul_assoc K] at this
  push_cast at this; linear_combination -this
theorem hasSum_series_inversion {c : ℂ_[p]} {N : ℝ} (hg : HasCoeffNormBound g M) (hK : HasCoeffNormBound K N) (l : ‖t‖ < 1) (m : ‖c‖ * M < 1) {h N'} (hh : HasCoeffNormBound h N') (e : X + C c * g = (X - C t) * h) :
    HasSum (fun n => (-c) ^ n * (coeff n (K * g ^ n) - if n = 0 then 0 else coeff (n - 1) (K * PowerSeries.derivative (R := _) g * g ^ (n - 1)))) (∑' n, coeff n K * t ^ n) := by
  have s {f N} (h : HasCoeffNormBound f N) (i) : Summable fun n => (-c) ^ n * coeff (n - i) (f * g ^ n) := summable_of_norm_le_mul_pow_of_tendsto (M := N) (d := id) (fun n => by
    rw [norm_mul, norm_pow, norm_neg, mul_pow, mul_left_comm]; exact mul_le_mul_of_nonneg_left (h.mul (hg.pow n) _) (by positivity)) (mul_nonneg (norm_nonneg _) hg.z) m (Nat.cofinite_eq_atTop ▸ tendsto_id)
  have T {f f' N N'} (h : HasCoeffNormBound f N) (k : HasCoeffNormBound f' N') : HasSum (fun n => (-c) ^ n * (coeff n (f * g ^ n) - if n = 0 then 0 else coeff (n - 1) (f' * g ^ (n - 1)))) (∑' n, (-c) ^ n * coeff n ((f + C c * f') * g ^ n)) := by
    have := (s h 0).hasSum.add ((hasSum_nat_add_iff (f := fun n => -((-c) ^ n * if n = 0 then 0 else coeff (n - 1) (f' * g ^ (n - 1)))) 1).1
      (((s k 0).hasSum.mul_left c).congr_fun fun n => by simp; ring))
    rw [← tsum_mul_left, Finset.sum_range_one, if_pos rfl, mul_zero, neg_zero, add_zero, ← (s h 0).tsum_add ((s k 0).mul_left c)] at this
    simpa only [add_mul, map_add, mul_assoc (C c), coeff_C_mul, mul_sub, mul_add, mul_left_comm c, Nat.sub_zero, ← sub_eq_add_neg] using this
  have dg : HasCoeffNormBound (PowerSeries.derivative (R := _) g) M := fun n => by
    rw [coeff_derivative, norm_mul, ← Nat.cast_add_one]; exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (hg _)
  have nX : HasCoeffNormBound (X : ℂ_[p]⟦X⟧) 1 := fun n => by rw [coeff_X]; split_ifs <;> simp
  obtain ⟨g1, b1, e1⟩ := exists_eq_C_add_X_sub_C_mul hg l
  obtain ⟨K1, b2, e2⟩ := exists_eq_C_add_X_sub_C_mul hK l
  generalize ∑' n, coeff n g * t ^ n = u at e1
  generalize ∑' n, coeff n K * t ^ n = v at e2 ⊢
  have b3 : HasCoeffNormBound (1 + C c * g1 - 1) (‖c‖ * M) := by rw [add_sub_cancel_left]; exact (coeffNormBound_C c).mul b1
  have e3 : h = 1 + C c * g1 := by
    have q : C (t + c * u) = (X - C t) * (h - (1 + C c * g1)) := by rw [map_add, map_mul]; linear_combination e - C c * e1
    have B n : ‖coeff n (h - (1 + C c * g1))‖ ≤ N' + 1 := map_sub (coeff n) h _ ▸ (norm_sub_le _ _).trans (add_le_add (hh n) (Nb_one_of_Nb_sub_one b3 m.le n))
    refine sub_eq_zero.1 (PowerSeries.ext fun n => norm_le_zero_iff.1 (ge_of_tendsto' (zero_mul (N' + 1) ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) l).mul_const _) fun k => ?_))
    induction k generalizing n with
    | zero => simpa only [pow_zero, one_mul] using B n
    | succ k ih =>
      have := congrArg (coeff (n + 1)) q
      rw [sub_mul, map_sub, coeff_succ_C, coeff_succ_X_mul, coeff_C_mul, eq_comm, sub_eq_zero] at this
      beta_reduce
      rw [this, norm_mul, pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z * h = 1 := ⟨_, PowerSeries.inv_mul_cancel _ fun z => by simpa [← e3, z, m.not_ge] using b3 0⟩
  have b4 := ((coeffNormBound_one_of_mul_eq_one (e3 ▸ b3 :) m hZ).mul b2).mul (coeffNormBound_one.add (((coeffNormBound_C c).mul dg).mo m.le))
  have t1 := (T (nX.mul b4) (hg.mul b4)).unique (by
    convert hasSum_zero with n
    cases n <;> simp [mul_assoc X, coeff_succ_X_mul, pow_succ' g, ← mul_assoc _ g, mul_comm g (_ * _)])
  have t2 := (T coeffNormBound_one dg).unique (a₂ := 1) (by
    convert hasSum_ite_eq 0 (1 : ℂ_[p]) with n
    cases n with
    | zero => simp
    | succ n => simpa [Nat.cast_add_one_ne_zero] using Or.inr (b := _ = 0) (by simpa [Nat.cast_add_one_ne_zero] using succ_mul_coeff_mul_pow_sub_coeff_derivative 1 g n))
  convert T hK (hK.mul dg) using 1
  have s1 := s (coeffNormBound_one.add (((coeffNormBound_C c).mul dg).mo m.le)) 0
  have s2 := s ((nX.add (((coeffNormBound_C c).mul hg).mo m.le)).mul b4) 0
  simp only [Nat.sub_zero, add_mul X, mul_assoc (C c) g] at s1 s2
  rw [← add_zero v, ← mul_one v, ← t1, ← t2, ← tsum_mul_left, ← (s1.mul_left v).tsum_add s2]
  refine tsum_congr fun n => ?_
  rw [mul_left_comm, ← mul_add, ← coeff_C_mul, ← map_add]; congr 2
  linear_combination (Z * K1 * (1 + C c * PowerSeries.derivative (R := _) g) * g ^ n) * e + ((X - C t) * K1 * (1 + C c * PowerSeries.derivative (R := _) g) * g ^ n) * hZ - (1 + C c * PowerSeries.derivative (R := _) g) * g ^ n * e2
end ProPGrothendieck.CurvesOverTowers
