import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.ClassCoordinates
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.BinomialSeries

open Polynomial Filter Finset Topology
noncomputable section
namespace MumfordTateTateForms.LG.Ke
variable {p : ℕ} [hp : Fact p.Prime] {G Q E : ℤ_[p][X]} {ρ : KedlayaClassFunctional p} {h : ℤ_[p]}

theorem IsFn.small (f : IsFn G ρ) {M : ℝ} (b : ∀ n R (D : ℕ), n ≤ D → R.natDegree ≤ D → ‖ρ n R‖ ≤ M * (D + 1) ^ 2) {n N D : ℕ} {R}
    (d : (p : ℤ_[p][X]) ^ N ∣ R) (hn : n ≤ D) (hR : R.natDegree ≤ D) : ‖ρ n R‖ ≤ M * (D + 1) ^ 2 * (p : ℝ)⁻¹ ^ N := by
  obtain ⟨S, rfl⟩ := d
  rw [← map_natCast C, ← C_pow] at *
  rw [natDegree_C_mul (by simp [hp.out.ne_zero])] at hR
  rw [f.smul, norm_mul, mul_comm]; push_cast; rw [norm_pow, Padic.norm_p]
  exact mul_le_mul_of_nonneg_right (b _ _ _ hn hR) (by positivity)
theorem lim (M : ℝ) (c : ℕ) : Tendsto (fun N : ℕ => M * ((c * (N + 1) : ℕ) + 1 : ℝ) ^ 2 * (p : ℝ)⁻¹ ^ N) atTop (𝓝 0) := by
  have r : |(p : ℝ)⁻¹| < 1 := by
    rw [abs_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have t := fun k => tendsto_pow_const_mul_const_pow_of_abs_lt_one k r
  have := (((t 2).const_mul (M * c ^ 2)).add ((t 1).const_mul (M * 2 * c * (c + 1)))).add ((t 0).const_mul (M * (c + 1) ^ 2))
  simp only [mul_zero, add_zero] at this
  refine this.congr fun N => ?_
  push_cast; ring
theorem IsFn.summable_of_dvd_of_degree_le (f : IsFn G ρ) (b : Bd ρ) {I : Type} (w : I → ℕ) (hw : Tendsto w cofinite atTop) (n : I → ℕ) (R : I → ℤ_[p][X])
    (c : ℕ) (hc : ∀ i, (p : ℤ_[p][X]) ^ w i ∣ R i ∧ n i ≤ c * (w i + 1) ∧ (R i).natDegree ≤ c * (w i + 1)) :
    Summable fun i => ρ (n i) (R i) := by
  obtain ⟨M, -, b⟩ := b
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun i => f.small b (hc i).1 (hc i).2.1 (hc i).2.2) ((lim M c).comp hw))
theorem IsFn.summable_padic_series_terms (f : IsFn G ρ) (b : Bd ρ) (hE : (p : ℤ_[p][X]) ∣ E) (a : ℕ → ℤ_[p]) (n R) :
    Summable fun k => a k * ρ (n + k) (R * E ^ k) := by
  simp only [← f.smul]
  refine f.summable_of_dvd_of_degree_le b id (Nat.cofinite_eq_atTop ▸ tendsto_id) _ _ (n + 1 + R.natDegree + E.natDegree) fun k =>
    ⟨((pow_dvd_pow_of_dvd hE k).mul_left _).mul_left _, by simp only [id]; nlinarith [Nat.zero_le (k * (n + R.natDegree + E.natDegree))],
    (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)⟩
  have := natDegree_pow_le (p := E) (n := k)
  simp only [id]; nlinarith [Nat.zero_le (k * (n + 1 + R.natDegree))]

theorem hs_congr {u v : ℕ → ℚ_[p]} {a} (s : HasSum u a) (e : ∀ k, v k = u k) : HasSum v a := funext e ▸ s
def sh (h : ℤ_[p]) (E : ℤ_[p][X]) (ρ : KedlayaClassFunctional p) : KedlayaClassFunctional p := fun n R => ∑' k, bz h n k * ρ (n + k) (R * E ^ k)
theorem IsFn.sh (f : IsFn G ρ) (b : Bd ρ) (hE : (p : ℤ_[p][X]) ∣ E) (hh : 2 * h = 1) : IsFn (G + E) (sh h E ρ) where
  add n R S := by
    simp only [Ke.sh, add_mul, f.add, mul_add]; exact (f.summable_padic_series_terms b hE _ _ _).tsum_add (f.summable_padic_series_terms b hE _ _ _)
  smul n c R := by simp only [Ke.sh, mul_assoc, f.smul, ← tsum_mul_left, mul_left_comm (c : ℚ_[p])]
  up n R := by
    have e : ∀ k, ρ (n + 1 + k) ((G + E) * R * E ^ k) = ρ (n + k) (R * E ^ k) + ρ (n + 1 + k) (R * E * E ^ k) := fun k => by
      rw [← f.up (n + k), add_right_comm n k, ← f.add]; congr 1; ring
    simp only [Ke.sh, e, mul_add]
    have e' : ∀ k, ρ (n + (k + 1)) (R * E ^ (k + 1)) = ρ (n + 1 + k) (R * E * E ^ k) := fun k => by congr 1 <;> ring
    rw [(f.summable_padic_series_terms b hE _ _ _).tsum_add (f.summable_padic_series_terms b hE _ _ _), (f.summable_padic_series_terms b hE _ n R).tsum_eq_zero_add,
      (f.summable_padic_series_terms b hE (bz h n) n R).tsum_eq_zero_add]
    simp only [e', binomialTerm_zero, binomial_succ_pascal h n, add_assoc _ (tsum _)]
    rw [← (f.summable_padic_series_terms b hE (fun k => bz h (n + 1) (k + 1)) _ _).tsum_add (f.summable_padic_series_terms b hE _ _ _)]
    congr 2; ext k; push_cast; ring
  ex n S := by
    have hq : 2 * (h : ℚ_[p]) = 1 := by exact_mod_cast congrArg ((↑) : _ → ℚ_[p]) hh
    have s1 := (f.summable_padic_series_terms b hE (bz h (n + 1)) (n + 1) (S * derivative G)).hasSum.mul_left (2 * n + 1 : ℚ_[p])
    have s2 := (f.summable_padic_series_terms b hE (bz h (n + 1)) (n + 1) (S * derivative E)).hasSum.mul_left (2 * n + 1 : ℚ_[p])
    have s3 : HasSum (fun k => -2 * (bz h n k * ρ (n + k) (S * derivative (E ^ k)))) _ :=
      (hasSum_nat_add_iff 1).1 (hs_congr s2 fun k => by
        have : ((k : ℚ_[p]) + 1) * bz h n (k + 1) = (-n - h) * bz h (n + 1) k := by
         simpa only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_neg, PadicInt.coe_natCast, PadicInt.coe_one] using
          congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (succ_mul_binomialTerm_succ h n k)
        rw [derivative_pow_succ, show S * (C ((k : ℤ_[p]) + 1) * E ^ k * derivative E) = C ((k : ℤ_[p]) + 1) * (S * derivative E * E ^ k) by ring,
          f.smul, show n + (k + 1) = n + 1 + k by ring]
        push_cast; clear s1 s2 hE f b hh
        linear_combination ρ (n + 1 + k) (S * derivative E * E ^ k) * (-2 * this + ((bz h (n + 1) k : ℤ_[p]) : ℚ_[p]) * hq))
    have z : ρ n 0 = 0 := by simpa using f.smul n 0 0
    have s4 := (s1.add s3).unique (hs_congr ((f.summable_padic_series_terms b hE (bz h n) n (derivative S)).hasSum.mul_left 2) fun k => by
      have e := f.ex (n + k) (S * E ^ k)
      have e1 : (-(n : ℚ_[p]) - h) * bz h (n + 1) k = (-n - h - k) * bz h n k := by
        simpa only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_neg, PadicInt.coe_natCast, PadicInt.coe_one] using
          congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) ((succ_mul_binomialTerm_succ h n k).symm.trans (succ_mul_binomial_succ h n k))
      rw [derivative_mul, f.add, add_right_comm n k, mul_right_comm S] at e
      push_cast at e; clear s1 s2 s3 hE f b hh
      linear_combination -((bz h n k : ℤ_[p]) : ℚ_[p]) * e + ρ (n + 1 + k) (S * derivative G * E ^ k) * (-2 * e1 + (((bz h n k : ℤ_[p]) : ℚ_[p]) - ((bz h (n + 1) k : ℤ_[p]) : ℚ_[p])) * hq))
    simp only [Ke.sh, derivative_add, mul_add S, add_mul (S * _), f.add, mul_add ((bz h _ _ : ℤ_[p]) : ℚ_[p])]
    rw [(f.summable_padic_series_terms b hE _ _ _).tsum_add (f.summable_padic_series_terms b hE _ _ _), ← s4]
    simp [z, mul_add]

def pw (ρ : KedlayaClassFunctional p) : KedlayaClassFunctional p := fun n => ρ (p * n + p / 2)
theorem odd_p (h2 : p ≠ 2) : p = 2 * (p / 2) + 1 := by have := hp.out.eq_two_or_odd; omega
theorem IsFn.pw (f : IsFn G ρ) (h2 : p ≠ 2) : IsFn (G ^ p) (pw ρ) where
  add _ := f.add _
  smul _ := f.smul _
  up n R := by unfold Ke.pw; rw [← f.apply_add_pow_mul (p * n + p / 2) p R]; congr 1; ring
  ex n S := by
    have o := odd_p h2
    have o' : (p : ℚ_[p]) = 2 * (p / 2 : ℕ) + 1 := by exact_mod_cast congrArg (Nat.cast : ℕ → ℚ_[p]) o
    unfold Ke.pw
    rw [f.ex, ← f.apply_add_pow_mul _ (p - 1), derivative_pow, show S * (C (p : ℤ_[p]) * G ^ (p - 1) * derivative G) =
      C (p : ℤ_[p]) * (G ^ (p - 1) * (S * derivative G)) by ring, f.smul,
      show p * n + p / 2 + 1 + (p - 1) = p * (n + 1) + p / 2 by rw [mul_add]; omega]
    generalize ρ _ _ = y
    rw [Nat.cast_add, Nat.cast_mul, PadicInt.coe_natCast]; linear_combination -y * o'
theorem Bd.pw (b : Bd ρ) : Bd (pw ρ) := by
  obtain ⟨M, M0, b⟩ := b
  refine ⟨M * (p + 1) ^ 2, by positivity, fun n R D hn hR => (b _ R (p * D + p) ?_ ?_).trans ?_⟩
  · exact add_le_add (Nat.mul_le_mul_left _ hn) (Nat.div_le_self _ _)
  · nlinarith [hp.out.pos]
  · rw [mul_assoc, ← mul_pow]; push_cast; gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) D]
def fr (h : ℤ_[p]) (Q : ℤ_[p][X]) (ρ : KedlayaClassFunctional p) : KedlayaClassFunctional p := fun n R =>
  sh h (expand _ p Q - Q ^ p) (pw ρ) n ((p : ℤ_[p][X]) * X ^ (p - 1) * expand _ p R)
theorem frob_dvd (Q : ℤ_[p][X]) : (p : ℤ_[p][X]) ∣ expand _ p Q - Q ^ p := by
  rw [← map_natCast C, C_dvd_iff_dvd_coeff]; intro i
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, ← coeff_map,
    Polynomial.map_sub, map_expand, Polynomial.map_pow, ZMod.expand_card, sub_self, coeff_zero]
theorem IsFn.fr (f : IsFn Q ρ) (b : Bd ρ) (h2 : p ≠ 2) (hh : 2 * h = 1) : IsFn Q (fr h Q ρ) := by
  have g := (f.pw h2).sh b.pw (frob_dvd Q) hh
  rw [add_sub_cancel] at g
  refine ⟨fun n R S => ?_, fun n c R => ?_, fun n R => ?_, fun n S => ?_⟩ <;> unfold Ke.fr
  · rw [map_add, mul_add, g.add]
  · rw [map_mul, expand_C, mul_left_comm, g.smul]
  · rw [map_mul, mul_left_comm, g.up]
  · have := g.ex n (expand _ p S)
    rw [derivative_expand, derivative_expand, mul_comm (expand _ p _), ← mul_assoc, mul_comm (_ * expand _ p _), ← map_mul] at this
    exact this

end MumfordTateTateForms.LG.Ke
