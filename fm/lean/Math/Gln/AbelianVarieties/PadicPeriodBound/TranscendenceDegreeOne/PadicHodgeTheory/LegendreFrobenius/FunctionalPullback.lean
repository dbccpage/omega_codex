import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.IntegralCubic

open Polynomial Filter Finset Topology
noncomputable section
namespace MumfordTateTateForms.LG.Sd.K
variable {p : ℕ} [hp : Fact p.Prime] {G Q E : (O p)[X]} {ρ : FunctionalSequence p} {ϖ : O p}

theorem small_iff_norm_coeff_lt_one : HasSmallCoefficients E ↔ ∀ i, ‖(E.coeff i : ℂ_[p])‖ < 1 := by
  refine ⟨fun ⟨ϖ, a, F, e⟩ i => ?_, fun a => ?_⟩
  · rw [e, coeff_C_mul]; push_cast; rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (O.le _)).trans_lt a
  · obtain ⟨i, -, m⟩ := (range (E.natDegree + 1)).exists_max_image (fun i => ‖(E.coeff i : ℂ_[p])‖) ⟨0, by simp⟩
    refine ⟨E.coeff i, a i, (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_⟩
    by_cases z : E.coeff n = 0
    · simp [z]
    have l := m n (mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_ne_zero z)))
    have z' : 0 < ‖(E.coeff i : ℂ_[p])‖ := (norm_pos_iff.2 fun e => z (Subtype.ext e)).trans_le l
    exact ⟨⟨E.coeff n / E.coeff i, by change ‖_‖ ≤ 1; rwa [norm_div, div_le_one z']⟩,
      Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.1 z')).symm⟩
theorem O.tot (a b : O p) : a ∣ b ∨ b ∣ a := by
  have k : ∀ a b : O p, ‖(b : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖ → a ∣ b := fun a b l => by
    by_cases z : (a : ℂ_[p]) = 0
    · rw [z, norm_zero, norm_le_zero_iff] at l; rw [show b = 0 from Subtype.ext l]; exact dvd_zero _
    · exact ⟨⟨b / a, by change ‖_‖ ≤ 1; rwa [norm_div, div_le_one (norm_pos_iff.2 z)]⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
  exact (le_total _ _).imp (k a b) (k b a)
theorem exists_common_divisor_of_small_list (L : List (O p)[X]) (a : ∀ E ∈ L, HasSmallCoefficients E) : ∃ ϖ : O p, ‖(ϖ : ℂ_[p])‖ < 1 ∧ ∀ E ∈ L, C ϖ ∣ E := by
  induction L with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons E L ih =>
    obtain ⟨u, a1, a2⟩ := a E (by simp)
    obtain ⟨w, b1, b2⟩ := ih fun F m => a F (by simp [m])
    rcases O.tot u w with d | d
    · exact ⟨u, a1, List.forall_mem_cons.2 ⟨a2, fun F m => (map_dvd C d).trans (b2 F m)⟩⟩
    · exact ⟨w, b1, List.forall_mem_cons.2 ⟨(map_dvd C d).trans a2, b2⟩⟩
theorem HasSmallCoefficients.add {F} (a : HasSmallCoefficients E) (b : HasSmallCoefficients F) : HasSmallCoefficients (E + F) :=
  let ⟨u, l, d⟩ := exists_common_divisor_of_small_list [E, F] (by simp [a, b]); ⟨u, l, dvd_add (d _ (by simp)) (d _ (by simp))⟩
theorem HasSmallCoefficients.of_dvd {F} (a : HasSmallCoefficients E) (d : E ∣ F) : HasSmallCoefficients F := let ⟨u, l, e⟩ := a; ⟨u, l, e.trans d⟩
theorem HasSmallCoefficients.comp (a : HasSmallCoefficients E) (u) : HasSmallCoefficients (E.comp u) := let ⟨w, l, F, e⟩ := a; ⟨w, l, F.comp u, by rw [e, mul_comp, C_comp]⟩
theorem IsFn.small (f : IsFn G ρ) {M : ℝ} (b : ∀ n R (D : ℕ), n ≤ D → R.natDegree ≤ D → ‖ρ n R‖ ≤ M * (D + 1) ^ 2) {n N D : ℕ} {R}
    (d : C ϖ ^ N ∣ R) (hn : n ≤ D) (hR : R.natDegree ≤ D) : ‖ρ n R‖ ≤ M * (D + 1) ^ 2 * ‖(ϖ : ℂ_[p])‖ ^ N := by
  obtain ⟨S, rfl⟩ := d
  rw [← C_pow] at *
  rw [f.smul, norm_mul, mul_comm, ← norm_pow, ← Subring.coe_pow]
  by_cases z : ϖ ^ N = 0
  · simp [z]
  rw [natDegree_C_mul z] at hR
  exact mul_le_mul_of_nonneg_right (b _ _ _ hn hR) (norm_nonneg _)
theorem lim (l : ‖(ϖ : ℂ_[p])‖ < 1) (M : ℝ) (c : ℕ) :
    Tendsto (fun N : ℕ => M * ((c * (N + 1) : ℕ) + 1 : ℝ) ^ 2 * ‖(ϖ : ℂ_[p])‖ ^ N) atTop (𝓝 0) := by
  have t := fun k => tendsto_pow_const_mul_const_pow_of_abs_lt_one k ((abs_norm _).trans_lt l)
  have := (((t 2).const_mul (M * c ^ 2)).add ((t 1).const_mul (M * 2 * c * (c + 1)))).add ((t 0).const_mul (M * (c + 1) ^ 2))
  simp only [mul_zero, add_zero] at this
  refine this.congr fun N => ?_
  push_cast; ring
theorem IsFn.summable_functional_of_dvd (f : IsFn G ρ) (b : Bd ρ) (l : ‖(ϖ : ℂ_[p])‖ < 1) {I : Type} (w : I → ℕ) (hw : Tendsto w cofinite atTop) (n : I → ℕ) (R : I → (O p)[X])
    (c : ℕ) (hc : ∀ i, C ϖ ^ w i ∣ R i ∧ n i ≤ c * (w i + 1) ∧ (R i).natDegree ≤ c * (w i + 1)) :
    Summable fun i => ρ (n i) (R i) := by
  obtain ⟨M, -, b⟩ := b
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun i => f.small b (hc i).1 (hc i).2.1 (hc i).2.2) ((lim l M c).comp hw))
theorem IsFn.summable_padic_series_terms (f : IsFn G ρ) (b : Bd ρ) (hE : HasSmallCoefficients E) (a : ℕ → O p) (n R) :
    Summable fun k => a k * ρ (n + k) (R * E ^ k) := by
  obtain ⟨ϖ, l, hE⟩ := hE
  simp only [← f.smul]
  refine f.summable_functional_of_dvd b l id (Nat.cofinite_eq_atTop ▸ tendsto_id) _ _ (n + 1 + R.natDegree + E.natDegree) fun k =>
    ⟨((pow_dvd_pow_of_dvd hE k).mul_left _).mul_left _, by simp only [id]; nlinarith [Nat.zero_le (k * (n + R.natDegree + E.natDegree))],
    (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)⟩
  have := natDegree_pow_le (p := E) (n := k)
  simp only [id]; nlinarith [Nat.zero_le (k * (n + 1 + R.natDegree))]
theorem binomial_coeff_zero (n) : bo (p := p) n 0 = 1 := by rw [bo, Ke.binomialTerm_zero, map_one]
theorem binomialCoeff_succ (n k) : bo (p := p) n (k + 1) = bo (n + 1) k + bo (n + 1) (k + 1) := by rw [bo, Ke.binomial_succ_pascal, map_add]; rfl
theorem binomial_coeff_recurrence₂ (h2 : p ≠ 2) (n k : ℕ) : 2 * (k + 1) * ((bo n (k + 1) : O p) : ℂ_[p]) = -(2 * n + 1) * (bo (n + 1) k : O p) ∧
    (2 * n + 1) * ((bo (n + 1) k : O p) : ℂ_[p]) = (2 * n + 1 + 2 * k) * (bo n k : O p) := by
  have q := congrArg ((O p).subtype.comp ι) (hf_eq h2)
  have a := congrArg ((O p).subtype.comp ι) (Ke.succ_mul_binomialTerm_succ (hf p) n k)
  have b := congrArg ((O p).subtype.comp ι) (Ke.succ_mul_binomial_succ (hf p) n k)
  simp only [map_mul, map_add, map_sub, map_neg, map_natCast, map_one, map_ofNat] at q a b
  change _ * ((bo n (k + 1) : O p) : ℂ_[p]) = _ * ((bo (n + 1) k : O p) : ℂ_[p]) at a
  change _ * ((bo n (k + 1) : O p) : ℂ_[p]) = _ * ((bo n k : O p) : ℂ_[p]) at b
  exact ⟨by linear_combination 2 * a - ((bo (n + 1) k : O p) : ℂ_[p]) * q,
    by linear_combination 2 * a - 2 * b + (((bo n k : O p) : ℂ_[p]) - (bo (n + 1) k : O p)) * q⟩

theorem hs_congr {u v : ℕ → ℂ_[p]} {a} (s : HasSum u a) (e : ∀ k, v k = u k) : HasSum v a := funext e ▸ s
theorem IsFn.sh (f : IsFn G ρ) (b : Bd ρ) (hE : HasSmallCoefficients E) (h2 : p ≠ 2) : IsFn (G + E) (sh E ρ) where
  add n R S := by
    simp only [K.sh, add_mul, f.add, mul_add]; exact (f.summable_padic_series_terms b hE _ _ _).tsum_add (f.summable_padic_series_terms b hE _ _ _)
  smul n c R := by simp only [K.sh, mul_assoc, f.smul, ← tsum_mul_left, mul_left_comm (c : ℂ_[p])]
  up n R := by
    have e : ∀ k, ρ (n + 1 + k) ((G + E) * R * E ^ k) = ρ (n + k) (R * E ^ k) + ρ (n + 1 + k) (R * E * E ^ k) := fun k => by
      rw [← f.up (n + k), add_right_comm n k, ← f.add]; congr 1; ring
    simp only [K.sh, e, mul_add]
    have e' : ∀ k, ρ (n + (k + 1)) (R * E ^ (k + 1)) = ρ (n + 1 + k) (R * E * E ^ k) := fun k => by congr 1 <;> ring
    rw [(f.summable_padic_series_terms b hE _ _ _).tsum_add (f.summable_padic_series_terms b hE _ _ _), (f.summable_padic_series_terms b hE _ n R).tsum_eq_zero_add,
      (f.summable_padic_series_terms b hE (bo n) n R).tsum_eq_zero_add]
    simp only [e', binomial_coeff_zero, binomialCoeff_succ n, add_assoc _ (tsum _)]
    rw [← (f.summable_padic_series_terms b hE (fun k => bo (n + 1) (k + 1)) _ _).tsum_add (f.summable_padic_series_terms b hE _ _ _)]
    congr 2; ext k; push_cast; ring
  ex n S := by
    have s1 := (f.summable_padic_series_terms b hE (bo (n + 1)) (n + 1) (S * derivative G)).hasSum.mul_left (2 * n + 1 : ℂ_[p])
    have s2 := (f.summable_padic_series_terms b hE (bo (n + 1)) (n + 1) (S * derivative E)).hasSum.mul_left (2 * n + 1 : ℂ_[p])
    have s3 : HasSum (fun k => -2 * ((bo n k : O p) * ρ (n + k) (S * derivative (E ^ k)))) _ :=
      (hasSum_nat_add_iff 1).1 (hs_congr s2 fun k => by
        have := (binomial_coeff_recurrence₂ h2 n k).1
        rw [derivative_pow_succ, show S * (C ((k : O p) + 1) * E ^ k * derivative E) = C ((k : O p) + 1) * (S * derivative E * E ^ k) by ring,
          f.smul, show n + (k + 1) = n + 1 + k by ring]
        push_cast
        linear_combination ρ (n + 1 + k) (S * derivative E * E ^ k) * -this)
    have z : ρ n 0 = 0 := by simpa using f.smul n 0 0
    have s4 := (s1.add s3).unique (hs_congr ((f.summable_padic_series_terms b hE (bo n) n (derivative S)).hasSum.mul_left 2) fun k => by
      have e := f.ex (n + k) (S * E ^ k)
      have e1 := (binomial_coeff_recurrence₂ h2 n k).2
      rw [derivative_mul, f.add, add_right_comm n k, mul_right_comm S] at e
      push_cast at e
      linear_combination -((bo n k : O p) : ℂ_[p]) * e + ρ (n + 1 + k) (S * derivative G * E ^ k) * e1)
    simp only [K.sh, derivative_add, mul_add S, add_mul (S * _), f.add, mul_add ((bo _ _ : O p) : ℂ_[p])]
    rw [(f.summable_padic_series_terms b hE _ _ _).tsum_add (f.summable_padic_series_terms b hE _ _ _), ← s4]
    simp [z, mul_add]

theorem odd_p (h2 : p ≠ 2) : p = 2 * (p / 2) + 1 := by have := hp.out.eq_two_or_odd; omega
theorem IsFn.pw (f : IsFn G ρ) (m : ℕ) : IsFn (G ^ (2 * m + 1)) (pw m ρ) where
  add _ := f.add _
  smul _ := f.smul _
  up n R := by unfold K.pw; rw [← f.functional_add_pow_mul ((2 * m + 1) * n + m) (2 * m + 1) R]; congr 1; ring
  ex n S := by
    unfold K.pw
    rw [f.ex, ← f.functional_add_pow_mul _ (2 * m), derivative_pow_succ, show S * (C (((2 * m : ℕ) : O p) + 1) * G ^ (2 * m) * derivative G) =
      C (((2 * m : ℕ) : O p) + 1) * (G ^ (2 * m) * (S * derivative G)) by ring, f.smul,
      show (2 * m + 1) * n + m + 1 + 2 * m = (2 * m + 1) * (n + 1) + m by ring]
    generalize ρ _ _ = y
    rw [Subring.coe_add, Subring.coe_natCast, Subring.coe_one]; push_cast; ring
theorem Bd.pw (b : Bd ρ) (m : ℕ) : Bd (pw m ρ) := by
  obtain ⟨M, M0, b⟩ := b
  refine ⟨M * (2 * m + 1) ^ 2, by positivity, fun n R D hn hR => (b _ R ((2 * m + 1) * D + m) ?_ ?_).trans ?_⟩
  · exact add_le_add (Nat.mul_le_mul_left _ hn) le_rfl
  · nlinarith [Nat.zero_le (m * D)]
  · rw [mul_assoc, ← mul_pow]; push_cast; gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) m]
theorem IsFn.pull (f : IsFn Q ρ) (b : Bd ρ) (h2 : p ≠ 2) {m : ℕ} {Q' u : (O p)[X]} (s : HasSmallCoefficients (Q'.comp u - Q ^ (2 * m + 1))) : IsFn Q' (pull m Q Q' u ρ) := by
  have g := (f.pw m).sh (b.pw m) s h2
  rw [add_sub_cancel] at g
  refine ⟨fun n R S => ?_, fun n c R => ?_, fun n R => ?_, fun n S => ?_⟩ <;> unfold K.pull
  · rw [add_comp, mul_add, g.add]
  · rw [mul_comp, C_comp, mul_left_comm, g.smul]
  · rw [mul_comp, mul_left_comm, g.up]
  · have := g.ex n (S.comp u)
    rwa [derivative_comp, derivative_comp, mul_left_comm (S.comp u), ← mul_comp] at this

end MumfordTateTateForms.LG.Sd.K
