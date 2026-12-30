import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.LevelChoice
import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.Transfer
import Gln.GaussianModel.FiniteCovers.CostFunction.UnitStrip

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Plane.Band Entropy Real Cost Cost.Tests Generic.Tests Matrix

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} [P.HasInfinity] (T : Target P) (G : Gauss P.c.C)
  [Fact (G.sites ⊆ P.sitesᶜ)] {F : Isolation.Coef Z}

set_option maxHeartbeats 600000 in
theorem testFunctionsTwist_of_isPolynomial (poly : F.IsPolynomial P.ι) (a1 : 1 ≤ F.a) : TestFunctionsTwist T G F := by
  obtain ⟨κ₀, crown⟩ := crown G T a1
  obtain ⟨C, finish⟩ := finish G T F.a F.D
  obtain ⟨C₁, poly⟩ := T.isPolynomial poly zero_le_one
  obtain ⟨J, hJ⟩ : ∃ J, J = (8 * (36 * 3 + 5) + 2) * 2 := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (2 * κ₀), eventually_ge_atTop (F.D * (4 * J)), eventually_ge_atTop 1] with κ k₁ k₂ k₃ A ε εp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 + 2 * F.a * κ * A := ⟨_, rfl⟩
  let s := √((Fintype.card (Coord F.a) + 1) * B)
  have sp : 0 < s := by simp only [s, hB]; positivity
  obtain ⟨δ, δm, δε⟩ : ∃ δ ∈ Ioc (0 : ℝ) (1 / 2), s * (275 * (515 * (2 * δ))) ≤ ε / 2 :=
    ⟨min (ε / s / 1000000) (1 / 2), ⟨by positivity, min_le_right ..⟩, by grw [min_le_left]; field_simp; norm_num⟩
  have δp := δm.1
  obtain ⟨c, c1, crown⟩ := crown (A + 1) δ δm
  obtain ⟨R, last⟩ := exists_boundedHeightApproximants T (s * (C * c)) εp
  have lim : Tendsto (fun n : ℕ => n ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  use R
  filter_upwards [lim.eventually crown, lim.eventually finish, eventually_ge_atTop (C₁ + F.D + 400), Tests.eventually_log_le (4 * J) 1, eventually_le_log B,
    eventually_le_log (2 * (2 * (carry Unit (Coord F.a) (50 * exp (1 / 2) ^ (2 * F.a)) + carry Unit (Fin F.D) 15)) / (515 * (2 * δ)) ^ 2)]
    with n crown finish big Jn Bn δn t nt tn M v size u u0
  have np : 0 < n := by omega
  have lp : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  have t1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 (Nat.cast_pos.1 (pos_of_mul_pos_right (lp.trans_le nt) A.cast_nonneg))
  have l₁ : log n ≤ logb 2 n := le_div_self lp.le (by positivity) (by linarith [log_two_lt_d9])
  have l₂ : logb 2 n ≤ 2 * log n := by grw [logb, ← (by linarith [log_two_gt_d9] : 1 / 2 ≤ log 2)]; linarith
  have e₁ : F.a * κ * logb 2 n ≤ (t + extra F.a κ n : ℕ) := Nat.ceil_le.1 (Nat.le_add_left ..)
  have e₂ : (t + extra F.a κ n : ℕ) ≤ B * t := by
    grw [Nat.cast_add, extra, Nat.ceil_lt_add_one (mul_nonneg (by positivity) (by linarith)), l₂, nt, hB]; linarith
  generalize t + extra F.a κ n = t' at *
  have e₃ (k : ℕ) (l : k ≤ κ) : k * log n ≤ t' := by grw [← e₁, ← l₁, ← a1, l]; simp
  have : NeZero ((n ^ 2) ^ J) := ⟨by positivity⟩
  have lq : logb 2 ((n ^ 2) ^ J : ℕ) ≤ 4 * J * log n := by push_cast; grw [logb_pow, logb_pow, l₂]; push_cast; linarith
  have guard : given id (high ((n ^ 2) ^ J) : Guarded F.D (4 ^ n) ((n ^ 2) ^ J) → _) ≤ t' := by
    grw [given_high_le (by positivity), lq, ← e₃ _ k₂]; push_cast; linarith
  obtain ⟨ne, Ω, _, _, l, d, h⟩ := crown (ξ := κ * log n) (t := t') (e := (n ^ κ) ^ F.a) (by grw [← k₁]; push_cast; rw [log_pow]; push_cast; linarith)
    (by rw [exp_nat_mul, exp_log (by positivity)]; simp)
    ((Nat.cast_le (α := ℝ)).1 ((logb_le_logb one_lt_two (by positivity) (by positivity)).1 (by simpa [logb_pow, mul_assoc] using e₁)))
    (by grw [← Nat.le_self_pow two_ne_zero n, e₂, Bn, tn, pow_succ']) (4 ^ n * (n ^ 2) ^ J) (high ((n ^ 2) ^ J) : Guarded F.D (4 ^ n) ((n ^ 2) ^ J) → _)
  obtain ⟨o, get⟩ := exists_lens F.D (4 ^ n) ((n ^ 2) ^ J)
  obtain ⟨M, rfl⟩ := M.exists_extend (l.trans (outer o))
  obtain ⟨Y, d₀, h⟩ := h M
  have fg := h.forgets
  rw [← pow_mul _ 36] at fg
  obtain ⟨Y, ch, nY, f⟩ := finish (v := fun z => F.M (z * u)⁻¹ *ᵥ v) h (fg.blurred_pow (dvd_mul_left ..) (by positivity) (by
      rw [Nat.cast_mul, logb_mul (by positivity) (by positivity), show (4 ^ n : ℕ) = 2 ^ (2 * n) by rw [pow_mul]; rfl, Nat.cast_pow 2, logb_pow,
        Nat.cast_two, logb_self_eq_one one_lt_two]
      grw [lq, ← pow_one (log n), Jn, (by omega : F.D ≤ n)]; norm_cast
      calc _ ≤ n * n * (n * n) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by nlinarith only [big])
        _ = _ := by ring) (by rw [← pow_mul, ← hJ]; simp)) get
    (fun j => by
      have q : (((n ^ 2) ^ J : ℕ) : ℝ) ≤ 2 ^ n := (logb_le_logb one_lt_two (by positivity) (by positivity)).1 (lq.trans (by simpa [logb_pow] using Jn))
      generalize (n ^ 2) ^ J = w at q ⊢
      have := poly (m := n ^ 2) np (by rw [sq]; gcongr; omega) u⁻¹ (by simp [u0]) (c := Pi.single j (-w * 2 ^ n)) (v := v) fun i k => by
        have a : |v k| ≤ 2 ^ n := (norm_le_pi_norm v k).trans (size.trans (by
          rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le one_le_two (div_le_self (by simp) (by simp))))
        have b : |(Pi.single j (-w * 2 ^ n) : Fin F.D → ℝ) i| ≤ w * 2 ^ n := by rw [Pi.single_apply]; split_ifs <;> simp [abs_mul]
        grw [abs_mul, a, b, q, ← mul_pow, ← mul_pow]; norm_num
      simpa only [single_dotProduct, _root_.mul_inv_rev, mul_assoc] using this)
    ne c1 (inv_nonneg.2 (sqrt_nonneg _)) (unitOf_le (by positivity) ((div_le_iff₀ (by positivity)).1 (δn.trans (by simpa using e₃ 1 k₃))))
    (unitOf_le zero_le_one (by linarith))
  have H := le_entropy F.a t' (high ((n ^ 2) ^ J) : Guarded F.D (4 ^ n) ((n ^ 2) ^ J) → _)
  obtain ⟨σ, σ0, σs, e⟩ : ∃ σ, 0 ≤ σ ∧ σ ≤ s ∧ σ * unitOf F.a t' (high ((n ^ 2) ^ J) : Guarded F.D (4 ^ n) ((n ^ 2) ^ J) → _) = (√t)⁻¹ :=
    ⟨_, by positivity, inv_mul_le_of_le_mul₀ (sqrt_nonneg _) sp.le (by
      rw [← sqrt_mul t.cast_nonneg]; exact sqrt_le_sqrt (by grw [guard, e₂]; linarith)),
      mul_inv_cancel_right₀ (sqrt_pos.2 (lp.trans_le (le_trans (by simpa using e₃ 1 k₃) H))).ne' _⟩
  have le := mul_le_mul_of_nonneg_right σs ((sqrt_nonneg _).trans nY)
  refine last (ch.smul σ0 |>.mono le) (by grw [GaussianFoundations.Flag.norm_smul _ σ0, nY, le]) ?_
  convert (f.smul σ0).mono (le_trans (by gcongr) δε) using 3
  rw [← e]; exact (GaussianFoundations.Flag.smul_smul _ σ0 (inv_nonneg.2 (sqrt_nonneg _))).symm

end FiniteCoverTheory.Generic
