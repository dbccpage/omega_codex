import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part06

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Cu
theorem Cv2.mono {K τ : Type} [Field K] {W : LeveledPartitionPartyModel K} {z : (τ → ℤ) → W.M.F} {ν i ε ε' R} (h : Cv2 z ν i ε R) (l : ε ≤ ε') : Cv2 z ν i ε' R :=
  fun m m' θ η a b => (h m m' θ η a b).trans (by linarith)
theorem num {t N M L J : ℝ} {w c j : ℕ} (t5 : 5 ≤ t) (N0 : 0 ≤ N) (M0 : 0 ≤ M) (L0 : 0 ≤ L) (hN : N ≤ t) (hM : M + 1 ≤ t ^ 3) (hL : L ≤ t) (hJ : 32 * J ≤ t)
    (jw : j ≤ w) : 2 * N * (2 * M * ((M + 1) ^ w * t⁻¹ ^ (c + 3 * w + 6)) + 32 * (J * (M + 1) ^ (j - 1) * L) / t ^ (c + 3 * w + 6) + t⁻¹ ^ (c + 3 * w + 6)) ≤ t⁻¹ ^ c := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have t3 : 1 ≤ t ^ 3 := one_le_pow₀ t1
  have a : (M + 1) ^ w ≤ (t ^ 3) ^ w := by gcongr
  have a' : (M + 1) ^ (j - 1) ≤ (t ^ 3) ^ w := (pow_le_pow_right₀ (by linarith) (by omega)).trans a
  have e : t⁻¹ ^ c = t ^ 3 * (t ^ 3 * (t ^ 3) ^ w * t⁻¹ ^ (c + 3 * w + 6)) := by rw [inv_pow, inv_pow]; field_simp; ring
  rw [div_eq_mul_inv, ← inv_pow, e]
  have y0 : 0 ≤ t⁻¹ ^ (c + 3 * w + 6) := by positivity
  have B1 : 1 ≤ (t ^ 3) ^ w := one_le_pow₀ t3
  generalize t⁻¹ ^ (c + 3 * w + 6) = y at *
  generalize (t ^ 3) ^ w = B at *
  have b₁ : M * ((M + 1) ^ w * y) ≤ t ^ 3 * B * y := by rw [mul_assoc]; gcongr; linarith
  have b₂ : 32 * (J * (M + 1) ^ (j - 1) * L) * y ≤ t ^ 3 * B * y := by
    calc _ = 32 * J * L * 1 * (M + 1) ^ (j - 1) * y := by ring
      _ ≤ t * t * t * B * y := by gcongr
      _ = _ := by ring
  have b₃ : y ≤ t ^ 3 * B * y := le_mul_of_one_le_left y0 (one_le_mul_of_one_le_of_one_le t3 B1)
  calc _ ≤ 2 * N * (4 * (t ^ 3 * B * y)) := by gcongr; linarith
    _ = 8 * N * (t ^ 3 * B * y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg t0.le (show 0 ≤ t * t - 8 by nlinarith)]) (y0.trans b₃)
end Cu
open Cu
theorem moduleCurveBound_of_lines (hT : BasicLawsStatement) (hZ : JetSumStatement) (hL : JetLineStatement) : JetModuloSmallSubspaceStatement := fun w c => by
  obtain ⟨k, hk⟩ : ∃ k, k = c + 3 * w + 6 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ := hL w k
  refine ⟨C + 4 * k + 5 + 32 * w, fun p _ _ W 𝒥 t a b cn ht hp ha τ _ 𝓜 D j ν i G hτ lo hD jw hν νp hi u r r0 => ?_⟩
  have T := hT _ W
  have Z := hZ.2 p w W 𝒥 a b
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  have jw' : (j : ℝ) ≤ w := by exact_mod_cast jw
  have hw : 32 * (w : ℝ) + 5 + C ≤ (C + 4 * k + 5 + 32 * w : ℕ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
  have C0 : (0 : ℝ) ≤ C := C.cast_nonneg
  have t1 : 1 ≤ t := by linarith
  have t0 : 0 < t := by linarith
  have pw : t ^ (C + 4 * k + 5) ≤ t ^ (C + 4 * k + 5 + 32 * w) := pow_le_pow_right₀ t1 (by omega)
  have pC : t ^ C ≤ t ^ (C + 4 * k + 5 + 32 * w) := pow_le_pow_right₀ t1 (by omega)
  by_cases z : ∀ s, zj 𝒥 a b j G s = zj 𝒥 a b j G 0
  · intro m m' θ η bj _
    rw [funext fun x => z (m.w x), funext fun x => z (m'.w x)]
    exact (matrixDistance_const T bj _).trans_le (by positivity)
  have D0 : D ≠ 0 := fun e => z fun s => congrArg (zt 𝒥 a b _) (funext fun α => funext fun ω => Finset.sum_congr rfl fun m _ => by
    simp [show ∀ v, m.1 v = 0 from fun v => Nat.le_zero.1 (e ▸ hD _ m.2 v)])
  have b1 : 1 ≤ b := by_contra fun n => z fun s => 𝒥.modp _ _ _ (uf (Z.jet G j s s lo u jw).1) (uf (Z.jet G j 0 s lo u jw).1) fun α l x h => by
    obtain ⟨h, h', -⟩ := (ite_ne_right_iff.1 h).1
    exact (n (((one_le_pow₀ t1).trans (ha.trans h)).trans h'.le)).elim
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero D0
  have tC : 1 ≤ b * t ^ C := one_le_mul_of_one_le_of_one_le b1 (one_le_pow₀ t1)
  obtain ⟨ν', n₁, n₂⟩ : ∃ ν' : ℕ, b * t ^ C ≤ ν' ∧ ν' ≤ 2 * (b * t ^ C) := ⟨_, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans tC)]⟩
  have big : D * (b * t ^ C) * (t ^ 5 * (t ^ k) ^ 4) ≤ ν := le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left pw (by positivity)).trans hν)
  have tk : 1 ≤ (t ^ k) ^ 4 := one_le_pow₀ (one_le_pow₀ t1)
  have t5 : 2 ≤ t ^ 5 * (t ^ k) ^ 4 := le_trans (by linarith [le_self_pow₀ t1 (show 5 ≠ 0 by norm_num)]) (le_mul_of_one_le_right (by positivity) tk)
  have b2 : D * (b * t ^ C) * 2 < p := ((mul_le_mul_of_nonneg_left t5 (by positivity)).trans big).trans_lt (by exact_mod_cast νp)
  have s2 : 2 ^ (Nat.log 2 D + 1) ≤ 2 * D := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 D0)
  have s3 : ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ 2 * t := by
    have : (2 : ℝ) ^ (Nat.log 2 D + 1) ≤ p := le_trans (by exact_mod_cast s2) (show 2 * (D : ℝ) ≤ p by nlinarith)
    have := (Real.log_pow _ _).symm.trans_le ((Real.log_le_log (by positivity) this).trans hp)
    nlinarith [Real.log_two_gt_d9, (Nat.log 2 D + 1).cast_nonneg (α := ℝ)]
  have h₁ := cv_one T Z lo jw u (fun m h v => (hD m h v).trans_lt (Nat.lt_pow_succ_log_self one_lt_two D)) s2 rfl le_rfl (ν' := ν') (i := i)
    (by exact_mod_cast show (ν' : ℝ) < p by nlinarith) (by positivity) (fun j jw E E' u => hC p W 𝒥 t a b cn (by linarith) hp (pC.trans ha) j ν' i E E' jw n₁
      (by exact_mod_cast show (ν' : ℝ) < p by nlinarith) ((mul_le_mul_of_nonneg_left pC i.cast_nonneg).trans hi) u) (pow_pos t0 k)
  have hM : ((card τ * (w + (Nat.log 2 D + 1)) : ℕ) : ℝ) + 1 ≤ t ^ 3 := by
    rw [Nat.cast_mul, Nat.cast_add]
    have := mul_le_mul hτ (show (w : ℝ) + (Nat.log 2 D + 1 : ℕ) ≤ 3 * t by linarith) (by positivity) t0.le
    nlinarith [mul_le_mul_of_nonneg_left (show 5 ≤ t by linarith) (mul_self_nonneg t)]
  generalize card τ * (w + (Nat.log 2 D + 1)) = M at h₁ hM
  refine Cv2.mono (polyJetSum_moduleCurveBound_of_line T Z lo u jw νp (line_of_moduleCurveBound (ch νp) h₁ (η := ((t ^ k)⁻¹ ^ 2) ^ 2) ?_) r0) (add_le_add ?_ ?_)
  · rw [← pow_mul, inv_pow, le_inv_mul_iff₀ (by positivity)]
    push_cast
    calc _ ≤ (t ^ k) ^ (2 * 2) * (t * (t ^ 3 * (2 * (b * t ^ C) * (2 * D)))) := by gcongr; linarith
      _ = D * (b * t ^ C) * (4 * t ^ 4 * (t ^ k) ^ 4) := by ring
      _ ≤ D * (b * t ^ C) * (t * t ^ 4 * (t ^ k) ^ 4) := by gcongr; linarith
      _ ≤ _ := le_trans (le_of_eq (by ring)) (big.trans (le_add_of_nonneg_right zero_le_one))
  · rw [Real.sqrt_sq (by positivity), sq, mul_inv_cancel_left₀ (by positivity), ← inv_pow, hk]
    push_cast
    exact num (by linarith) (Nat.cast_nonneg _) M.cast_nonneg (Real.log_natCast_nonneg p) hτ hM hp (by linarith) jw
  · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add_one, ← mul_assoc, ← mul_assoc]
    have := Real.log_natCast_nonneg p
    gcongr; linarith
theorem curveBound_of_lines (hT : BasicLawsStatement) (hZ : JetSumStatement) (hL : JetLineStatement) : JetWindowStatement := (moduleCurveBound_of_lines hT hZ hL).cv

end JetModuleSystems.U
