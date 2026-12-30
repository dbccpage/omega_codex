import Gln.ForMathlib.NumberField.Order

open Module Function Real IsDedekindDomain

namespace NumberField

noncomputable def logRootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  log |(discr K : ℝ)| / finrank ℚ K

noncomputable def logDegreeRootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  8 * (1 + log (finrank ℚ K)) + logRootDiscr K

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

variable (K)

theorem finrank_mul_logRootDiscr : finrank ℚ K * logRootDiscr K = log |(discr K : ℝ)| :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')

theorem log_abs_discr_nonneg : 0 ≤ log |(discr K : ℝ)| := by
  simpa using log_intCast_nonneg (discr K)

theorem logRootDiscr_nonneg : 0 ≤ logRootDiscr K :=
  div_nonneg (log_abs_discr_nonneg K) (Nat.cast_nonneg _)

theorem logRootDiscr_le_log_abs_discr : logRootDiscr K ≤ log |(discr K : ℝ)| :=
  div_le_self (log_abs_discr_nonneg K) (Nat.one_le_cast.mpr finrank_pos)

theorem exp_logRootDiscr_le_natAbs_discr : exp (logRootDiscr K) ≤ (discr K).natAbs := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← le_log_iff_exp_le (by simpa using discr_ne_zero K)]
  exact logRootDiscr_le_log_abs_discr K

@[simp] theorem logRootDiscr_rat : logRootDiscr ℚ = 0 := by
  simp [logRootDiscr]

theorem one_le_logDegreeRootDiscr : 1 ≤ logDegreeRootDiscr K := by
  rw [logDegreeRootDiscr]
  linarith [log_natCast_nonneg (finrank ℚ K), logRootDiscr_nonneg K]

theorem logRootDiscr_le_logDegreeRootDiscr : logRootDiscr K ≤ logDegreeRootDiscr K :=
  le_add_of_nonneg_left (by positivity)

theorem one_le_one_add_log_finrank : 1 ≤ 1 + log (finrank ℚ K) :=
  le_add_of_nonneg_right (log_natCast_nonneg _)

theorem one_add_log_finrank_le : 1 + log (finrank ℚ K) ≤ finrank ℚ K := by
  linarith [log_le_sub_one_of_pos (Nat.cast_pos.2 (finrank_pos (R := ℚ) (M := K)))]

noncomputable def degreeDiscrError (B : ℕ) : ℝ := (1 + log (finrank ℚ K)) ^ B + logRootDiscr K

theorem one_add_log_pow_le_degreeDiscrError (B : ℕ) :
    (1 + log (finrank ℚ K)) ^ B ≤ degreeDiscrError K B :=
  le_add_of_nonneg_right (logRootDiscr_nonneg K)

theorem one_le_degreeDiscrError (B : ℕ) : 1 ≤ degreeDiscrError K B :=
  (one_le_pow₀ (one_le_one_add_log_finrank K)).trans (one_add_log_pow_le_degreeDiscrError K B)

theorem degreeDiscrError_mono : Monotone (degreeDiscrError K) :=
  fun _ _ le ↦ add_le_add_left (pow_le_pow_right₀ (one_le_one_add_log_finrank K) le) _

variable {K} in
theorem mul_add_degreeDiscrError_mono {H : ℝ} {A B M : ℕ} (hH : 0 ≤ H) (hA : A ≤ M) (hB : B ≤ M) :
    A * (H + degreeDiscrError K B) ≤ M * (H + degreeDiscrError K M) := by
  have := one_le_degreeDiscrError K B
  gcongr
  exact degreeDiscrError_mono K hB

theorem logDegreeRootDiscr_le_mul_degreeDiscrError {B : ℕ} (hB : 0 < B) :
    logDegreeRootDiscr K ≤ 8 * degreeDiscrError K B := by
  grw [logDegreeRootDiscr, degreeDiscrError, ← le_self_pow₀ (one_le_one_add_log_finrank K) hB.ne']
  linarith [logRootDiscr_nonneg K]

theorem degreeDiscrError_le (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B + logRootDiscr K := by
  grw [degreeDiscrError, one_add_log_finrank_le]

theorem degreeDiscrError_le_pow_mul_one_add (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B * (1 + logRootDiscr K) := by
  grw [degreeDiscrError_le, mul_one_add, ← le_mul_of_one_le_left (logRootDiscr_nonneg K)
    (one_le_pow₀ (mod_cast finrank_pos))]

theorem degreeDiscrError_le_finrank_pow_mul (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B * (1 + log |(discr K : ℝ)|) := by
  grw [degreeDiscrError_le_pow_mul_one_add, logRootDiscr_le_log_abs_discr]

theorem degreeDiscrError_le_pow_mul (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B * logDegreeRootDiscr K := by
  grw [degreeDiscrError_le_pow_mul_one_add, logDegreeRootDiscr]
  gcongr
  linarith [log_natCast_nonneg (finrank ℚ K)]

theorem mul_degreeDiscrError_le (B : ℕ) :
    B * degreeDiscrError K B ≤ (finrank ℚ K + 2 : ℝ) ^ (2 * B) * (logRootDiscr K + 1) := by
  have := logRootDiscr_nonneg K
  have B_le : (B : ℝ) ≤ (finrank ℚ K + 2) ^ B := mod_cast (Nat.lt_pow_self (by omega)).le
  rw [two_mul, pow_add, mul_assoc, add_comm _ 1]
  grw [degreeDiscrError_le_pow_mul_one_add]
  gcongr
  linarith

theorem logDegreeRootDiscr_le_mul :
    logDegreeRootDiscr K ≤ 8 * (finrank ℚ K * (1 + log |(discr K : ℝ)|)) := by
  grw [logDegreeRootDiscr_le_mul_degreeDiscrError K one_pos, degreeDiscrError_le_finrank_pow_mul,
    pow_one]

theorem exp_logDegreeRootDiscr_le :
    exp (logDegreeRootDiscr K) ≤ ((3 * finrank ℚ K) ^ 8 * (discr K).natAbs : ℕ) := by
  grw [logDegreeRootDiscr, exp_add, exp_logRootDiscr_le_natAbs_discr, ← Nat.cast_ofNat, exp_nat_mul,
    exp_add,
    exp_log (mod_cast finrank_pos), exp_one_lt_three]
  simp

end NumberField

namespace IntermediateField

open NumberField

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {K L M : IntermediateField ℚ Ω} [NumberField K]
  [NumberField L] [NumberField M] {d d' : ℕ} {ε ε' : ℝ}

variable (K L d ε) in
structure IsBoundedExtension : Prop where
  le : K ≤ L
  finrank_le : finrank ℚ L ≤ d * finrank ℚ K
  logRootDiscr_le : logRootDiscr L ≤ logRootDiscr K + ε

theorem IsBoundedExtension.mono (h : K.IsBoundedExtension L d ε) (hd : d ≤ d') (hε : ε ≤ ε') :
    K.IsBoundedExtension L d' ε' :=
  ⟨h.le, by grw [h.finrank_le, hd], by grw [h.logRootDiscr_le, hε]⟩

theorem IsBoundedExtension.trans (h : K.IsBoundedExtension L d ε)
    (h' : L.IsBoundedExtension M d' ε') :
    K.IsBoundedExtension M (d' * d) (ε + ε') :=
  ⟨h.le.trans h'.le, by grw [h'.finrank_le, h.finrank_le, mul_assoc],
    by grw [h'.logRootDiscr_le, h.logRootDiscr_le, add_assoc]⟩

end IntermediateField
