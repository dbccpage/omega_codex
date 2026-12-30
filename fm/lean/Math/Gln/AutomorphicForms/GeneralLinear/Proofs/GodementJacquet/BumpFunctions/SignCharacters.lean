import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.BigBruhatCell

open Matrix Complex

namespace GeneralLinearForms.GodementJacquet.BigCellBumpFunction

noncomputable def ch (e : ℕ) (a : ℂ) (s : ℝ) : ℂ := ((SignType.sign s : ℝ) : ℂ) ^ e * exp (a * Real.log s)

theorem signCharacter_mul (e : ℕ) (a : ℂ) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) : ch e a (s * t) = ch e a s * ch e a t := by
  unfold ch
  rw [sign_mul, SignType.coe_mul, ofReal_mul, mul_pow, Real.log_mul hs ht, ofReal_add, mul_add, exp_add]
  ring

theorem signCharacter_one (e : ℕ) (a : ℂ) : ch e a 1 = 1 := by
  simp [ch]

theorem character_mul_norm_rpow_eq_signCharacter (c : ℕ × ℂ) (ρ : ℝ) (t : ℝˣ) :
    realQuasiCharacter₂ c t * ((‖(t : ℝ)‖ ^ ρ : ℝ) : ℂ) = ch c.1 (c.2 + ρ) t.val := by
  have ht : 0 < |(t : ℝ)| := abs_pos.mpr t.ne_zero
  unfold realQuasiCharacter₂ ch
  rw [Real.norm_eq_abs, Real.rpow_def_of_pos ht, Real.log_abs, ofReal_exp, mul_assoc, ← exp_add]
  congr 2
  push_cast; ring

theorem contDiffAt_signCharacter (e : ℕ) (a : ℂ) {s : ℝ} (hs : s ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (ch e a) s := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => ((SignType.sign x : ℝ) : ℂ) ^ e) s := by
    rcases hs.lt_or_gt with h | h
    · apply contDiffAt_const (c := ((SignType.sign s : ℝ) : ℂ) ^ e).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds h] with x hx
      simp [sign_neg hx, sign_neg h]
    · apply contDiffAt_const (c := ((SignType.sign s : ℝ) : ℂ) ^ e).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds h] with x hx
      simp [sign_pos hx, sign_pos h]
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => exp (a * Real.log x)) s := by
    have hl : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => ((Real.log x : ℝ) : ℂ)) s :=
      ofRealCLM.contDiff.contDiffAt.comp s (Real.contDiffAt_log.mpr hs)
    exact contDiff_exp.contDiffAt.comp s (contDiffAt_const.mul hl)
  exact h1.mul h2

section
variable {n : ℕ}

noncomputable def bp (η : ℝ) (x : Mx n ℝ) : ℝ :=
  Real.smoothTransition (1 - (∑ a, ∑ b, (x a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b) ^ 2) / η ^ 2)

theorem contDiff_bp₂ (η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bp (n := n) η) := by
  unfold bp
  apply Real.smoothTransition.contDiff.comp
  apply contDiff_const.sub
  apply ContDiff.div_const
  apply ContDiff.sum; intro a _
  apply ContDiff.sum; intro b _
  apply ContDiff.pow
  apply ContDiff.sub _ contDiff_const
  exact (contDiff_apply ℝ ℝ b).comp (contDiff_apply ℝ (Fin n → ℝ) a)

theorem bump_one₂ (η : ℝ) : bp (n := n) η (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  unfold bp
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_div, sub_zero]
  exact Real.smoothTransition.one_of_one_le le_rfl

theorem zero_le_bp (η : ℝ) (x : Mx n ℝ) : 0 ≤ bp η x := Real.smoothTransition.nonneg _

theorem abs_sub_one_lt_of_bp_ne_zero {η : ℝ} (hη : 0 < η) {x : Mx n ℝ} (h : bp η x ≠ 0) (a b : Fin n) :
    |x a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b| < η := by
  unfold bp at h
  set S := ∑ a, ∑ b, (x a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b) ^ 2 with hS
  have hlt : S < η ^ 2 := by
    by_contra hc
    rw [not_lt] at hc
    apply h
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    linarith
  have hab : (x a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b) ^ 2 ≤ S := by
    have h1 : (x a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b) ^ 2 ≤
        ∑ b', (x a b' - (1 : Matrix (Fin n) (Fin n) ℝ) a b') ^ 2 :=
      Finset.single_le_sum (f := fun b' => (x a b' - (1 : Matrix (Fin n) (Fin n) ℝ) a b') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ b', (x a b' - (1 : Matrix (Fin n) (Fin n) ℝ) a b') ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun a' => ∑ b', (x a' b' - (1 : Matrix (Fin n) (Fin n) ℝ) a' b') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    linarith
  exact abs_lt_of_sq_lt_sq (by linarith) hη.le

end

end GeneralLinearForms.GodementJacquet.BigCellBumpFunction
