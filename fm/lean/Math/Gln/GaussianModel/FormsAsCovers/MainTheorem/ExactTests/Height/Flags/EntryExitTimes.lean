import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.TubeCoordinates

noncomputable section
namespace FormsAsCovers.Summit.Height
open Grand Grand.Entry FormsAsCovers.Tests.Flat FormsAsCovers.Tube Set Filter Topology Real MeasureTheory WithLp FormsAsCovers.Infinity FormsAsCovers.Infinity.Deep
open FormsAsCovers.Infinity.Patch hiding bell
open Grand.BallForms (gauss)
open Matrix hiding vec
variable {n : ℕ}

def fall (x : ℝ) : ℝ := exp (-π * exp x ^ 2)

def lag : ℝ := (∫ x in Iic 0, 1 - fall x) - ∫ x in Ioi 0, fall x

theorem fall_le (x : ℝ) : |fall x| ≤ exp (-x) ∧ |1 - fall x| ≤ 4 * exp x := by
  have pos : 0 < fall x := exp_pos _
  have one : fall x ≤ 1 := exp_le_one_iff.2 (by simp; positivity)
  have low : -π * exp x ^ 2 + 1 ≤ fall x := add_one_le_exp _
  rw [abs_of_pos pos, abs_of_nonneg (sub_nonneg.2 one), exp_neg, ← one_div, le_div_iff₀' (exp_pos x)]
  refine ⟨by simpa [fall] using mul_exp_le (exp x), ?_⟩
  obtain le | le := le_total (exp x) 1
  · nlinarith [exp_pos x, pi_le_four, sq_nonneg (exp x)]
  · linarith

theorem integrable_fall (s t : ℝ) : IntegrableOn (fun x => fall (x + s)) (Ioi t) :=
  ((integrableOn_exp_neg_Ioi t).mul_const (exp (-s))).mono' (by unfold fall; fun_prop) (.of_forall fun x => (fall_le _).1.trans_eq (by rw [neg_add, exp_add]))

theorem integral_fall (s : ℝ) : |(∫ x in Ioi 0, fall (x + s)) + s + lag| ≤ 4 * exp s := by
  have cont : Continuous fall := by unfold fall; fun_prop
  have left t : IntegrableOn (1 - fall ·) (Iic t) := ((integrableOn_exp_Iic t).const_mul 4).mono' (by fun_prop) (.of_forall fun x => (fall_le x).2)
  have right t : IntegrableOn fall (Ioi t) := by simpa using integrable_fall 0 t
  have shift := (measurePreserving_add_right volume s).setIntegral_preimage_emb (measurableEmbedding_addRight s) fall (Ioi s)
  have a := intervalIntegral.integral_Iic_sub_Iic (left s) (left 0)
  have b := intervalIntegral.integral_Ioi_sub_Ioi' (right s) (right 0)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (cont.intervalIntegrable ..)] at a
  simp only [preimage_add_const_Ioi, sub_self, intervalIntegral.integral_const, smul_eq_mul] at shift a
  rw [show (∫ x in Ioi 0, fall (x + s)) + s + lag = ∫ x in Iic s, 1 - fall x by unfold lag; linarith, ← integral_exp_Iic, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := (1 - fall ·)) ((integrableOn_exp_Iic s).const_mul 4) (.of_forall fun x => (fall_le x).2)

theorem bell_eq {q : Matrix (Fin n) (Fin n) ℝ} {v} (p : 0 < v ⬝ᵥ q *ᵥ v) (x : ℝ) : bell q (exp x • v) = fall (x + log √(v ⬝ᵥ q *ᵥ v)) := by
  rw [bell, fall, exp_add, exp_log (sqrt_pos.2 p), mul_pow, sq_sqrt p.le, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring_nf

variable (n) in
theorem exists_abs_wave_sub_bell_le : ∃ C ≥ (0 : ℝ), ∀ {g : Label n} {H q q' : Matrix (Fin n) (Fin n) ℝ}, n * dist g std ≤ 8⁻¹ → (∀ v, comb g (H *ᵥ v) = v) → q.PosSemidef → q'.PosSemidef →
    √q.trace * √q'.trace ≤ 1 → ∀ k, |frequencyWeight₂ H q q' k - bell q' (k ᵥ* H)| ≤ C * (√q.trace * √q'.trace) ∧ |frequencyWeight₂ H q q' k| * √((k ᵥ* H) ⬝ᵥ q' *ᵥ (k ᵥ* H)) ≤ 1 + C := by
  obtain ⟨C, p, mom⟩ := exists_moment n 1
  refine ⟨8 * (n * (n * 2) * C), by positivity, fun {g H q q'} d inv h h' => ?_⟩
  obtain ⟨R, e, lR⟩ := exists_sqrt h'
  have lH := norm_vecMul_le d inv
  have lη (η : Euc (Fin n)) : ‖R (η.ofLp ᵥ* H)‖ ≤ n * (n * 2) * √q'.trace * ‖η‖ ^ 1 := by grw [lR, lH, norm_ofLp_le]; linarith
  have mean {f : Euc (Fin n) → ℝ} {A B : ℝ} (b : 0 ≤ B) (l : ∀ η, |f η| ≤ A + B * ‖R (η.ofLp ᵥ* H)‖) :
      |∫ η, f η ∂gauss q| ≤ A + B * (n * (n * 2) * C) * (√q.trace * √q'.trace) := by
    have i := ((integrable_norm_pow q 1).const_mul (n * (n * 2) * √q'.trace)).const_mul B
    refine (norm_integral_le_of_norm_le (f := f) ((integrable_const A).add i) (.of_forall fun η => (l η).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (lη η) b)))).trans ?_
    grw [integral_add' (integrable_const A) i, integral_const_mul, integral_const_mul, mom h]
    simp; linarith
  have i k : Integrable (fun η => bell q' ((η.ofLp + k) ᵥ* H)) (gauss q) := integrable_of_abs_le (by fun_prop) fun _ => abs_le_of_mem (bell_mem h' _)
  intro one k
  have c₀ : 0 ≤ n * (n * 2) * C := by positivity
  rw [e, sqrt_sq (norm_nonneg _)]
  constructor
  · have := mean (f := fun η => bell q' ((η.ofLp + k) ᵥ* H) - bell q' (k ᵥ* H)) (A := 0) (B := 8) (by simp) fun η => by
      grw [bell, bell, e, e, exp_sub_le]; simp [add_vecMul]
    rw [integral_sub (i k) (integrable_const _)] at this
    simpa [frequencyWeight₂] using this
  · rw [← abs_norm, ← abs_mul, frequencyWeight₂, ← integral_mul_const]
    refine (mean (A := 1) zero_le_one fun η => ?_).trans (by nlinarith)
    have a := mul_exp_le ‖R ((η.ofLp + k) ᵥ* H)‖
    have b : ‖R (k ᵥ* H)‖ ≤ ‖R ((η.ofLp + k) ᵥ* H)‖ + ‖R (η.ofLp ᵥ* H)‖ := by rw [add_vecMul, map_add]; exact norm_le_add_norm_add' ..
    obtain ⟨m, m'⟩ := bell_mem h' ((η.ofLp + k) ᵥ* H)
    rw [abs_norm, ← e, ← bell] at a
    rw [abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (R (η.ofLp ᵥ* H))]

variable (n) in
theorem exists_stay : ∃ C ≥ (0 : ℝ), ∀ {g : Label n} {H q q' : Matrix (Fin n) (Fin n) ℝ}, n * dist g std ≤ 8⁻¹ → (∀ v, comb g (H *ᵥ v) = v) → q.PosSemidef → q'.PosSemidef →
    ∀ L ≥ 0, √q.trace * √q'.trace ≤ exp (-L) → ∀ l s, √((int l ᵥ* H) ⬝ᵥ q' *ᵥ (int l ᵥ* H)) = exp s → -5 * L ≤ s →
      |stayOf H q q' l - ∫ x in Ioi 0, fall (x + s)| ≤ C * exp (-L / 2) := by
  obtain ⟨C, pC, wave'⟩ := exists_abs_wave_sub_bell_le n
  refine ⟨12 * (2 + C), by positivity, fun {g H q q'} d inv h h' L pL le l s eq low => ?_⟩
  have pos := sqrt_pos.1 (eq ▸ exp_pos s)
  have near x : ‖frequencyWeight₂ H q q' (exp x • int l) - fall (x + s)‖ ≤ (2 + C) * exp (-L / 2) * exp (-12⁻¹ * x) := by
    obtain ⟨a, b⟩ := wave' d inv h h' (le.trans (by simpa)) (exp x • int l)
    rw [smul_vecMul, bell_eq pos, eq, log_exp] at a
    rw [smul_vecMul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, sqrt_mul (mul_self_nonneg _), sqrt_mul_self (exp_pos x).le, eq, ← exp_add,
      ← le_div_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg] at b
    rw [mul_assoc, ← exp_add, norm_eq_abs]
    obtain lt | lt := le_total x (6 * L)
    · grw [a, le]; gcongr <;> linarith
    · grw [abs_sub, b, (fall_le _).1, ← add_one_mul]; gcongr ?_ * exp ?_ <;> linarith
  have bound := (integrableOn_exp_mul_Ioi (a := -12⁻¹) (by norm_num) 0).const_mul ((2 + C) * exp (-L / 2))
  have all := (bound.mono' (Measurable.aestronglyMeasurable (by unfold fall; fun_prop)) (.of_forall near)).add (integrable_fall s 0)
  simp only [Pi.add_def, sub_add_cancel] at all
  rw [stayOf, ← integral_sub all (integrable_fall s 0)]
  refine (norm_integral_le_of_norm_le bound (.of_forall near)).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]; simp; ring

theorem exp_mul_le (L : ℝ) : exp (-L / 2) * L ≤ 2 := by
  rw [neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _)]; linarith [add_one_le_exp (L / 2)]

variable (n) in
theorem exists_ages (R : ℝ) : ∃ C ≥ (0 : ℝ), ∀ {c : Chain n} {b τ}, c.IsSmoothedChain b → n * dist (labelOf b) std ≤ 8⁻¹ → 0 ≤ -log (rho b) → τ = c.z * -log (rho b) / 2 + c.z * log √b.q.trace →
    ∀ t ≠ 0, ‖int t‖ ≤ R → |entryOf τ c b t - c.z * (log √(b.quad (int t)) + lag)| * -log (rho b) ≤ C * c.z ∧
      (0 < dualQuad b (int t) → -log (√(dualQuad b (int t)) / √b.q'.trace) ≤ 2 * -log (rho b) →
        |exitOf τ c b t + c.z * (log √(dualQuad b (int t)) + lag)| * -log (rho b) ≤ C * c.z) := by
  obtain ⟨C, pC, stay⟩ := exists_stay n
  obtain ⟨M, m₁, m₂⟩ := exists_ge_ge (n * R) (n * (n * (R * 2)))
  refine ⟨(4 * exp M + C) * 2, by positivity, fun {c b τ} h d pL mid t ne short => ?_⟩
  have z := h.z_pos; have p := sqrt_pos.2 (trace_pos h); have p' := pos_of_mul_pos_right (rho_pos h) p.le
  have split : log (rho b) = log √b.q.trace + log √b.q'.trace := log_mul p.ne' p'.ne'
  replace mid : τ / c.z = -log (rho b) / 2 + log √b.q.trace := by rw [mid]; field_simp
  have sq (x : ℝ) {y : ℝ} (p : 0 < √y) : √(exp x ^ 2 * y) = exp (x + log √y) := by rw [sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le, exp_add, exp_log p]
  have key {y s v : ℝ} (near : |y - ∫ x in Ioi 0, fall (x + s)| ≤ C * exp (- -log (rho b) / 2)) (le : s ≤ M + - -log (rho b) / 2) (e : |v| = |c.z * (y + s + lag)|) :
      |v| * -log (rho b) ≤ (4 * exp M + C) * 2 * c.z := by
    have : |y + s + lag| ≤ (4 * exp M + C) * exp (- -log (rho b) / 2) := by
      have := integral_fall s
      grw [le, exp_add] at this
      exact abs_le.2 ⟨by linarith [abs_le.1 this, abs_le.1 near], by linarith [abs_le.1 this, abs_le.1 near]⟩
    grw [e, abs_mul, abs_of_pos z, this, mul_assoc, mul_assoc, exp_mul_le]; exact (mul_comm ..).le
  refine ⟨?_, fun pos far => ?_⟩
  · have pos := quad_pos h ne
    have le : log (√(b.quad (int t)) / _) ≤ M := (log_quad_le b.q_nonneg (int t)).trans (by grw [short, m₁])
    rw [log_div (by positivity) p.ne'] at le
    refine key (y := ageOf (formAt τ c b) t) (s := -(τ / c.z) + log √(b.quad (int t))) ?_ (by linarith) ?_
    · simp only [ageOf, bell_eq (q := formAt τ c b) (v := int t) (by rw [quad_formAt]; positivity), quad_formAt, sq _ (sqrt_pos.2 pos), log_exp, sub_self, abs_zero]; positivity
    · rw [entryOf, ite_eq_right ne, ← abs_neg]; congr 1; field_simp; ring
  have eb : Entry.blur c τ = exp (τ / c.z) ^ 2 • b.q' := by rw [blur_of_blurred h, ← exp_nat_mul]; rfl
  have le : log (√(dualQuad b (int t)) / √b.q'.trace) ≤ M := (log_quad_le b.q'_nonneg _).trans (by grw [norm_vecMul_le d (comb_inv d), short, m₂])
  rw [log_div (by positivity) p'.ne'] at le far
  refine key (s := τ / c.z + log √(dualQuad b (int t))) (stay d (comb_inv d) (formAt_nonneg (τ := τ) (c := c) (b := b)) (blur_nonneg c τ) _ pL ?_ t _ ?_ (by linarith)) (by linarith) ?_
  · rw [eb, formAt, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, sq _ p, sq _ p', ← exp_add]; gcongr; linarith
  · rw [← sq _ (sqrt_pos.2 pos), eb, smul_mulVec, dotProduct_smul]; rfl
  · rw [exitOf]; congr 1; field_simp; ring

end FormsAsCovers.Summit.Height
