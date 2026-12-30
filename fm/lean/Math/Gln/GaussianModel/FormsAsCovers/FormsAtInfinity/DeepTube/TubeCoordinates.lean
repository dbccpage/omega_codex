import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.SmoothedFormula

noncomputable section

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.Entry Tests.Flat FormsAsCovers.Tube Set Filter Topology Real Patch
open Matrix hiding vec

variable {n : ℕ} {ε E : ℝ} {c : Chain n} {b : BlurredBall n n} {g : Label n} {A B : (Fin n → ℤ) → ℝ}

def dualQuad (b : BlurredBall n n) (l : Fin n → ℝ) : ℝ := (l ᵥ* b.g⁻¹) ⬝ᵥ b.q' *ᵥ (l ᵥ* b.g⁻¹)

inductive Sits (c : Chain n) (ε : ℝ) : Label n → ((Fin n → ℤ) → ℝ) → ((Fin n → ℤ) → ℝ) → ℝ → Prop
  | sharp {g : Label n} : c.z = 0 → dist g std ≤ ε → Stays (seen c g) → Sits c ε g (age (seen c g)) (age (seen c g).mirror) (duration (seen c g))
  | blurred {b : BlurredBall n n} : InPatch c ε b → Sits c ε (labelOf b) (fun t => c.z * -log (√(b.quad (int t)) / √b.q.trace))
      (fun l => c.z * -log (√(dualQuad b (int l)) / √b.q'.trace)) (c.z * -log (rho b))

theorem Sits.dist_le : Sits c ε g A B E → dist g std ≤ ε | .sharp _ d _ => d | .blurred h => dist_labelOf h

theorem Sits.mono {ε'} (l : ε ≤ ε') : Sits c ε g A B E → Sits c ε' g A B E | .sharp z d s => .sharp z (d.trans l) s | .blurred h => .blurred (h.mono l)

theorem eventually_deep (K : ℝ) : ∀ᶠ ε in 𝓝[>] 0, ∀ {c : Chain n} {g A B E}, Sits c ε g A B E → K * c.z < E := by
  filter_upwards [Ioo_mem_nhdsGT (exp_pos (-K))] with ε m c g A B E h
  obtain ⟨z, -, s⟩ | h := h
  · simpa [z] using s.duration_pos
  · rw [mul_comm]
    exact mul_lt_mul_of_pos_left (lt_neg.1 ((log_lt_iff_lt_exp (rho_pos h.1)).2 (h.small.trans_lt m.2))) h.1.z_pos

theorem exists_middle (h : c.IsSmoothedChain b) : ∃ τ, exp (-(τ / c.z)) = √(rho b) / √b.q.trace ∧ exp (τ / c.z) = √(rho b) / √b.q'.trace := by
  have ρ := rho_pos h
  have p := sqrt_pos.2 (trace_pos h)
  have p' := pos_of_mul_pos_right ρ p.le
  refine ⟨c.z * log (√(rho b) / √b.q'.trace), ?_⟩
  rw [mul_div_cancel_left₀ _ h.z_pos.ne', Real.exp_neg, exp_log (by positivity), inv_div, div_eq_div_iff (by positivity) p.ne', mul_self_sqrt ρ.le]
  exact ⟨mul_comm .., rfl⟩

theorem log_quad_le {q : Matrix (Fin n) (Fin n) ℝ} (h : q.PosSemidef) (v) : log (√(v ⬝ᵥ q *ᵥ v) / √q.trace) ≤ n * ‖v‖ := by
  obtain ⟨R, e, l⟩ := exists_sqrt h
  exact (log_le_self (by positivity)).trans (div_le_of_le_mul₀ (by positivity) (by positivity) (by rw [e, sqrt_sq (norm_nonneg _)]; linarith [l v]))

structure Matches (s : Finset (Fin n → ℤ)) (e : ℝ) (A B y b : (Fin n → ℤ) → ℝ) (E τ : ℝ) : Prop where
  left {t} : t ∈ s → -e ≤ A t ∧ |τ - y t - (E / 2 + A t)| ≤ e
  right {l} : l ∈ s → -e ≤ B l ∧ |min (b l - τ) (4 * E) - min (E / 2 + B l) (4 * E)| ≤ e

theorem exists_matches (s : Finset (Fin n → ℤ)) (ne : ∀ t ∈ s, t ≠ 0) : ∃ C ≥ (0 : ℝ), ∀ᶠ ε in 𝓝[>] 0, ∀ {c : Chain n} {g A B E}, (∀ w, Continuous (T c w)) → Sits c ε g A B E →
    ∃ y b τ θ, Fits c g y b τ θ ∧ |θ| * E ≤ C * c.z ^ 2 ∧ Matches s (C * c.z) A B y b E τ := by
  obtain ⟨C₁, p₁, fits⟩ := exists_fits n
  obtain ⟨C₂, p₂, stay⟩ := exists_stay n
  obtain ⟨C₃, p₃, short⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_all_finset s).2 fun t _ => (eventually_ge_atTop (n * ‖int t‖)).and (eventually_ge_atTop (n * (n * (‖int t‖ * 2)))))).exists
  have co l : ∀ᶠ g : Label n in 𝓝 std, ∃ w > 0, w ≤ 8⁻¹ ∧ 0 < coef w g l :=
    let ⟨w, a, b, _, _, m, _, e⟩ := exists_coef l; mem_of_superset m fun g k => ⟨w, a, b, (e g k).1⟩
  refine ⟨4 * C₁ + 12 * C₂ + C₃ + 32, by positivity, ?_⟩
  filter_upwards [eventually_fine (n := n), eventually_near ((eventually_all_finset s).2 fun l _ => co l), eventually_deep (n := n) (2 * C₃ + 2 * C₂)]
    with ε d co deep c g A B E cT h
  have d := d h.dist_le
  have co := co h.dist_le
  have deep := deep h
  obtain ⟨z, -, st⟩ | @⟨b, h⟩ := h
  · obtain ⟨a, -, e⟩ := exists_spans st d
    have pos := st.duration_pos
    have ey {t} (ne : t ≠ 0) : when c g t = a - age (seen c g) t := by simp [when, ne, e]
    refine ⟨when c g, fun l => a + (duration (seen c g) + age (seen c g).mirror l), a + duration (seen c g) / 2, 0,
      ⟨fun {t} ne => by linarith [ey ne, st.age_nonneg t], fun l => by linarith [st.mirror.age_nonneg l], by simp [Tests.Flat.age_neg], fun hw l => ⟨_, cT _, ?_, by simp; exact fun _ => sub_self _⟩⟩,
      by simp [z], fun {t} m => ⟨by simpa [z] using st.age_nonneg t, by rw [ey (ne t m), z, mul_zero, abs_nonpos_iff]; ring⟩,
      fun {t} m => ⟨by simpa [z] using st.mirror.age_nonneg t, by rw [z]; simp; rw [sub_eq_zero]; congr 1; ring⟩⟩
    obtain ⟨a', E, e'⟩ := exists_expands st hw l d
    have : NeZero n := ⟨c.dim_ne_zero⟩
    rwa [show a = a' by linarith [e 1 one_ne_zero, (e' 1 one_ne_zero).1]]
  have z := h.1.z_pos
  have ρ := rho_pos h.1
  have p := sqrt_pos.2 (trace_pos h.1)
  have p' := pos_of_mul_pos_right ρ p.le
  replace deep : 2 * C₃ + 2 * C₂ < -log (rho b) := lt_of_mul_lt_mul_left (by linarith) z.le
  have one : rho b ≤ 1 := (log_nonpos_iff ρ.le).1 (by linarith)
  have ent {x : ℝ} (p : 0 < x) : x * -log x ≤ 1 := by grw [← log_inv, log_le_self (by positivity), mul_inv_le_one]
  obtain ⟨τ, e, e'⟩ := exists_middle h.1
  have eb : Entry.blur c τ = exp (τ / c.z) ^ 2 • b.q' := by rw [blur_of_blurred h.1, ← exp_nat_mul]; rfl
  have sq (x y : ℝ) : √(exp x ^ 2 * y) = exp x * √y := by rw [sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le]
  have tr : √(formAt τ c b).trace = √(rho b) := by rw [formAt, trace_smul, smul_eq_mul, sq, e]; field_simp
  have tr' : √(Entry.blur c τ).trace = √(rho b) := by rw [eb, trace_smul, smul_eq_mul, sq, e']; field_simp
  have lg {x y : ℝ} (a : 0 < x) (b' : 0 < y) : -log (√(rho b) / y * √x) = -log (rho b) / 2 + -log (√x / y) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, log_mul (by positivity) (by positivity), log_sqrt ρ.le]; ring
  have low {x : ℝ} (l : x ≤ C₃) : -((4 * C₁ + 12 * C₂ + C₃ + 32) * c.z) ≤ c.z * -x := by nlinarith
  refine ⟨_, _, τ, _, fits (r := √√(rho b)) h.1 d cT (tr.trans_le (sqrt_le_sqrt (le_sqrt_of_sq_le (pow_le_of_le_one ρ.le one two_ne_zero)))) (congrArg _ tr').le, ?_, fun {t} m => ?_, fun {l} m => ?_⟩
  · have := ent (x := √√(rho b)) (by positivity)
    rw [log_sqrt (by positivity), log_sqrt ρ.le] at this
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left this (mul_nonneg p₁ (sq_nonneg c.z)), show 0 ≤ (12 * C₂ + C₃ + 32) * c.z ^ 2 by positivity]
  · have le : log (√(b.quad (int t)) / _) ≤ _ := (log_quad_le b.q_nonneg (int t)).trans (short t m).1
    have pos := quad_pos h.1 (ne t m)
    have := (ageOf_near (formAt_nonneg (τ := τ) (c := c) (b := b)) (t := t) (by rw [quad_formAt]; positivity)).2
    rw [quad_formAt, sq, e, lg pos p, max_eq_left (by linarith), abs_le] at this
    simp only [entryOf, ne t m, ite_false]
    exact ⟨low le, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  have le : log (√(dualQuad b (int l)) / √b.q'.trace) ≤ C₃ := (log_quad_le b.q'_nonneg _).trans (by grw [norm_vecMul_le d (comb_inv d), (short l m).2])
  obtain ⟨w, hw, narrow, co⟩ := co l m
  have pos := blur_pos h.1 ⟨hw, narrow, d⟩ (ne l m) co τ
  obtain ⟨k, k'⟩ := stay d (comb_inv d) (formAt_nonneg (τ := τ) (c := c) (b := b)) (blur_nonneg c τ)
  rw [tr, tr', mul_self_sqrt ρ.le] at k k'
  have k' := k' one l pos
  have eq : (int l ᵥ* b.g⁻¹) ⬝ᵥ Entry.blur c τ *ᵥ (int l ᵥ* b.g⁻¹) = exp (τ / c.z) ^ 2 * dualQuad b (int l) := by rw [eb, smul_mulVec, dotProduct_smul]; rfl
  rw [eq, sq, e', lg (pos_of_mul_pos_right (eq ▸ pos) (sq_nonneg _)) p', max_eq_left (by linarith)] at k'
  refine ⟨low le, ?_⟩
  rw [exitOf, add_sub_cancel_left, mul_left_comm, mul_div_assoc, ← mul_add, ← mul_min_of_nonneg _ _ z.le, ← mul_min_of_nonneg _ _ z.le, ← mul_sub, abs_mul,
    abs_of_pos z, mul_comm]
  gcongr
  have nn : 0 ≤ -log (rho b) / 2 + -log (√(dualQuad b (int l)) / √b.q'.trace) := by linarith
  generalize -log (rho b) / 2 + -log (√(dualQuad b (int l)) / √b.q'.trace) = x at k' nn ⊢
  generalize frequencyWeight₂ _ _ _ _ = Z at k k'
  generalize stayOf _ _ _ _ = y at k' ⊢
  have small : |Z - 1| * -log (rho b) ≤ C₂ := by nlinarith [ent ρ]
  generalize -log (rho b) = L at deep small ⊢
  have half : |Z - 1| ≤ 2⁻¹ := le_of_mul_le_mul_right (a := L) (by linarith) (by linarith)
  have : |min (Z * x) (4 * L) - min x (4 * L)| ≤ 8 * C₂ := by
    obtain l | l := le_total x (8 * L)
    · grw [abs_min_sub_min_le_max, sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_one_mul, abs_mul, abs_of_nonneg nn, l]; linarith
    · rw [min_eq_right (by nlinarith [abs_le.1 half]), min_eq_right (by linarith)]; simpa
  grw [abs_sub_le _ (min (Z * x) (4 * L)), this, abs_min_sub_min_le_max, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_sub_comm, k']
  linarith

end FormsAsCovers.Infinity.Deep
