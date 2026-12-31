import Mathlib
noncomputable section
open Filter Topology MeasureTheory Real
namespace ArtinSoluble.X.Fr.AsaiMeanBound
variable {V Ω : Type} [MeasurableSpace Ω]

def tt (s ℓ : ℝ) : ℝ := exp (-(1 + s) * ℓ)
theorem tt_pos (s ℓ) : 0 < tt s ℓ := exp_pos _

structure Mertens (ℓ : V → ℝ) : Prop where
  summable : ∀ s > 0, Summable fun v => tt s (ℓ v)
  near : ∃ C, ∀ᶠ x in atTop, |∑' v, tt (exp (-x)) (ℓ v) - x| ≤ C

structure Filt (P : ℝ → (Ω → ℝ) → Prop) : Prop where
  mono : ∀ {a b f}, P a f → a ≤ b → P b f
  const : ∀ c, P 0 fun _ => c
  add : ∀ {a f g}, P a f → P a g → P a fun x => f x + g x
  mul : ∀ {a b f g}, P a f → P b g → P (a + b) fun x => f x * g x

namespace Filt
variable {P : ℝ → (Ω → ℝ) → Prop} (F : Filt P) {f : V → Ω → ℝ} (A : Finset V)
include F
theorem smul {a f} (c) (h : P a f) : P a fun x => c * f x := zero_add a ▸ F.mul (F.const c) h
theorem prod {l : V → ℝ} (h : ∀ v, P (l v) (f v)) : P (∑ v ∈ A, l v) fun x => ∏ v ∈ A, f v x := by
  induction A using Finset.cons_induction with
  | empty => exact F.const 1
  | cons v _ _ ih => simpa only [Finset.sum_cons, Finset.prod_cons] using F.mul (h v) ih
theorem sum {l} (l0 : 0 ≤ l) (h : ∀ v ∈ A, P l (f v)) : P l fun x => ∑ v ∈ A, f v x := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction _ _ (fun _ _ => F.add) (F.mono (F.const 0) l0) h
end Filt

theorem exp_quad {t a M : ℝ} (h : |a| ≤ M) (k : t ^ 2 ≤ 1) : exp (t * a) ≤ 1 + M ^ 2 * exp M * t ^ 2 + t * a := by
  have e := (Complex.re_le_norm _).trans (Complex.norm_exp_sub_sum_le_norm_mul_exp (t * a : ℝ) 2)
  have l : |t * a| ^ 2 * exp |t * a| ≤ t ^ 2 * M ^ 2 * exp (1 * M) := by
    rw [abs_mul, mul_pow, sq_abs t]; gcongr; exact (sq_le_one_iff_abs_le_one t).1 k
  generalize t * a = y at e l
  simp [Finset.sum_range_succ, Complex.exp_ofReal_re] at e l; linarith

theorem Mertens.majorant {ℓ : V → ℝ} (H : Mertens ℓ) (l0 : ∀ v, 0 ≤ ℓ v) (μ : Measure Ω) {M : ℕ} (M0 : 0 < M) : ∃ K, ∀ᶠ x in atTop,
    ∀ P (a : V → Ω → ℝ), Filt P → (∀ v, P (2 * ℓ v) (a v)) → (∀ v g, |a v g| ≤ M) →
      (∀ (A : Finset V) (α β : V → ℝ), ∫ g, ∏ v ∈ A, (α v + β v * a v g) ∂μ = ∏ v ∈ A, α v) →
      ∃ f, P (exp x) f ∧ (∀ g, exp (∑' v, tt (exp (-x)) (ℓ v) * a v g) ≤ f g) ∧ ∫ g, f g ∂μ ≤ K := by
  classical
  obtain ⟨C, hC⟩ := H.near
  obtain ⟨w, hw⟩ := H.summable (1 / 2) (by norm_num)
  obtain ⟨m, m0, ev, em⟩ : ∃ m : ℕ, (0 : ℝ) < m ∧ Even m ∧ (m : ℝ) = 16 * M := ⟨16 * M, by positivity, ⟨8 * M, by ring⟩, by simp⟩
  obtain ⟨κ, κ0, eκ⟩ : ∃ κ ≥ 0, κ * (1 - exp (-(2 * m : ℝ)⁻¹)) = M := by
    have : 0 < 1 - exp (-(2 * m : ℝ)⁻¹) := sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)))
    exact ⟨_, by positivity, div_mul_cancel₀ (M : ℝ) this.ne'⟩
  obtain ⟨c, c0, quad⟩ : ∃ c ≥ 0, ∀ {t a : ℝ}, |a| ≤ M → t ^ 2 ≤ 1 → exp (t * a) ≤ 1 + c * t ^ 2 + t * a := ⟨M ^ 2 * exp M, by positivity, exp_quad⟩
  refine ⟨exp (1 + κ * (2 * C + 1)) * exp (c * w) + exp (M * C) * (m.factorial * (exp (c * w) + exp (c * w))), ?_⟩
  filter_upwards [hC, (tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually hC, eventually_ge_atTop (16 / 3 * w)] with x h1 h2 big P a F pa ba ind
  have s1 := (H.summable _ (exp_pos (-x))).hasSum
  have s2 := (H.summable _ (exp_pos (-(x + -1)))).hasSum
  simp only [abs_le, id] at h1 h2
  obtain ⟨A, hA⟩ : ∃ A : Finset V, ∀ v, v ∈ A ↔ ℓ v ≤ exp x / (2 * m) :=
    ((eventually_cofinite.1 (hw.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (tt_pos (1 / 2) (exp x / (2 * m)))))).subset
      (t := {v | ℓ v ≤ exp x / (2 * m)}) fun v (h : ℓ v ≤ _) => not_lt.2 (exp_le_exp.2 (by linarith))).exists_finset
  let t (v) := tt (exp (-x)) (ℓ v)
  have ta (v g) : |t v * a v g| ≤ t v * M := by rw [abs_mul, abs_of_pos (tt_pos ..)]; exact mul_le_mul_of_nonneg_left (ba v g) (tt_pos ..).le
  have s3 (g) := ((s1.summable.mul_right (M : ℝ)).of_norm_bounded (f := fun v => t v * a v g) (ta · g)).hasSum
  have tail (g) : ∑' v, t v * a v g ≤ ∑ v ∈ A, t v * a v g + κ * (2 * C + 1) := by
    refine (hasSum_le (fun v => ?_) (s3 g) ((hasSum_subtype_iff_indicator.1 (A.hasSum fun v => t v * a v g)).add ((s1.sub s2).mul_left κ))).trans (by gcongr; linarith)
    have p0 := mul_nonneg (exp_pos (-x)).le (l0 v)
    have key (d) (h : d ≤ exp (-x) * ℓ v) : t v * (κ * (1 - exp (-d))) ≤ κ * (t v - tt (exp (-(x + -1))) (ℓ v)) := by
      rw [mul_left_comm, mul_one_sub]; gcongr
      simp only [t, tt]; rw [← exp_add, exp_le_exp, neg_add x, neg_neg, exp_add]; nlinarith [add_one_le_exp 1]
    by_cases h : v ∈ A
    · simpa [h] using key 0 p0
    · rw [Set.indicator_of_notMem (by exact h), zero_add]
      exact (le_of_abs_le (ta v g)).trans (eκ ▸ key _ (by rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]; exact le_of_not_ge (mt (hA v).2 h)))
  have maj (A : Finset V) (t : V → ℝ) (h : ∀ v ∈ A, t v ^ 2 ≤ tt (1 / 2) (ℓ v)) :
      ∃ f, P (∑ v ∈ A, 2 * ℓ v) f ∧ (∀ g, exp (∑ v ∈ A, t v * a v g) ≤ f g) ∧ Integrable f μ ∧ ∫ g, f g ∂μ ≤ exp (c * w) := by
    refine ⟨_, F.prod A fun v => F.add (F.mono (F.const (1 + c * t v ^ 2)) (by linarith [l0 v])) (F.smul (t v) (pa v)), fun g => ?_,
      .of_integral_ne_zero (by rw [ind]; positivity), ?_⟩
    · rw [exp_sum]; gcongr with v k
      exact quad (ba v g) ((h v k).trans (exp_le_one_iff.2 (by linarith [l0 v])))
    · grw [ind, ← sum_le_hasSum A (fun _ _ => (tt_pos ..).le) hw, Finset.mul_sum, exp_sum]
      gcongr with v k
      grw [h v k, add_comm]; exact add_one_le_exp _
  have sq (v y) (h : 4 * y ≤ ℓ v) : (exp y * t v) ^ 2 ≤ tt (1 / 2) (ℓ v) := by
    simp only [t, tt, sq, ← exp_add, exp_le_exp]; linarith [mul_nonneg (exp_pos (-x)).le (l0 v)]
  obtain ⟨f, pf, lf, i1, b1⟩ := maj (A.filter (ℓ · ≤ x / 4)) t fun v _ => by simpa only [exp_zero, one_mul] using sq v 0 (by simp [l0])
  have far (v) (h : v ∈ A.filter (¬ℓ · ≤ x / 4)) := sq v (x / 16) (by linarith [not_le.1 (Finset.mem_filter.1 h).2])
  obtain ⟨f₂, -, l2, i2, b2⟩ := maj _ _ far
  obtain ⟨f₃, -, l3, i3, b3⟩ := maj _ _ fun v h => (neg_sq _).trans_le (far v h)
  obtain ⟨S, pS, eS⟩ : ∃ S, P (exp x / m) S ∧ ∀ g, ∑ v ∈ A.filter (¬ℓ · ≤ x / 4), t v * a v g = S g :=
    ⟨_, F.sum _ (by positivity) fun v (h : v ∈ A.filter (¬ℓ · ≤ x / 4)) => F.mono (F.smul (t v) (pa v))
      (by grw [(hA v).1 (Finset.mem_filter.1 h).1]; apply le_of_eq; ring), fun _ => rfl⟩
  simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, eS] at l2 l3
  have le (g) : exp (∑' v, t v * a v g) ≤ exp (1 + κ * (2 * C + 1)) * f g + exp (M * C) * (exp (x / 16) * S g) ^ m := by
    grw [← lf g]
    obtain h | h := le_total (S g) 1
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (exp_pos _).le (ev.pow_nonneg _))
      rw [← exp_add, exp_le_exp]; linarith [tail g, eS g, A.sum_filter_add_sum_filter_not (ℓ · ≤ x / 4) fun v => t v * a v g]
    · refine le_add_of_nonneg_of_le (by positivity) (le_trans (b := exp (M * C) * (exp (x / 16) * 1) ^ m) ?_ (by gcongr))
      rw [mul_one, ← exp_nat_mul, ← exp_add, exp_le_exp, em]
      linarith [hasSum_le (fun v => le_of_abs_le (ta v g)) (s3 g) (s1.mul_right _), mul_le_mul_of_nonneg_left h1.2 M.cast_nonneg]
  refine ⟨_, F.add (F.smul _ (F.mono pf ?_)) (F.smul _ ?_), le, ?_⟩
  · refine ((Finset.sum_le_sum fun v h => ?_).trans (sum_le_hasSum _ (fun v _ => by unfold tt; positivity) (hw.mul_left (2 * exp (5 / 8 * x))))).trans ?_
    · rw [tt, mul_assoc, ← exp_add]; grw [← add_one_le_exp]; linarith [(Finset.mem_filter.1 h).2]
    · rw [mul_right_comm, ← le_div_iff₀ (exp_pos _), ← exp_sub]; grw [← add_one_le_exp]; linarith
  · simpa only [Finset.sum_const, Finset.prod_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ m0.ne'] using
      F.prod (.range m) fun _ => F.smul (exp (x / 16)) pS
  refine (integral_mono_of_nonneg (g := fun g => exp (1 + κ * (2 * C + 1)) * f g + exp (M * C) * (m.factorial * (f₂ g + f₃ g)))
    (.of_forall fun g => (exp_pos _).le.trans (le g)) (by fun_prop) (.of_forall fun g => ?_)).trans ?_
  · dsimp only; gcongr
    rw [← div_le_iff₀' (by positivity), ← ev.pow_abs]
    exact (pow_div_factorial_le_exp _ (abs_nonneg _) m).trans ((exp_abs_le _).trans (add_le_add (l2 g) (l3 g)))
  · rw [integral_add (by fun_prop) (by fun_prop)]; simp only [integral_const_mul, integral_add i2 i3]; gcongr

end ArtinSoluble.X.Fr.AsaiMeanBound
