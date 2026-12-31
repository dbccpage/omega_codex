import Mathlib
set_option autoImplicit false
open Complex Filter
noncomputable section
namespace ArtinGaloisProofs.LocalMomentDerivative

def T0 (g : ℂ → ℂ) : ℂ → ℂ := dslope g 0

lemma T0_diff {g : ℂ → ℂ} (hg : Differentiable ℂ g) : Differentiable ℂ (T0 g) := by
  have := (differentiableOn_dslope (f := g) (c := 0) (s := Set.univ) Filter.univ_mem).2 hg.differentiableOn
  exact differentiableOn_univ.1 this

lemma T0_eq (g : ℂ → ℂ) (z : ℂ) : g z = g 0 + z * T0 g z := by
  have := sub_smul_dslope g 0 z
  simp only [sub_zero, smul_eq_mul] at this
  unfold T0; rw [this]; ring

lemma iteratedDeriv_succ_id_mul (h : ℂ → ℂ) (hh : Differentiable ℂ h) (m : ℕ) :
    iteratedDeriv (m + 1) (fun z => z * h z) =
      fun z => z * iteratedDeriv (m + 1) h z + ((m : ℂ) + 1) * iteratedDeriv m h z := by
  have hc : ContDiff ℂ ⊤ h := hh.contDiff
  have hd : ∀ k : ℕ, Differentiable ℂ (iteratedDeriv k h) := fun k =>
    hc.differentiable_iteratedDeriv k (WithTop.coe_lt_top _)
  induction m with
  | zero =>
    funext z
    rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_zero]
    have h1 : HasDerivAt (fun z => z * h z) (1 * h z + z * deriv h z) z :=
      (hasDerivAt_id' z).mul (hh z).hasDerivAt
    rw [h1.deriv]; push_cast; ring
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h1 : HasDerivAt (fun z => z * iteratedDeriv (m + 1) h z + ((m : ℂ) + 1) * iteratedDeriv m h z)
        (1 * iteratedDeriv (m + 1) h z + z * deriv (iteratedDeriv (m + 1) h) z +
          ((m : ℂ) + 1) * deriv (iteratedDeriv m h) z) z :=
      ((hasDerivAt_id' z).mul (hd (m + 1) z).hasDerivAt).add
        ((hd m z).hasDerivAt.const_mul ((m : ℂ) + 1))
    rw [h1.deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast; ring

lemma iteratedDeriv_succ_zero_eq_mul (h : ℂ → ℂ) (hh : Differentiable ℂ h) (m : ℕ) :
    iteratedDeriv (m + 1) h 0 = ((m : ℂ) + 1) * iteratedDeriv m (T0 h) 0 := by
  have he : h = fun z => h 0 + z * T0 h z := funext (T0_eq h)
  have hD : deriv h = deriv (fun z => z * T0 h z) := by
    funext z
    have e1 : deriv h z = deriv (fun z => h 0 + z * T0 h z) z := congrArg (fun f => deriv f z) he
    rw [e1]
    exact deriv_const_add (f := fun z => z * T0 h z) (h 0)
  rw [iteratedDeriv_succ', hD, ← iteratedDeriv_succ', iteratedDeriv_succ_id_mul _ (T0_diff hh)]
  simp

lemma iter_diff (k : ℕ) : ∀ g : ℂ → ℂ, Differentiable ℂ g → Differentiable ℂ (T0^[k] g) := by
  induction k with
  | zero => intro g hg; simpa using hg
  | succ k ih => intro g hg; rw [Function.iterate_succ_apply]; exact ih _ (T0_diff hg)

lemma iter_zero (k : ℕ) : ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ j : ℕ,
    iteratedDeriv (j + k) g 0 = 0 → iteratedDeriv j (T0^[k] g) 0 = 0 := by
  induction k with
  | zero => intro g _ j h; simpa using h
  | succ k ih =>
    intro g hg j h
    rw [Function.iterate_succ_apply]
    apply ih _ (T0_diff hg) j
    have := iteratedDeriv_succ_zero_eq_mul g hg (j + k)
    rw [show j + (k + 1) = j + k + 1 by omega] at h
    rw [h] at this
    have hne : ((↑(j + k) : ℂ) + 1) ≠ 0 := by
      have : ((↑(j + k) : ℂ) + 1) = ((j + k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this]; exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    exact (mul_eq_zero.1 this.symm).resolve_left hne

lemma expand (f : ℂ → ℂ) (z : ℂ) (k : ℕ) :
    f z = (∑ j ∈ Finset.range k, (T0^[j] f) 0 * z ^ j) + z ^ k * (T0^[k] f) z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, T0_eq (T0^[k] f) z, Finset.sum_range_succ, Function.iterate_succ_apply']
    ring

theorem bound_of_deriv (f : ℂ → ℂ) (hf : Differentiable ℂ f) (n : ℕ) (h0 : f 0 = 1)
    (hd : ∀ j : ℕ, 1 ≤ j → j ≤ n → iteratedDeriv j f 0 = 0) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z - 1‖ ≤ C * ‖z‖ ^ (n + 1) := by
  have hG : Continuous (T0^[n + 1] f) := (iter_diff (n + 1) f hf).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨C, fun z hz => ?_⟩
  have hs : (∑ j ∈ Finset.range (n + 1), (T0^[j] f) 0 * z ^ j) = 1 := by
    rw [Finset.sum_range_succ']
    have hz0 : ∀ j ∈ Finset.range n, (T0^[j + 1] f) 0 * z ^ (j + 1) = 0 := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have := iter_zero (j + 1) f hf 0 (by rw [zero_add]; exact hd (j + 1) (by omega) (by omega))
      rw [iteratedDeriv_zero] at this
      rw [this, zero_mul]
    rw [Finset.sum_eq_zero hz0]
    simp [h0]
  have he := expand f z (n + 1)
  rw [hs] at he
  have : f z - 1 = z ^ (n + 1) * (T0^[n + 1] f) z := by rw [he]; ring
  rw [this, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC z (by simpa using hz)) (by positivity)

end ArtinGaloisProofs.LocalMomentDerivative
