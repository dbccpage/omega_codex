import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.OrderEstimate

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Filter

variable {n N : ℕ} {ι : Type} {wt : Point n → ℝ} {W : ι → Forms n} {B : FormOperator n}

theorem mild_tame (w : IsWeight N wt) {T : ℝ → FormOperator n} (m : T ∈ mild n) (R : ℝ) (t : W ∈ tame wt ι) :
    each ι (T R) W ∈ tame wt ι := by
  suffices h : ∀ T ∈ mild n, ∀ W ∈ tame wt ι, each ι (T 1) W ∈ tame wt ι by simpa using h _ (mild_dilate m R) W t
  intro T m
  induction m using Algebra.adjoin_induction with
  | algebraMap c => exact fun _ => Submodule.smul_mem _ c
  | add A B _ _ a b => exact fun W w => add_mem (a W w) (b W w)
  | mul A B _ _ a b => exact fun W w => a _ (b W w)
  | mem T m =>
    intro W t
    cases m with
    | op b => exact tame_op t b
    | radius => exact Submodule.smul_mem _ _ t
    | conv k =>
      intro B b M
      obtain ⟨κ, _, d, q, A, m, a, e⟩ := exists_pass b
      obtain ⟨C, c⟩ := sum_mem (t := univ) (fun j _ => Submodule.smul_mem _ ((-1 : ℂ) ^ d j)
        (conv_bigO w (k.weight (m j).smooth.continuous) (tame_op t (a j)))) M
      refine ⟨C, fun i x hx s => ?_⟩
      rw [each_apply, ← Module.End.mul_apply, (e k 1).2]
      simpa using c 1 le_rfl i x hx s

theorem made_tame (w : IsWeight N wt) (m : B ∈ made n) (t : W ∈ tame wt ι) : each ι B W ∈ tame wt ι := by
  induction m using Algebra.adjoin_induction generalizing W with
  | algebraMap c => exact Submodule.smul_mem _ c t
  | add A B _ _ a b => exact add_mem (a t) (b t)
  | mul A B _ _ a b => exact a (b t)
  | mem B b =>
    obtain rfl | ⟨R, rfl | rfl⟩ := b
    · exact tame_op t (mul_mem d₁_mem d₂_mem)
    · exact mild_tame w K₀_mild R t
    · simpa using mild_tame w (sub_mem (one_mem _) step_mild) R t

def Grows (wt : Point n → ℝ) (a : ℤ) (V : ℕ → ι → Forms n) : Prop :=
  ∀ M : ℝ, ∃ C : ℝ, ∀ j i, ∀ x ∈ dom n, size x ≤ M → ‖V j i x ∅‖ ≤ C * (2 ^ j) ^ a * wt x

structure Converges (wt : Point n → ℝ) (a : ℕ) (B : FormOperator n) (W : ι → Forms n) : Prop where
  step : Grows wt (-a) fun j i => B (Z (j + 1) (W i) - Z j (W i))
  d₁ : Grows wt (-a) fun j i => B (d₁ (Z j (W i)))
  d₂ : Grows wt (-a) fun j i => B (d₂ (Z j (W i)))

theorem converges (b : B ∈ ops n) (N a : ℕ) : ∀ᶠ k in atTop, ∀ {wt}, IsWeight N wt → ∀ {ι : Type} (W : ι → Forms n),
    each ι d₁ W ∈ higher (tame wt ι) k → each ι d₂ W ∈ higher (tame wt ι) k → Converges wt a B W := by
  have g {T : ℝ → FormOperator n} (t : T ∈ smoothing n) : ∀ᶠ k in atTop, ∀ {wt}, IsWeight N wt → ∀ {ι : Type},
      ∀ W ∈ higher (tame wt ι) k, (fun R i => B (T R (W i))) ∈ bigO wt ι (-a) := by
    obtain ⟨d, h⟩ := (smoothing_bigO (smoothing_mul (IsMild.op b).mem t).1).exists
    filter_upwards [eventually_ge_atTop (d + N + a)] with k l wt w ι W m
    exact bigO_scale w (h w W m) 0 (by omega) (by simp)
  have p := smoothing_mul (IsMild.op (d₁_mem (n := n))).mem S_smoothing
  have q := smoothing_mul (IsMild.op (d₂_mem (n := n))).mem S_smoothing
  filter_upwards [g P_smoothing, g p.1, g (sub_mem q.2 q.1)] with k hP hp hq wt w ι W u v
  have f {V : ℝ → ι → Forms n} {U : ℕ → ι → Forms n} (h : V ∈ bigO wt ι (-a)) (e : ∀ j i, U j i = V (2 ^ j) i) :
      Grows wt (-a) U := fun M => (h M).imp fun C c j i => e j i ▸ c _ (one_le_pow₀ one_le_two) i
  refine ⟨f (add_mem (hp w _ v) (hq w _ u)) fun j i => ?_, f (hP w _ u) fun j i => congr(B ($(d₁_Z j) (W i))),
    f (hP w _ v) fun j i => congr(B ($(d₂_Z j) (W i)))⟩
  rw [← LinearMap.sub_apply, Z_succ]; simp

theorem Converges.bounded (h : Converges wt 1 B W) (b : B ∈ ops n) (w : IsWeight N wt) (t : W ∈ tame wt ι) (M : ℝ) :
    ∃ C : ℝ, ∀ j i, ∀ x ∈ dom n, size x ≤ M → ‖B (Z j (W i)) x ∅‖ ≤ C * wt x := by
  obtain ⟨C, c⟩ := made_tame w (Z_made 0) t B b M; obtain ⟨D, d⟩ := h.step M
  refine ⟨C + 2 * |D|, fun j i x hx s => ?_⟩
  have := w.nonneg x
  have k (j) : ‖B (Z (j + 1) (W i)) x ∅ - B (Z j (W i)) x ∅‖ ≤ |D| * wt x * (1 / 2) ^ j := by
    refine le_trans (b := D * wt x * (1 / 2) ^ j) (by simpa [mul_right_comm] using d j i x hx s) ?_
    gcongr; exact le_abs_self D
  have z : ‖B (Z 0 (W i)) x ∅‖ ≤ _ := c i x hx s
  rw [eq_sum_range_sub (fun j => B (Z j (W i)) x ∅) j]
  grw [norm_add_le, z, norm_sum_le_of_le _ fun j _ => k j, ← mul_sum, sum_geometric_two_le]
  linarith

end FormsAsCovers.Infinity.Newton
