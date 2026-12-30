import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.HomotopyOperators

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset MeasureTheory

variable {n N : ℕ} {ι : Type} {wt : Point n → ℝ}

def bigO (wt : Point n → ℝ) (ι : Type) (a : ℤ) : Submodule ℂ (ℝ → ι → Forms n) where
  carrier := {V | ∀ M : ℝ, ∃ C : ℝ, ∀ R ≥ 1, ∀ i, ∀ x ∈ dom n, size x ≤ M → ‖V R i x ∅‖ ≤ C * R ^ a * wt x}
  zero_mem' M := ⟨0, by simp⟩
  add_mem' {W V} w v M := by
    obtain ⟨C, c⟩ := w M; obtain ⟨D, d⟩ := v M
    exact ⟨C + D, fun R r i x hx s => by simpa [add_mul] using norm_add_le_of_le (c R r i x hx s) (d R r i x hx s)⟩
  smul_mem' a W w M := by
    obtain ⟨C, c⟩ := w M
    exact ⟨‖a‖ * C, fun R r i x hx s => by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (c R r i x hx s) (norm_nonneg a)⟩

lemma bigO_scale (w : IsWeight N wt) {V U : ℝ → ι → Forms n} {a b : ℤ} (v : V ∈ bigO wt ι a) (d : ℤ) (l : d + a ≤ b)
    (e : ∀ R ≥ 1, ∀ i x, ‖U R i x ∅‖ = R ^ d * ‖V R i x ∅‖) : U ∈ bigO wt ι b := fun M => by
  obtain ⟨C, c⟩ := v M
  refine ⟨|C|, fun R r i x hx s => ?_⟩
  have := w.nonneg x
  have p : 0 < R := by linarith
  grw [e R r, c R r i x hx s, le_abs_self C, ← zpow_le_zpow_right₀ r l]
  rw [zpow_add₀ p.ne']; apply le_of_eq; ring

lemma conv_bigO {Ω : Type} [MeasurableSpace Ω] (w : IsWeight N wt) (k : Kernel n Ω) {W : ι → Forms n}
    (t : W ∈ tame wt ι) : (fun R i => conv k R (W i)) ∈ bigO wt ι N := fun M => by
  obtain ⟨C, c⟩ := t 1 (one_mem _) M; obtain ⟨D, d⟩ := w.shift M; obtain ⟨r, b⟩ := k.bounded
  refine ⟨(∫ a, ‖k.φ a‖ ∂k.μ) * (|C| * |D| * (1 + |r|) ^ N), fun R l i x hx s => ?_⟩
  simp only [conv_apply k R _ hx]
  rw [eval_integral fun s => (conv_integrable k R (W i) hx).eval s, mul_assoc, mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (k.integrable.norm.mul_const _) (.of_forall fun a => Kernel.norm_smul_le fun z => ?_)
  have u : 1 + ‖R • k.pos a‖ ≤ (1 + |r|) * R := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith [(b a z).trans (le_abs_self r)]
  have := w.nonneg x; have := w.nonneg (shift (R • k.pos a) x)
  calc _ ≤ C * wt (shift (R • k.pos a) x) := c i _ ((shift_mem _ x).2 hx) (by rwa [size_shift _ hx])
    _ ≤ |C| * (D * (1 + ‖R • k.pos a‖) ^ N * wt x) := by gcongr; exacts [le_abs_self C, d _ x hx s]
    _ ≤ |C| * (|D| * ((1 + |r|) * R) ^ N * wt x) := by gcongr; exact le_abs_self D
    _ = _ := by rw [zpow_natCast, mul_pow]; ring

theorem smoothing_bigO {T : ℝ → FormOperator n} (t : T ∈ smoothing n) : ∀ᶠ d : ℕ in .atTop, ∀ {N wt}, IsWeight N wt →
    ∀ {ι : Type} {k : ℕ}, ∀ W ∈ higher (tame wt ι) k, (fun R i => T R (W i)) ∈ bigO wt ι (d + N - k) := by
  induction t using Submodule.span_induction with
  | zero => exact .of_forall fun _ _ _ _ _ _ _ _ => zero_mem _
  | add A B _ _ a b => filter_upwards [a, b] with d a b _ _ w _ _ W h using add_mem (a w W h) (b w W h)
  | smul c A _ a => filter_upwards [a] with d a _ _ w _ _ W h using Submodule.smul_mem _ c (a w W h)
  | mem T t =>
    obtain ⟨d₀, φ, B, b, rfl⟩ := t
    obtain ⟨κ, _, d', q, A, m, a, e⟩ := exists_pass b
    filter_upwards [Filter.eventually_all.2 fun j => Filter.eventually_ge_atTop (d₀ + d' j)] with d l N wt w ι k
    induction k generalizing φ with
    | zero =>
      intro W h
      have k (j) : (fun (R : ℝ) i => (R : ℂ) ^ d₀ • (-R : ℂ) ^ d' j •
          conv (φ.kernel.weight (m j).smooth.continuous) R (A j (W i))) ∈ bigO wt ι (d + N - (0 : ℕ)) :=
        bigO_scale w (conv_bigO w (φ.kernel.weight (m j).smooth.continuous) (tame_op h (a j))) (d₀ + d' j : ℕ)
          (by have := l j; omega) fun R r i x => by
            rw [zpow_natCast]; simp [abs_of_nonneg (zero_le_one.trans r), pow_add, mul_assoc]
      convert sum_mem (t := univ) fun j _ => k j using 1
      funext R i; simp [mollify, (e _ R).2, smul_sum]
    | succ k i =>
      intro W h
      refine Submodule.iSup_induction _ (motive := fun W : ι → Forms n =>
        (fun (R : ℝ) i => ((R : ℂ) ^ d₀ • (B * mollify φ R)) (W i)) ∈ bigO wt ι (d + N - (k + 1 : ℕ)))
        (by rw [higher, iSup_prod'] at h; exact h) ?_ (by simp only [Pi.zero_apply, map_zero]; exact zero_mem _)
        fun _ _ a b => by simp only [Pi.add_apply, map_add]; exact add_mem a b
      rintro ⟨c, v⟩ _ ⟨V, h, rfl⟩
      refine bigO_scale w (i (φ.der c v) V h) (-1) (by omega) fun R r i x => ?_
      have p : 0 < R := by linarith
      rw [← neg_eq_iff_eq_neg.2 (mollify_mul_flatDeriv φ R c v)]
      simp [abs_of_pos p, field, -Complex.coe_smul]

end FormsAsCovers.Infinity.Newton
