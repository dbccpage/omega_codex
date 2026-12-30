import Gln.GaussianModel.FiniteCovers.Rigidity.ScrambledMark

noncomputable section
namespace FiniteCoverTheory.Rigid.Persist
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology

variable {ℓ N n m : ℕ} [Fact ℓ.Prime]

theorem exists_gate_phase_add {h : ℕ → State ℓ → ZMod (ℓ ^ m)} (p : ∀ k, Plain (h k)) (s : Finset ℕ) : ∃ γ : Gate SlidingFunctions.Digit (Fin ℓ),
    (∀ (α : Type) (f : State ℓ → α), Plain f → ∀ x, f (pull γ x) = f x) ∧
      ∀ n ≥ m, ∀ k x, phase n k (pull γ x) = phase n k x + if k ∈ s then (h k x).toAddCircle else 0 := by
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert a s new ih =>
    obtain ⟨γ, fix, e⟩ := ih
    refine ⟨(dial ℓ m a).move (h a) * γ, fun α f q x => by rw [pull_mul, fix α f q, (q.off m a).move], fun n l k x => ?_⟩
    have split (x : State ℓ) : phase n k x = ↑(num 1 k (-n) (-m) x) + phase m k x := by
      rw [phase_eq, phase_eq, ← AddCircle.coe_add, num_add (by omega) (by omega)]
    have low : num 1 k (-n) (-m) (pull ((dial ℓ m a).move (h a)) x) = num 1 k (-n) (-m) x := by
      unfold num; exact Finset.sum_congr rfl fun j i => by rw [Boxes.Register.move_apply _ _ (by simp at i ⊢; omega)]
    rw [pull_mul, e n l, ((p k).off m a).move, split, split, low, phase_move (p a)]
    rcases eq_or_ne k a with rfl | j
    · simp [new, add_assoc]
    · simp [j]

variable {L : Lin} [World L] {R : Digits L ℓ} {Z : Flow} {ι : Type} (M : Frame Z) (c : Entropy.Leads R) {W : Loads Z ι} {μ : ι → ℕ}

theorem isShift_const {a : Controls ℓ → UnitAddCircle} (f : Finitary a) (μ : ι → ℕ) : IsShift fun i (_ : Z) u => μ i • a u :=
  ⟨fun _ _ => measurable_const, f.imp fun _ d _ _ _ _ e => by simp only [d e]⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z) [NeZero N]

variable (W μ N) in
theorem exists_shift {h : Controls ℓ → ZMod (ℓ ^ m)} (f : Finitary h) : ∃ γ : Aut L, (∀ d a b, γ • R.q (ones (digits d a b)) = R.q (ones (digits d a b))) ∧
    ∀ n ≥ m, ∀ i ∈ W.index, ∀ ζ, γ • M.marks c μ N n 0 i ζ = M.marks c μ N n (fun i _ u => μ i • (h u).toAddCircle) i ζ := by
  obtain ⟨γ, fix, e⟩ := exists_gate_phase_add (fun k => (plain_controls f).map (k • ·)) (W.index.image μ)
  refine ⟨R.gate γ, fun d a b => ?_, fun n l i j ζ => ?_⟩
  · rw [← R.flag_digits, R.digits_lemma1 (reads_restrict _)]
    exact congrArg R.flag (funext (fix _ _ ⟨_, by simp, Finset.dependsOn_restrict _⟩))
  simp only [Frame.marks, mark, c.toLead.digits_lemma1, e (N + n) (by omega), fix _ _ (M.plain_read ..), Finset.mem_image_of_mem μ j, ite_true,
    Pi.zero_apply, map_nsmul]
  congr 1; ext; abel

theorem moves [SlidingFunctions.Values T] {κ e c₀} {γ : Aut L} {δ} (s : Separate W μ κ) (k : Continuous κ) (m : e ∈ W.index) (h : IsShift δ)
    (U : Register ℕ (Fin ℓ) (ZMod (ℓ ^ N))) (u : ∀ ζ x, δ e ζ x = (U.read x).toAddCircle) (p : 0 < c₀) (large : (c.C + 4) / √N ≤ c₀ / 64)
    (inc : M.coh (only W (μ · ≠ μ e)) T c μ N 0 + c₀ ≤ M.coh W T c μ N 0)
    (eq : ∀ᶠ n in atTop, ∀ ζ, γ • M.marks c μ N n 0 e ζ = M.marks c μ N n δ e ζ) :
    ∀ᶠ n in atTop, ∀ᶠ z in comap Z.pos atTop, c₀ / 16 ≤ d2 (T.mixed W (M.marks c μ N n 0) 0 z) (γ • T.mixed W (M.marks c μ N n 0) 0 z) := by
  classical
  obtain ⟨w, -, le⟩ := exists_burden_le W T
  have q : 0 < c₀ / 8 := by positivity
  filter_upwards [eq, Metric.tendsto_nhds.1 (M.tendsto_coh (N := N) W T c μ .zero) _ q,
    Metric.tendsto_nhds.1 (M.tendsto_coh (N := N) (only W (μ · ≠ μ e)) T c μ .zero) _ q,
    ((slack_arbitrarily_small c).mul_const w).eventually_le_const (u := c₀ / 32) (by simpa)] with n eq a₁ a₂ small
  have cm := M.constantMarks (N := N) (n := n) c μ .zero; have b := cm.bddFlags
  have near (V : Loads Z ι) (v : ∀ i, V.κ i = κ) := T.near_remoteBandCoherence V cm
    (fun i _ => .of_forall fun ζ => ⟨v i ▸ k.continuousAt, M.continuousAt_marks c μ .zero fun _ => continuousAt_const⟩) _ q
  filter_upwards [near W s.κ_eq, near (only W (μ · ≠ μ e)) s.κ_eq,
    (T.tendsto_total s.confined (.of_forall fun _ => k.continuousAt)).eventually_le_const (u := 2) (by simp [s.load])] with z b₁ b₂ two
  have rise := (T.isAverage W b 0 z).le_rise (T.isAverage (only W (μ · ≠ μ e)) b 0 z)
  have ign := M.ignores (N := N) (n := n) (k := μ e) W c T μ .zero 0 z
  have d := (s.d2_only T b (M.norm_marks_le c μ) m 0 z).trans two
  have size := (norm_only_le (W := W) T (μ · ≠ μ e) b (M.norm_marks_le c μ) 0 z).trans (le z)
  have zero ζ v a : response v a ((√N)⁻¹ • coarse n (μ e) R U (M.read n (μ e) ζ)) (T.mixed W (M.marks c μ N n 0) 0 z) = 0 := by
    have fix f : R.gate (U.lift.move f) • T.mixed W (M.marks c μ N n 0) 0 z = T.mixed W (M.marks c μ N n 0) 0 z := by
      rw [← T.mixed_aut W b]; congr 1; funext i ζ; simp only [Frame.marks, mark, c.toLead.digits_lemma1, Pi.zero_apply]; congr 1; ext x
      rw [dependsOn_phase _ _ (y := x) fun j m => Boxes.Register.move_apply _ _ (by obtain ⟨_, _, _, rfl⟩ := mem_reg.1 m; simp),
        M.dependsOn_read _ _ _ (y := x) fun j m => Boxes.Register.move_apply _ _ (by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp)]
    rw [coarse_eq_gate_smul U (dependsOn_hidden (Ω := digits M.D (-n) n ∪ (dial ℓ (N + n) (μ e)).digits) ((M.dependsOn_read ..).mono (by simp)) (by simp))
      (by simp), ← aut_smul, ← fix, rampPairing_aut]
    exact ((liesOn_ones R _).smul _).response_eq_zero_of_disjoint (M.liesOn_mixed (K := ∅) (S := (↑U.lift.digits)ᶜ) W c T μ .zero (fun _ _ _ _ _ => rfl)
      (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp) (by simp) (by simp) 0 z) disjoint_compl_right
      (by rw [mean_smul _ (by positivity)]; simp) v a
  replace b₁ := b₁ 0; replace b₂ := b₂ 0
  generalize T.mixed W (M.marks c μ N n 0) 0 z = X, T.mixed (only W (μ · ≠ μ e)) (M.marks c μ N n 0) 0 z = X' at *
  have g : T.gain W (M.marks c μ N n 0) 0 z X = T.gain (only W (μ · ≠ μ e)) (M.marks c μ N n 0) 0 z X + T.respond κ (M.marks c μ N n 0 e) 0 z X := by
    simp only [Frobenius.gain, Rigid.only, s.injective.ne_iff, Finset.filter_ne', s.κ_eq, Finset.sum_erase_eq_sub m]; ring
  have r := respond_le_add (y := γ • X) (y' := 0) T s.confined s.nonneg ((b e).aut γ) (b e) (.const (c₀ / 16 + d2 X (γ • X))) (fun ζ _ v a => by
    have x := le_of_abs_le ((abs_rampPairing_sub_right v a (M.marks c μ N n δ e ζ) (γ • X) X).trans (mul_le_of_le_one_left (d2_nonneg ..) (M.norm_marks_le ..)))
    have y := ign.mark_response_le_coarse_add c U (M.plain_read n (μ e) ζ) (M.plain h n (μ e) e ζ) (show 0 ≤ (√N)⁻¹ by positivity) X v a
    have j := mul_le_mul ((d2_coarse (n := n) (k := μ e) c U (M.plain_read n (μ e) ζ) (h.fin e ζ) (by simp [u])).trans large) d (d2_nonneg ..) (by positivity)
    rw [zero] at y; rw [d2_comm] at x; rw [eq, rampPairing_zero_right]; unfold Frame.marks at x ⊢
    linarith [mul_le_mul_of_nonneg_left size (slack_nonneg c n)]) 0 z
  rw [T.respond_aut, T.total_mul_const, show T.respond κ _ 0 z 0 = 0 by simp [Frobenius.respond]] at r
  rw [Real.dist_eq, abs_lt] at a₁ a₂; rw [abs_le] at b₁ b₂
  linarith [sq_nonneg (d2 X X'), mul_le_mul_of_nonneg_right two (add_nonneg (by positivity : 0 ≤ c₀ / 16) (d2_nonneg X (γ • X)))]

end FiniteCoverTheory.Rigid.Persist
