import Gln.GaussianModel.FiniteCovers.Rigidity.Coherence

noncomputable section
namespace FiniteCoverTheory.Rigid.Ladder
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real

def phases (s : Set ℕ) : Set SlidingFunctions.Digit := {j | ∃ l ∈ s, ∃ e, digit 1 l e = j}

@[simp] theorem digit_mem_phases {r l e s} : digit r l e ∈ phases s ↔ r = 1 ∧ l ∈ s := by simp only [phases, Set.mem_ofPred, digit_inj]; grind

theorem phases_subset {s S} : phases s ⊆ S ↔ ∀ l ∈ s, ∀ e, digit 1 l e ∈ S := by unfold phases; grind

variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Entropy.Leads R)

theorem liesOn_phase (k) : LiesOn R (phases {k}) (mark c N n k fun _ => 0) := liesOn_mark c (fun _ _ _ => rfl) (by simp)

variable (N n) in
theorem exists_sum (s : Finset ℕ) : ∃ y : L.SubspaceFlag, y.In (Neutral ·) ∧ LiesOn R (phases s) y ∧ ‖y‖ ^ 2 ≤ s.card ∧
    ∀ k ∈ s, ∃ y', LiesOn R (phases (s \ {k})) y' ∧ y = y' + mark c N n k fun _ => 0 := by
  have zero S : LiesOn R S 0 := by simpa using (liesOn_ones R ∅).mono (S' := S) (by simp)
  induction s using Finset.induction with
  | empty => exact ⟨0, by simpa using R.neutral_q 0, zero _, by simp⟩
  | insert a s m h =>
    obtain ⟨y, k, o, l, h⟩ := h
    have f := R.factors (disjoint_compl_right (a := phases {a}))
    have oa := liesOn_phase (N := N) (n := n) c a
    refine ⟨_, (neutral_mark c N n a _).add k (isLat_class _) (closed_neutral _), (oa.mono (by simp [phases_subset])).add
      (o.mono (by simp +contextual [phases_subset])), ?_, Finset.forall_mem_insert .. |>.2 ⟨⟨y, o.mono ?_, add_comm ..⟩, fun j i => ?_⟩⟩
    · rw [Flag.norm_add_sq, f.pair_eq oa (o.mono (by simp [phases_subset]; grind)), Finset.card_insert_of_notMem m, mean_mark]
      push_cast; nlinarith [norm_mark_le c N n a fun _ => 0, Flag.norm_nonneg (mark c N n a fun _ => 0)]
    · simp [phases_subset]; grind
    obtain ⟨y, r, rfl⟩ := h j i
    refine ⟨_, (oa.mono ?_).add (r.mono ?_), (f.add_assoc oa (r.mono ?_) ((liesOn_phase c j).mono ?_)).symm⟩ <;> simp [phases_subset] <;> grind

theorem le_norm_mark [NeZero N] (l : 4 * c.C ≤ √N) {g k} (p : Plain g) : 3 / 4 ≤ ‖mark c N n k g‖ := by
  have v := p.isVariable (N := N) (n := n) (μ := k)
  have s : 0 < √N := by linarith [c.C_pos]
  have := neg_le_of_abs_le ((abs_norm_sub_le ..).trans (c.near v))
  rw [Flag.norm_smul _ (by positivity), R.norm_flag v.reads_lead, inv_mul_cancel₀ s.ne'] at this
  unfold mark; linarith [show c.C / √N ≤ 4⁻¹ from (div_le_iff₀ s).2 (by linarith)]

theorem le_remoteBandCoherence [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ι : Type} (T : SlidingFunctions.Tower D Z) [SlidingFunctions.Values T] [NeZero N]
    (M : Frame Z) (W : Loads Z ι) (μ) (l : 4 * c.C ≤ √N) (s : slack c n ≤ 16⁻¹) :
    (∑ i ∈ W.index, ∫ ζ, W.κ i ζ) ^ 2 ≤ T.remoteBandCoherence W (M.marks c μ N n 0) * (4 * (W.index.card + 2 * M.D * n / N)) := by
  obtain ⟨y, k, o, b, h⟩ := exists_sum N n c (W.index.image μ)
  have cm := M.constantMarks (N := N) (n := n) c μ .zero
  have oϱ := (liesOn_ones R (digits M.D (-n) n)).smul (√N)⁻¹
  set ϱ := (√N)⁻¹ • R.q (ones (digits M.D (-n) n))
  have sq : ‖y + ϱ‖ ^ 2 ≤ W.index.card + 2 * M.D * n / N := by
    rw [Flag.norm_add_sq, (R.factors disjoint_compl_left).pair_eq (o.mono (by simp [phases_subset])) oϱ, Flag.norm_smul _ (by positivity),
      R.norm_ones, mean_smul _ (by positivity), R.mean_q, mul_pow, inv_pow, sq_sqrt (by simp), sq_sqrt (Nat.cast_nonneg _), card_digits,
      show (n - -n : ℤ).toNat = 2 * n by omega]
    grw [b, Finset.card_image_le]; push_cast; exact le_of_eq (by ring)
  have half i (m : i ∈ W.index) ζ : 2⁻¹ ≤ pair (M.marks c μ N n 0 i ζ) (y + ϱ) := by
    obtain ⟨y, r, rfl⟩ := h _ (Finset.mem_image_of_mem μ m)
    have f := R.factors (disjoint_compl_right (a := phases (↑(W.index.image μ) \ {μ i})))
    have a := (liesOn_phase (N := N) (n := n) c (μ i)).mono (S' := (phases (↑(W.index.image μ) \ {μ i}))ᶜ) (by simp [phases_subset])
    have d : ↑(digits M.D (-n) n) ⊆ (phases (↑(W.index.image μ) \ {μ i}))ᶜ := fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp
    rw [f.add_assoc r a (oϱ.mono d), add_comm y, pair_comm,
      f.symm.pair_add_left (a.add (oϱ.mono d)) r (M.liesOn_marks c μ (dependsOn_univ _) d (by simp) (by simp [phases])), cm.mean_eq]
    have u := d2_carry (N := N) (n := n) (μ := μ i) c (.const 0) (by simp) (fun _ _ _ => rfl) (M.dependsOn_read n (μ i) ζ) le_rfl
    simp only [Frame.marks, Pi.zero_apply, _root_.add_zero, _root_.zero_add] at u ⊢
    have p := M.plain_read (ℓ := ℓ) n (μ i) ζ
    have v := le_of_abs_le ((abs_pair_sub_le ..).trans (mul_le_mul u (norm_mark_le c N n (μ i) (M.read n (μ i) ζ)) (Flag.norm_nonneg _) (slack_nonneg c n)))
    have w : 0 ≤ pair (mark c N n (μ i) (M.read n (μ i) ζ)) ϱ := by
      rw [pair_smul_right _ _ (by positivity)]; exact mul_nonneg (by positivity) (pair_mark_nonneg c p (by simp))
    rw [pair_add_self] at v; nlinarith [le_norm_mark (n := n) (k := μ i) c l p]
  have main := le_trans (Finset.sum_le_sum fun i m => integral_mono ((W.confined i).integrable_volume.mul_const _)
    ((W.confined i).mul ((cm.bddFlags i).pair (.const _))).integrable_volume fun ζ => mul_le_mul_of_nonneg_left (half i m ζ) (W.nonneg i ζ))
    (T.le_sqrt_remoteBandCoherence W cm (x := y + ϱ) (k.add ((R.neutral_q _).smul (isLat_class _) _) (isLat_class _) (closed_neutral _)))
  simp only [integral_mul_const, ← Finset.sum_mul] at main
  have := pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg (W.nonneg i)) (by simp)) main 2
  rw [mul_pow √_, sq_sqrt (T.remoteBandCoherence_nonneg W cm)] at this
  linarith [mul_le_mul_of_nonneg_left sq (T.remoteBandCoherence_nonneg W cm)]

end FiniteCoverTheory.Rigid.Ladder
