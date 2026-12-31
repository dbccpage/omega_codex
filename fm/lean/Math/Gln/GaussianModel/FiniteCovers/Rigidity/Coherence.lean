import Gln.GaussianModel.FiniteCovers.Rigidity.Markings
import Gln.GaussianModel.FiniteCovers.Averages.MixedMarkingLaws
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.RemoteFilter

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology
open Entropy (Leads)

theorem exists_tendsto_of_le {a e : ℕ → ℝ} (p : ∀ n, 0 ≤ a n) (t : Tendsto e atTop (𝓝 0)) (l : ∀ n n', n ≤ n' → a n' ≤ a n + e n) :
    ∃ b, Tendsto a atTop (𝓝 b) := by
  have B : BddBelow (Set.range fun n => a n + e n) := ⟨0, Set.forall_mem_range.2 fun n => (p n).trans (l n n le_rfl)⟩
  refine ⟨⨅ n, a n + e n, tendsto_order.2 ⟨fun b h => ?_, fun b h => ?_⟩⟩
  · filter_upwards [t.eventually_lt_const (sub_pos.2 h)] with n k; linarith [ciInf_le B n]
  · obtain ⟨n, k⟩ := exists_lt_of_ciInf_lt h; exact eventually_atTop.2 ⟨n, fun _ m => (l _ _ m).trans_lt k⟩

variable {Z : Flow} {ι : Type} (W : Loads Z ι)

theorem exists_support : ∃ B ≥ 0, ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → |Z.pos ζ| ≤ B := by
  choose B b using fun i => (W.confined i).support
  obtain ⟨C, p, l⟩ := ((eventually_ge_atTop 0).and (W.index.eventually_all.2 fun i _ => eventually_ge_atTop (B i))).exists
  exact ⟨C, p, fun i m ζ n => (b i ζ n).trans (l i m)⟩

theorem Frame.exists_row_le (M : Frame Z) (μ : ι → ℕ) : ∃ B ≥ 0, ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → μ i * ‖M.row ζ‖ ≤ B := by
  choose B b using fun i => (W.confined i).hasCompactSupport.isCompact.exists_bound_of_continuousOn M.continuous_row.continuousOn
  obtain ⟨C, p, l⟩ := ((eventually_ge_atTop 0).and (W.index.eventually_all.2 fun i _ => eventually_ge_atTop (μ i * B i))).exists
  exact ⟨C, p, fun i m ζ n => le_trans (by gcongr; exact b i ζ (subset_tsupport _ n)) (l i m)⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z) {m : ι → Z → L.SubspaceFlag} {B : ℝ}

theorem exists_burden_le : ∃ B ≥ 0, ∀ z, T.burden W z ≤ B := by
  choose B b using fun i => (T.bddReal_total (W.confined i) measurable_id).bounded
  have l z : T.burden W z ≤ ∑ i ∈ W.index, B i := Finset.sum_le_sum fun i _ => le_of_abs_le (b i z)
  exact ⟨_, (T.burden_nonneg W 1).trans (l 1), l⟩

theorem weigh_le {f : ι → Z → ℝ} {a : ℝ} (z) (h : ∀ i, BddReal (f i)) (l : ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → f i ζ ≤ a) :
    T.weigh W z f ≤ T.burden W z * a := (T.weigh_mono W z h (fun _ => .const a) l).trans_eq (by simp)

theorem norm_le_burden (h : ∀ i, BddFlags (m i)) (l : ∀ i ζ, ‖m i ζ‖ ≤ 1) (t z) : ‖T.mixed W m t z‖ ≤ T.burden W z :=
  (T.norm_mixed_le W h t z).trans ((weigh_le W T z (fun i => (h i).norm) fun i _ ζ _ => l i ζ).trans_eq (mul_one _))

theorem tendsto_remoteBandCoherence [SlidingFunctions.Values T] (h : ConstantMarks B m) : Tendsto (‖T.mixed W m 0 ·‖ ^ 2) (remote Z) (𝓝 (T.remoteBandCoherence W m)) :=
  tendsto_remote ((T.bddFlags_mixed W h.bddFlags measurable_const measurable_id).norm.pow 2) <| tendsto_order.2
    ⟨fun _ n => .of_forall fun _ => n.trans_le (by positivity), fun _ p => (T.mean_remoteBandCoherence W h _ (half_pos p)).mono fun _ l => (l 0).trans_lt (half_lt_self p)⟩

namespace Frame
variable {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} {δ δ' : ι → Z → Controls ℓ → UnitAddCircle} (M : Frame Z) (c : Leads R) (μ : ι → ℕ)

def coh (N : ℕ) (δ : ι → Z → Controls ℓ → UnitAddCircle) : ℝ := limUnder atTop fun n => T.remoteBandCoherence W (M.marks c μ N n δ)

variable [NeZero N]

variable (N) in
theorem exists_level : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ δ, IsShift δ → ∀ n n', n ≤ n' → ∀ t z,
    ‖T.mixed W (M.marks c μ N n' δ) t z‖ ≤ ‖T.mixed W (M.marks c μ N n δ) t z‖ + e n := by
  obtain ⟨A, p, a⟩ := M.exists_row_le W μ
  obtain ⟨B, -, b⟩ := exists_burden_le W T
  refine ⟨fun n => B * (2 * slack c n + perturbationRadius c (ℓ ^ N * (M.D * A) / ℓ ^ n)), ?_, fun δ h n n' l t z => ?_⟩
  · simpa using (((slack_arbitrarily_small c).const_mul 2).add (tendsto_perturbationRadius c ((tendsto_base_pow (ℓ := ℓ)).const_div_atTop _))).const_mul B
  have k n := M.bddFlags_marks (N := N) (n := n) c μ h
  refine (T.norm_le_given W (k n') t z (R := (√N)⁻¹ • R.q (ones (digits M.D n n'))) (k n) (M.constantMarks c μ h).neutral
    ((R.neutral_q _).smul (isLat_class _) _) (fun i _ ζ => M.liesOn_marks c μ (S := (↑(digits M.D n n'))ᶜ) (dependsOn_univ _)
      (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp; omega) (by simp) (by simp))
    (((liesOn_ones R _).smul _).compl disjoint_compl_right)).trans (add_le_add le_rfl ?_)
  refine (weigh_le W T z (fun i => ((k n' i).add (.const _)).d2 ((k n i).add (.const _))) fun i m ζ s => ?_).trans
    (mul_le_mul_of_nonneg_right (b z) (add_nonneg (by linarith [slack_nonneg c n]) (wobble_nonneg c (by positivity))))
  refine (M.d2_marks_level c μ h l i ζ le_rfl).trans ?_; gcongr; exact a i m ζ s

variable [SlidingFunctions.Values T]

theorem tendsto_coh (h : IsShift δ) : Tendsto (fun n => T.remoteBandCoherence W (M.marks c μ N n δ)) atTop (𝓝 (M.coh W T c μ N δ)) := by
  obtain ⟨e, t, l⟩ := M.exists_level W T N c μ
  have k n := M.constantMarks (N := N) (n := n) c μ h
  obtain ⟨b, r⟩ := exists_tendsto_of_le (a := fun n => √(T.remoteBandCoherence W (M.marks c μ N n δ))) (fun _ => Real.sqrt_nonneg _) t fun n n' m =>
    le_of_tendsto_of_tendsto' (tendsto_remoteBandCoherence W T (k n')).sqrt ((tendsto_remoteBandCoherence W T (k n)).sqrt.add_const _) fun z => by
      simpa only [Real.sqrt_sq (Flag.norm_nonneg _)] using l δ h n n' m 0 z
  exact tendsto_nhds_limUnder ⟨_, (r.pow 2).congr fun n => Real.sq_sqrt (T.remoteBandCoherence_nonneg W (k n))⟩

theorem coh_nonneg (h : IsShift δ) : 0 ≤ M.coh W T c μ N δ :=
  ge_of_tendsto' (M.tendsto_coh W T c μ h) fun _ => T.remoteBandCoherence_nonneg W (M.constantMarks c μ h)

variable (N) in
theorem exists_controls : ∃ B, ∀ (n δ δ') (K : Finset ℕ), IsShift δ → IsShift δ' → (∀ i ζ, DependsOn (δ i ζ) (↑K)ᶜ) → (∀ i ζ, DependsOn (δ' i ζ) K) →
    √(T.remoteBandCoherence W (M.marks c μ N n (δ + δ'))) ≤ √(T.remoteBandCoherence W (M.marks c μ N n δ)) + B * slack c n := by
  obtain ⟨B, -, b⟩ := exists_burden_le W T
  refine ⟨B, fun n δ δ' K h h' a d => ?_⟩
  have k := M.constantMarks (N := N) (n := n) c μ h
  have k' := M.constantMarks (N := N) (n := n) c μ (h.add h')
  refine le_of_tendsto_of_tendsto' (tendsto_remoteBandCoherence W T k').sqrt ((tendsto_remoteBandCoherence W T k).sqrt.add_const _) fun z => ?_
  simp only [Real.sqrt_sq (Flag.norm_nonneg _)]
  refine (T.norm_le_given W k'.bddFlags 0 z (R := (√N)⁻¹ • R.q (ones (K.image .inr))) k.bddFlags k'.neutral
    ((R.neutral_q _).smul (isLat_class _) _) (fun i _ ζ => M.liesOn_marks c μ (S := (↑(K.image Sum.inr : Finset SlidingFunctions.Digit))ᶜ) (a i ζ)
      (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp) (by simp) (by simp))
    (((liesOn_ones R _).smul _).compl disjoint_compl_right)).trans (add_le_add le_rfl ?_)
  exact (weigh_le W T z (fun i => ((k'.bddFlags i).add (.const _)).d2 ((k.bddFlags i).add (.const _))) fun i _ ζ _ =>
    M.d2_marks_controls c μ h (a i ζ) (d i ζ) le_rfl).trans (mul_le_mul_of_nonneg_right (b z) (slack_nonneg c n))

theorem coh_add_le (h : IsShift δ) (h' : IsShift δ') {K : Finset ℕ} (a : ∀ i ζ, DependsOn (δ i ζ) (↑K)ᶜ) (d : ∀ i ζ, DependsOn (δ' i ζ) K) :
    M.coh W T c μ N (δ + δ') ≤ M.coh W T c μ N δ := by
  obtain ⟨B, b⟩ := M.exists_controls W T N c μ
  exact (Real.sqrt_le_sqrt_iff (M.coh_nonneg W T c μ h)).1 (le_of_le_of_eq (le_of_tendsto_of_tendsto' (M.tendsto_coh W T c μ (h.add h')).sqrt
    ((M.tendsto_coh (N := N) W T c μ h).sqrt.add ((slack_arbitrarily_small c).const_mul B)) fun n => b n _ _ K h h' a d) (by simp))

variable (N) in
theorem remoteBandCoherence_le_zero {ε : ℝ} (p : 0 < ε) : ∀ᶠ n in atTop, ∀ δ, IsShift δ → T.remoteBandCoherence W (M.marks c μ N n δ) ≤ M.coh W T c μ N 0 + ε := by
  obtain ⟨B, b⟩ := M.exists_controls W T N c μ
  have t := ((M.tendsto_coh (N := N) W T c μ .zero).sqrt.add ((slack_arbitrarily_small c).const_mul B)).pow 2
  rw [mul_zero, add_zero, Real.sq_sqrt (M.coh_nonneg W T c μ .zero)] at t
  filter_upwards [t.eventually_le_const (lt_add_of_pos_right _ p)] with n l δ h
  obtain ⟨K, d⟩ := h.2
  exact le_trans (Real.sqrt_le_iff.1 (by simpa using b n 0 δ K .zero h (fun _ _ _ _ _ => rfl) d)).2 l

theorem coh_le_zero (h : IsShift δ) : M.coh W T c μ N δ ≤ M.coh W T c μ N 0 :=
  h.2.elim fun _ d => by simpa using M.coh_add_le W T c μ .zero h (fun _ _ _ _ _ => rfl) d

end Frame
end FiniteCoverTheory.Rigid
