import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import Gln.ForMathlib.Compatibility.MemLp

namespace ProPGrothendieck.NumberFieldCase₂
theorem summable_bounded_mul_pow_of_norm_lt_one {K : Type} [NormedField K] [CompleteSpace K] {a : ℕ → K} {M : ℝ} (h : ∀ n, ‖a n‖ ≤ M) {e : K} (he : ‖e‖ < 1) : Summable fun n => a n * e ^ n :=
  .of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg e) he).mul_left M) fun n => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (h n) (by positivity)
theorem finite_zeros_open_disc_of_max_coeff {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] {M : ℝ} (M0 : 0 < M) (N : ℕ) : ∀ a : ℕ → K, (∀ n, ‖a n‖ ≤ M) → ‖a N‖ = M →
    {e : K | ‖e‖ < 1 ∧ HasSum (fun n => a n * e ^ n) 0}.Finite := by
  have key : ∀ (a : ℕ → K) (z : K), (∀ n, ‖a n‖ ≤ M) → ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) 0 → ∃ T : ℕ → K, T 0 = 0 ∧ ∀ k, ‖T k‖ ≤ M ∧ T k = a k + z * T (k + 1) ∧ (‖a k‖ = M → ‖T k‖ = M) := fun a z h hz s => by
    have b : ∀ k, ‖∑' m, a (m + k) * z ^ m‖ ≤ M := fun k => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg M0.le fun m => by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)).trans (h _)
    have c : ∀ k, ∑' m, a (m + k) * z ^ m = a k + z * ∑' m, a (m + (k + 1)) * z ^ m := fun k => by
      rw [(summable_bounded_mul_pow_of_norm_lt_one (fun n => h (n + k)) hz).tsum_eq_zero_add, ← tsum_mul_left, zero_add, pow_zero, mul_one]
      exact congrArg _ (tsum_congr fun m => by rw [add_right_comm, add_assoc]; ring)
    refine ⟨fun k => ∑' m, a (m + k) * z ^ m, s.tsum_eq, fun k => ⟨b k, c k, fun e => ?_⟩⟩
    have d : ‖z * ∑' m, a (m + (k + 1)) * z ^ m‖ < ‖a k‖ := by
      rw [norm_mul, e]
      exact (mul_le_mul_of_nonneg_left (b _) (norm_nonneg z)).trans_lt (mul_lt_of_lt_one_left M0 hz)
    exact (congrArg norm (c k)).trans (((IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm d.ne').trans (max_eq_left d.le)).trans e)
  induction N with
  | zero =>
    refine fun a h e => Set.finite_empty.subset fun z ⟨hz, s⟩ => ?_
    obtain ⟨T, t0, t⟩ := key a z h hz s
    exact M0.ne (by rw [← (t 0).2.2 e, t0, norm_zero])
  | succ N ih =>
    intro a h e
    obtain o | ⟨z, hz, s⟩ := Set.eq_empty_or_nonempty {e : K | ‖e‖ < 1 ∧ HasSum (fun n => a n * e ^ n) 0}
    · exact o ▸ Set.finite_empty
    obtain ⟨T, t0, t⟩ := key a z h hz s
    refine ((ih (fun k => T (k + 1)) (fun k => (t _).1) ((t _).2.2 e)).insert z).subset fun y ⟨hy, u⟩ => or_iff_not_imp_left.2 fun n => ⟨hy, ?_⟩
    obtain ⟨S, v⟩ := summable_bounded_mul_pow_of_norm_lt_one (fun k => (t (k + 1)).1) hy
    have v1 : HasSum (fun k => T k * y ^ k) (0 + z * S) := by
      convert u.add (v.mul_left z) using 2 with k
      rw [(t k).2.1]
      ring
    have v2 : HasSum (fun k => T k * y ^ k) (y * S) := (hasSum_nat_add_iff' 1).1 (by
      convert v.mul_left y using 1
      · exact funext fun k => by (try (ring))
      · simp [t0])
    have := v2.unique v1
    rw [zero_add, mul_eq_mul_right_iff] at this
    exact this.resolve_left n ▸ v
theorem seriesInfiniteZerosStatement_holds : SeriesInfiniteZerosStatement := by
  intro p hp b h
  by_contra n
  obtain ⟨N, N0, m⟩ := (InvImage.wf (fun n => (b n).valuation) Nat.lt_wfRel.wf).has_min {n | b n ≠ 0} (Function.ne_iff.1 n)
  refine h ?_
  simp only [Algebra.smul_def]
  refine finite_zeros_open_disc_of_max_coeff (norm_pos_iff.2 N0) N _ (fun k => ?_) (norm_algebraMap' _ _)
  rw [norm_algebraMap', PadicInt.padic_norm_e_of_padicInt]
  by_cases o : b k = 0
  · simp [o]
  rw [PadicInt.norm_eq_zpow_neg_valuation o, PadicInt.norm_eq_zpow_neg_valuation N0]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.1.one_le) (neg_le_neg (by exact_mod_cast not_lt.1 (m k o)))
end ProPGrothendieck.NumberFieldCase₂
