import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open Polynomial Filter
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
theorem norm_sub_eq_max_of_norm_le_norm_sub {z a : K} (h : ‖z‖ ≤ ‖z - a‖) : ‖z - a‖ = max ‖z‖ ‖a‖ := by
  refine le_antisymm (by simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max z (-a)) (max_le h ?_)
  simpa [h, norm_sub_rev a z] using IsUltrametricDist.norm_add_le_max z (a - z)
theorem norm_sub_eq_max_of_norm_ne_norm {z a : K} (h : ‖z‖ ≠ ‖a‖) : ‖z - a‖ = max ‖z‖ ‖a‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z) (y := -a) (by simpa)
theorem norm_eval_le_of_coeff_mul_pow_le (P : K[X]) (z : K) {M : ℝ} (h : ∀ i, ‖P.coeff i‖ * ‖z‖ ^ i ≤ M) : ‖P.eval z‖ ≤ M := by
  rw [eval_eq_sum_range]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_trans (by positivity) (h 0)) fun i _ => by simpa using h i
variable [IsAlgClosed K]
theorem exists_generic_point_on_circle {A : Set K} (hA : A.Finite) (c : K) {b : K} (hb : b ≠ 0) : ∃ z, ‖z - c‖ = ‖b‖ ∧ ∀ a ∈ A, ‖z - a‖ = max ‖b‖ ‖a - c‖ := by
  classical
  have b0 := norm_pos_iff.2 hb
  let S := insert c (hA.toFinset.filter (‖· - c‖ ≤ ‖b‖))
  have hS : ∀ a ∈ S, ‖a - c‖ ≤ ‖b‖ := fun a h => by
    rcases Finset.mem_insert.1 h with rfl | h
    · simp
    · exact (Finset.mem_filter.1 h).2
  have cS : c ∈ S := Finset.mem_insert_self _ _
  have n0 : S.card ≠ 0 := Finset.card_ne_zero.2 ⟨c, cS⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (∏ a ∈ S, (X - C a) - C (b ^ S.card)) (fun h => n0 (by
    have := natDegree_eq_of_degree_eq_some (n := 0) h
    rw [natDegree_sub_C, natDegree_prod_of_monic _ (fun a => X - C a) fun a _ => monic_X_sub_C a] at this
    simpa using this))
  have e : ∏ a ∈ S, ‖z - a‖ = ∏ a ∈ S, ‖b‖ := by
    simp only [IsRoot, eval_sub, eval_prod, eval_X, eval_C, sub_eq_zero] at hz
    rw [← norm_prod, hz, norm_pow, Finset.prod_const]
  have d : ∀ a, z - a = z - c - (a - c) := fun a => by ring
  have l : ‖z - c‖ ≤ ‖b‖ := not_lt.1 fun l => (Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => b0) (fun a h => by
    rw [d, norm_sub_eq_max_of_norm_ne_norm ((hS a h).trans_lt l).ne']; exact lt_max_of_lt_left l) ⟨c, cS⟩).ne' e
  have u : ∀ a ∈ S, ‖z - a‖ ≤ ‖b‖ := fun a h => by
    rw [d, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le l (by simpa only [norm_neg] using hS a h))
  have q : ∀ a ∈ S, ‖z - a‖ = ‖b‖ := fun a h => (u a h).eq_of_not_lt fun k => by
    have : ∏ a ∈ S, ‖z - a‖ ≠ 0 := e ▸ (Finset.prod_pos fun _ _ => b0).ne'
    exact (Finset.prod_lt_prod₀ (fun a h => (norm_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.1 this a h)) u ⟨a, h, k⟩).ne e
  refine ⟨z, q c cS, fun a h => ?_⟩
  rcases le_or_gt ‖a - c‖ ‖b‖ with k | k
  · rw [max_eq_left k]; exact q a (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hA.mem_toFinset.2 h, k⟩))
  · rw [d, norm_sub_eq_max_of_norm_ne_norm (l.trans_lt k).ne, q c cS]
theorem exists_generic_point_on_circle_of_eventually {A : Set K} (hA : A.Finite) (c : K) {b : K} (hb : b ≠ 0) {Q : K → Prop} (hQ : ∀ᶠ z in cofinite, Q z) :
    ∃ z, Q z ∧ ‖z - c‖ = ‖b‖ ∧ ∀ a ∈ A, ‖z - a‖ = max ‖b‖ ‖a - c‖ := by
  obtain ⟨z, h, k⟩ := exists_generic_point_on_circle (hA.union (eventually_cofinite.1 hQ)) c hb
  refine ⟨z, by_contra fun n => ?_, h, fun a m => k a (.inl m)⟩
  have := k z (.inr n)
  rw [sub_self, norm_zero] at this
  exact (lt_max_of_lt_left (norm_pos_iff.2 hb)).ne this
theorem gauss_norm_coeff_mul_pow_le_norm_eval_of_generic (P : K[X]) (z : K) (h : ∀ a ∈ P.roots, ‖z‖ ≤ ‖z - a‖) (i : ℕ) : ‖P.coeff i‖ * ‖z‖ ^ i ≤ ‖P.eval z‖ := by
  induction hn : P.natDegree generalizing P i with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero hn]
    cases i <;> simp
  | succ n ih =>
    have P0 : P ≠ 0 := fun e => by simp [e] at hn
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P (fun e => by simp [natDegree_eq_of_degree_eq_some (n := 0) e] at hn)
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 ha
    have Q0 := right_ne_zero_of_mul P0
    rw [natDegree_mul (X_sub_C_ne_zero a) Q0, natDegree_X_sub_C] at hn
    rw [roots_mul P0, roots_X_sub_C] at h
    have k := fun i => ih Q (fun a m => h a (Multiset.mem_add.2 (.inr m))) i (by omega)
    have f := norm_sub_eq_max_of_norm_le_norm_sub (h a (by simp))
    have m : ∀ i, ‖a * Q.coeff i‖ * ‖z‖ ^ i ≤ max ‖z‖ ‖a‖ * ‖Q.eval z‖ := fun i => by
      rw [norm_mul, mul_assoc]; exact mul_le_mul (le_max_right _ _) (k i) (by positivity) (by positivity)
    rw [eval_mul, norm_mul, eval_sub, eval_X, eval_C, f, sub_mul, coeff_sub, coeff_C_mul]
    cases i with
    | zero => simpa using m 0
    | succ i =>
      rw [coeff_X_mul, sub_eq_add_neg]
      refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)).trans ?_
      rw [max_mul_of_nonneg _ _ (by positivity), norm_neg]
      refine max_le ?_ (m _)
      rw [pow_succ, ← mul_assoc, mul_comm]; exact mul_le_mul (le_max_left _ _) (k i) (by positivity) (by positivity)
end ProPGrothendieck.SenTheoryCharts
