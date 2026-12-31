import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.ContractedVectorsDescent
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K}
open scoped ZeroAtInfty
section
variable {V : Type} [NormedAddCommGroup V]

private theorem rec0 (z y : ℕ → V) (hy : Tendsto y atTop (nhds 0))
    (h : ∀ n, ‖z (n + 1)‖ ≤ ‖z n‖ / 2 + ‖y n‖) : Tendsto z atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hy ⊢
  simp only [dist_zero_right] at hy ⊢
  intro ε he
  obtain ⟨N, hN⟩ := hy (ε / 4) (by positivity)
  have b : ∀ k, ‖z (N + k)‖ ≤ ε / 2 + (1 / 2) ^ k * ‖z N‖ := by
    intro k
    induction k with
    | zero => simp; positivity
    | succ k ih =>
      have := h (N + k)
      have := hN (N + k) (by omega)
      rw [← add_assoc, pow_succ]; linarith
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const ‖z N‖
  rw [zero_mul] at t
  obtain ⟨M, hM⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N + M, fun n hn => ?_⟩
  have := b (n - N)
  have := hM (n - N) (by omega)
  rw [show N + (n - N) = n by omega] at *
  linarith

theorem exists_uniform_norm_iterate_le [NormedSpace K V] (hs : ∀ x, ‖si x‖ = ‖x‖) (φ : V →+ V)
    (hφ : ∀ (c : K) v, φ (c • v) = si c • φ v) (s : Finset ℕ) (g : ℕ → V)
    (hg : ∀ u, Tendsto (fun n => φ^[n] (g u)) atTop (nhds 0))
    (H : ∀ m, Tendsto (fun n => φ^[n] m) atTop (nhds 0) → ∃ (c : ℕ → K) (t : V), (∀ u, ‖c u‖ ≤ ‖m‖) ∧
      m = t + ∑ u ∈ s, c u • g u ∧ ‖φ t‖ ≤ ‖m‖ / 2 ∧ Tendsto (fun n => φ^[n] t) atTop (nhds 0)) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (nhds 0) ∧
      ∀ n m, Tendsto (fun n => φ^[n] m) atTop (nhds 0) → ‖φ^[n] m‖ ≤ a n * ‖m‖ := by
  let y : ℕ → ℝ := fun n => ∑ u ∈ s, ‖φ^[n + 1] (g u)‖
  let a : ℕ → ℝ := fun n => Nat.rec 1 (fun n x => x / 2 + y n) n
  have a1 : ∀ n, a (n + 1) = a n / 2 + y n := fun _ => rfl
  have a0 : ∀ n, 0 ≤ a n := fun n => by
    induction n with
    | zero => exact zero_le_one
    | succ n ih => rw [a1]; positivity
  refine ⟨a, rec0 a y ?_ fun n => ?_, fun n => ?_⟩
  · simpa [y] using tendsto_finsetSum s fun u _ => ((tendsto_add_atTop_iff_nat 1).2 (hg u)).norm
  · rw [a1]; refine (norm_add_le _ _).trans_eq ?_; simp
  induction n with
  | zero => intro m _; simp [a]
  | succ n ih =>
    intro m hm
    obtain ⟨c, t, hc, e, ht, ht'⟩ := H m hm
    have := ih (φ t) ((tendsto_add_atTop_iff_nat 1).2 ht')
    conv_lhs => rw [e, iterate_map_add, iterate_addMonoidHom_sum]
    rw [a1, add_mul, Finset.sum_mul]
    refine norm_add_le_of_le (this.trans ?_) (norm_sum_le_of_le _ fun u _ => ?_)
    · have := a0 n; nlinarith
    · rw [iterate_smul_of_semilinear φ hφ, norm_smul, norm_iterate_eq hs, mul_comm]; gcongr; exact hc u
end

theorem exists_dual_sequences_of_linearIndependent {D : ℕ} {la : Fin D → ℕ → K} (h : LinearIndependent K la) :
    ∃ (h0 : ℕ) (v : Fin D → ℕ → K), (∀ j u, h0 ≤ u → v j u = 0) ∧
      ∀ i j, ∑' u, la i u * v j u = if i = j then 1 else 0 := by
  have := span_flip_eq_top_iff_linearIndependent.2 h
  choose v hv using fun j => Finsupp.mem_span_range_iff_exists_finsupp.1
    (this ▸ Submodule.mem_top : Pi.single j (1 : K) ∈ Submodule.span K (Set.range (flip la)))
  obtain ⟨h0, hh⟩ := (Finset.univ.biUnion fun j => (v j).support).exists_nat_subset_range
  refine ⟨h0, fun j => v j, fun j u hu => by_contra fun c => ?_, fun i j => ?_⟩
  · have := hh (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.2 c⟩)
    simp at this; omega
  · rw [tsum_eq_sum (s := (v j).support) fun u hu => by simp [Finsupp.notMem_support_iff.1 hu],
      ← Pi.single_apply, ← hv j, Finsupp.sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _

def zeroAtInftyOfNull (m : ℕ → K) (h : IsNullSequence₃ m) : C₀(ℕ, K) :=
  ⟨⟨m, continuous_of_discreteTopology⟩, by rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]⟩

theorem zeroAtInfty_null (v : C₀(ℕ, K)) : IsNullSequence₃ v := by
  have := zero_at_infty v
  rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at this

theorem zeroAtInfty_norm_apply_le (v : C₀(ℕ, K)) (n : ℕ) : ‖v n‖ ≤ ‖v‖ := v.toBCF.norm_coe_le_norm n

theorem zeroAtInfty_norm_le_of_forall_le (v : C₀(ℕ, K)) {B : ℝ} (hB : 0 ≤ B) (h : ∀ n, ‖v n‖ ≤ B) : ‖v‖ ≤ B :=
  (BoundedContinuousFunction.norm_le (f := v.toBCF) hB).2 h

def zeroAtInftySingle (u : ℕ) : C₀(ℕ, K) := zeroAtInftyOfNull (Pi.single u 1) (isNullSequence_single u 1)

theorem zeroAtInftySingle_apply (u n : ℕ) : (zeroAtInftySingle u : C₀(ℕ, K)) n = if n = u then 1 else 0 := Pi.single_apply _ _ _

theorem zeroAtInfty_finset_sum_apply {ι : Type} (s : Finset ι) (f : ι → C₀(ℕ, K)) (n : ℕ) : (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n :=
  map_sum (AddMonoidHom.mk' (fun v : C₀(ℕ, K) => v n) fun _ _ => rfl) f s

variable [IsUltrametricDist K] [CompleteSpace K]

theorem summable_mul_of_bounded_of_null {a b : ℕ → K} {A : ℝ} (ha : ∀ n, ‖a n‖ ≤ A) (hb : IsNullSequence₃ b) : Summable fun n => a n * b n := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (a := fun n => A * ‖b n‖) (fun n => by rw [norm_mul]; gcongr; exact ha n) ?_
  simpa using (Tendsto.norm hb).const_mul A

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem exists_bound_of_decaying_matrix {Φ : ℕ → ℕ → K} (h : HasDecayingEntries Φ) : ∃ A, 0 ≤ A ∧ ∀ u w, ‖Φ u w‖ ≤ A := by
  obtain ⟨k, hk⟩ := h 1 one_pos
  have p : 0 ≤ ∑ p ∈ Finset.range k ×ˢ Finset.range k, ‖Φ p.1 p.2‖ := by positivity
  refine ⟨1 + ∑ p ∈ Finset.range k ×ˢ Finset.range k, ‖Φ p.1 p.2‖, by linarith, fun u w => ?_⟩
  by_cases hu : k ≤ u
  · have := (hk u hu w).1; linarith
  by_cases hw : k ≤ w
  · have := (hk w hw u).2; linarith
  have := Finset.single_le_sum (f := fun p : ℕ × ℕ => ‖Φ p.1 p.2‖) (s := Finset.range k ×ˢ Finset.range k)
    (fun _ _ => norm_nonneg _) (a := (u, w)) (by simp; omega)
  linarith

omit [CompleteSpace K] in
theorem norm_ap_le (hs : ∀ x, ‖si x‖ = ‖x‖) (Φ : ℕ → ℕ → K) (u : ℕ) {A : ℝ} (h : ∀ w, ‖Φ u w‖ ≤ A)
    (v : C₀(ℕ, K)) : ‖ap si Φ v u‖ ≤ A * ‖v‖ := by
  have hA := (norm_nonneg _).trans (h 0)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun w => ?_
  rw [norm_mul, hs]
  exact mul_le_mul (h w) (zeroAtInfty_norm_apply_le v w) (norm_nonneg _) hA

theorem exists_semilinear_operator_of_hasDecayingEntries (hs : ∀ x, ‖si x‖ = ‖x‖) {Φ : ℕ → ℕ → K} (h : HasDecayingEntries Φ) :
    ∃ φ : C₀(ℕ, K) →+ C₀(ℕ, K), (∀ v, ⇑(φ v) = ap si Φ v) ∧ ∀ (c : K) v, φ (c • v) = si c • φ v := by
  obtain ⟨A, -, hA⟩ := exists_bound_of_decaying_matrix h
  have n : ∀ v : C₀(ℕ, K), IsNullSequence₃ (ap si Φ v) := fun v => Nul_iff_eventually_norm_le.2 fun ε he => by
    obtain ⟨k, hk⟩ := h (ε / (‖v‖ + 1)) (by positivity)
    refine ⟨k, fun u hu => (norm_ap_le hs Φ u (fun w => (hk u hu w).1) v).trans ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have s : ∀ (v : C₀(ℕ, K)) u, Summable fun w => Φ u w * si (v w) := fun v u =>
    summable_mul_of_bounded_of_null (hA u) (Nul_iff_eventually_norm_le.2 (by simpa only [hs] using Nul_iff_eventually_norm_le.1 (zeroAtInfty_null v)))
  refine ⟨AddMonoidHom.mk' (fun v => zeroAtInftyOfNull _ (n v)) fun x y => ?_, fun _ => rfl, fun c v => ?_⟩
  · ext u
    change ∑' w, Φ u w * si (x w + y w) = ∑' w, Φ u w * si (x w) + ∑' w, Φ u w * si (y w)
    simp only [map_add, mul_add]
    exact (s x u).tsum_add (s y u)
  · ext u
    change ∑' w, Φ u w * si (c * v w) = si c * ∑' w, Φ u w * si (v w)
    simp only [map_mul, mul_left_comm _ (si c), tsum_mul_left]

theorem exists_linearForm_eq_tsum_of_isNullSequence {la : ℕ → K} (h : IsNullSequence₃ la) : ∃ l : C₀(ℕ, K) →ₗ[K] K, ∀ m, l m = ∑' u, la u * m u := by
  obtain ⟨A, -, hA⟩ := exists_norm_le_of_isNullSequence h
  refine ⟨⟨⟨fun m => ∑' u, la u * m u, fun x y => ?_⟩, fun c v => ?_⟩, fun _ => rfl⟩
  · change ∑' u, la u * (x u + y u) = _
    simp only [mul_add]
    exact (summable_mul_of_bounded_of_null hA (zeroAtInfty_null x)).tsum_add (summable_mul_of_bounded_of_null hA (zeroAtInfty_null y))
  · change ∑' u, la u * (c * v u) = c * _
    simp only [mul_left_comm _ c, tsum_mul_left]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem coe_iterate_eq_iterate_ap {Φ : ℕ → ℕ → K} {φ : C₀(ℕ, K) →+ C₀(ℕ, K)} (f1 : ∀ v, ⇑(φ v) = ap si Φ v) (m : C₀(ℕ, K))
    (n : ℕ) : ⇑(φ^[n] m) = (ap si Φ)^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', f1, ih]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem Sm_iff_tendsto_iterate_zero {Φ : ℕ → ℕ → K} {φ : C₀(ℕ, K) →+ C₀(ℕ, K)} (f1 : ∀ v, ⇑(φ v) = ap si Φ v) (m : C₀(ℕ, K)) :
    HasNullIterates si Φ m ↔ Tendsto (fun n => φ^[n] m) atTop (nhds 0) := by
  simp only [HasNullIterates, ← coe_iterate_eq_iterate_ap f1, Metric.tendsto_atTop, dist_zero_right]
  constructor
  · intro H ε he
    obtain ⟨n, hn⟩ := H.2 (ε / 2) (by positivity)
    exact ⟨n, fun i hi => (zeroAtInfty_norm_le_of_forall_le _ (by positivity) (hn i hi)).trans_lt (half_lt_self he)⟩
  · refine fun H => ⟨zeroAtInfty_null m, fun ε he => ?_⟩
    obtain ⟨n, hn⟩ := H ε he
    exact ⟨n, fun i hi u => (zeroAtInfty_norm_apply_le _ u).trans (hn i hi).le⟩

omit [CompleteSpace K] in
theorem norm_tsum_mul_tail_le {a b : ℕ → K} {h : ℕ} {ε B : ℝ} (he : 0 ≤ ε) (ha : ∀ u, h ≤ u → ‖a u‖ ≤ ε)
    (hb : ∀ u, ‖b u‖ ≤ B) (h0 : ∀ u, u < h → b u = 0) : ‖∑' u, a u * b u‖ ≤ ε * B := by
  have := (norm_nonneg _).trans (hb 0)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun u => ?_
  by_cases hu : u < h
  · rw [h0 u hu, mul_zero, norm_zero]; positivity
  · rw [norm_mul]; exact mul_le_mul (ha u (by omega)) (hb u) (norm_nonneg _) he

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
