import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.PerturbedLinearForms
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K}
open scoped ZeroAtInfty

private def mk0 (m : ℕ → K) (h : IsNullSequence₃ m) : C₀(ℕ, K) :=
  ⟨⟨m, continuous_of_discreteTopology⟩, by rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]⟩

private theorem null_of_zeroAtInfty (v : C₀(ℕ, K)) : IsNullSequence₃ v := by
  have := zero_at_infty v
  rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at this

private theorem le0 (v : C₀(ℕ, K)) (n : ℕ) : ‖v n‖ ≤ ‖v‖ := v.toBCF.norm_coe_le_norm n

private theorem le1 (v : C₀(ℕ, K)) {B : ℝ} (hB : 0 ≤ B) (h : ∀ n, ‖v n‖ ≤ B) : ‖v‖ ≤ B :=
  (BoundedContinuousFunction.norm_le (f := v.toBCF) hB).2 h

private def ee (u : ℕ) : C₀(ℕ, K) := mk0 (Pi.single u 1) (isNullSequence_single u 1)

private theorem zeroAtInfty_basisVector_apply (u n : ℕ) : (ee u : C₀(ℕ, K)) n = if n = u then 1 else 0 := Pi.single_apply _ _ _

private theorem sum0 {ι : Type} (s : Finset ι) (f : ι → C₀(ℕ, K)) (n : ℕ) : (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n :=
  map_sum (AddMonoidHom.mk' (fun v : C₀(ℕ, K) => v n) fun _ _ => rfl) f s

variable [IsUltrametricDist K] [CompleteSpace K]

private theorem summable_bounded_mul_null {a b : ℕ → K} {A : ℝ} (ha : ∀ n, ‖a n‖ ≤ A) (hb : IsNullSequence₃ b) : Summable fun n => a n * b n := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (a := fun n => A * ‖b n‖) (fun n => by rw [norm_mul]; gcongr; exact ha n) ?_
  simpa using (Tendsto.norm hb).const_mul A

private theorem expand (l : C₀(ℕ, K) →L[K] K) (v : C₀(ℕ, K)) : ∑' u, l (ee u) * v u = l v := by
  have s : Summable fun u => l (ee u) * v u := summable_bounded_mul_null (A := ‖l‖ * 1) (fun n => l.le_opNorm_of_le
    (le1 _ zero_le_one fun k => by rw [zeroAtInfty_basisVector_apply]; split_ifs <;> simp)) (null_of_zeroAtInfty v)
  have t : Tendsto (fun n => ∑ u ∈ Finset.range n, v u • (ee u : C₀(ℕ, K))) atTop (nhds v) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    obtain ⟨N, hN⟩ := Nul_iff_eventually_norm_le.1 (null_of_zeroAtInfty v) (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (le1 _ (by positivity) fun k => ?_).trans_lt (half_lt_self he)
    rw [ZeroAtInftyContinuousMap.sub_apply, sum0]
    simp only [ZeroAtInftyContinuousMap.smul_apply, zeroAtInfty_basisVector_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs
    · simp only [sub_self, norm_zero]; positivity
    · rw [zero_sub, norm_neg]; exact hN k (by omega)
  refine tendsto_nhds_unique s.hasSum.tendsto_sum_nat (((l.continuous.tendsto v).comp t).congr fun n => ?_)
  simp [map_sum, mul_comm]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem exists_bound_of_decayingEntries {Φ : ℕ → ℕ → K} (h : HasDecayingEntries Φ) : ∃ A, 0 ≤ A ∧ ∀ u w, ‖Φ u w‖ ≤ A := by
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
private theorem auxTermNine (hs : ∀ x, ‖si x‖ = ‖x‖) (Φ : ℕ → ℕ → K) (u : ℕ) {A : ℝ} (h : ∀ w, ‖Φ u w‖ ≤ A)
    (v : C₀(ℕ, K)) : ‖ap si Φ v u‖ ≤ A * ‖v‖ := by
  have hA := (norm_nonneg _).trans (h 0)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun w => ?_
  rw [norm_mul, hs]
  exact mul_le_mul (h w) (le0 v w) (norm_nonneg _) hA

private theorem op (hs : ∀ x, ‖si x‖ = ‖x‖) {Φ : ℕ → ℕ → K} (h : HasDecayingEntries Φ) :
    ∃ φ : C₀(ℕ, K) →+ C₀(ℕ, K), (∀ v, ⇑(φ v) = ap si Φ v) ∧ ∀ (c : K) v, φ (c • v) = si c • φ v := by
  obtain ⟨A, -, hA⟩ := exists_bound_of_decayingEntries h
  have n : ∀ v : C₀(ℕ, K), IsNullSequence₃ (ap si Φ v) := fun v => Nul_iff_eventually_norm_le.2 fun ε he => by
    obtain ⟨k, hk⟩ := h (ε / (‖v‖ + 1)) (by positivity)
    refine ⟨k, fun u hu => (auxTermNine hs Φ u (fun w => (hk u hu w).1) v).trans ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have s : ∀ (v : C₀(ℕ, K)) u, Summable fun w => Φ u w * si (v w) := fun v u =>
    summable_bounded_mul_null (hA u) (Nul_iff_eventually_norm_le.2 (by simpa only [hs] using Nul_iff_eventually_norm_le.1 (null_of_zeroAtInfty v)))
  refine ⟨AddMonoidHom.mk' (fun v => mk0 _ (n v)) fun x y => ?_, fun _ => rfl, fun c v => ?_⟩
  · ext u
    change ∑' w, Φ u w * si (x w + y w) = ∑' w, Φ u w * si (x w) + ∑' w, Φ u w * si (y w)
    simp only [map_add, mul_add]
    exact (s x u).tsum_add (s y u)
  · ext u
    change ∑' w, Φ u w * si (c * v w) = si c * ∑' w, Φ u w * si (v w)
    simp only [map_mul, mul_left_comm _ (si c), tsum_mul_left]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem s4_holds : S4 := by
  intro K _ _ _ si hs Φ hΦ
  obtain ⟨h, hh⟩ := hΦ (1 / 2) (by norm_num)
  obtain ⟨A, hA0, hA⟩ := exists_bound_of_decayingEntries hΦ
  obtain ⟨φ, f1, f2⟩ := op hs hΦ
  obtain ⟨δ, d1, d2⟩ := op hs (Φ := fun u w => if u < h then 0 else Φ u w) fun ε he => by
    obtain ⟨k, hk⟩ := hΦ ε he
    refine ⟨k, fun u hu w => ⟨?_, ?_⟩⟩ <;> dsimp only <;> split_ifs
    exacts [by simpa using he.le, (hk u hu w).1, by simpa using he.le, (hk u hu w).2]
  obtain ⟨D, l, v, G, h1, h2, h3⟩ := exists_perturbed_linearForms_tendsto_iterate_iff hs φ δ d2 (fun v => le1 _ (by positivity) fun u => by
      rw [d1]
      refine (auxTermNine hs _ u (A := 1 / 2) (fun w => ?_) v).trans_eq (by ring)
      split_ifs
      exacts [by simp, (hh u (by omega) w).1])
    (h := h) (fun u => AddMonoidHom.mk' (fun v => φ v u.1) fun x y => by rw [map_add]; rfl) (fun u => ee u.1)
    (fun u c v => by
      change φ (c • v) u.1 = si c * φ v u.1
      rw [f2]; rfl) A hA0
    (fun u v => by
      change ‖φ v u.1‖ ≤ _
      rw [f1]; exact auxTermNine hs Φ _ (hA _) v)
    (fun v => by
      ext n
      change φ v n = δ v n + (∑ u : Fin h, (fun u : ℕ => φ v u • (ee u : C₀(ℕ, K))) u.1) n
      rw [Fin.sum_univ_eq_sum_range (fun u : ℕ => φ v u • (ee u : C₀(ℕ, K))), sum0, d1, f1]
      simp only [ZeroAtInftyContinuousMap.smul_apply, zeroAtInfty_basisVector_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range, ap]
      split_ifs <;> simp)
  have fe : ∀ w u, φ (ee w) u = Φ u w := fun w u => by
    rw [f1, ap, tsum_eq_single w fun b hb => by rw [zeroAtInfty_basisVector_apply, if_neg hb]; simp]
    simp [zeroAtInfty_basisVector_apply]
  refine ⟨D, fun i u => l i (ee u), G, ?_, fun j => ?_, fun i w => ?_, fun m hm => ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
    have := expand (∑ i, g i • l i) (v j)
    have z : ∀ u, (∑ i, g i • l i) (ee u) = 0 := fun u => by
      simpa [sum_apply] using congrFun hg u
    simp only [z, zero_mul, tsum_zero] at this
    simpa [sum_apply, h1] using this.symm
  · have t : Tendsto (fun w => φ (ee w)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε he
      obtain ⟨k, hk⟩ := hΦ (ε / 2) (by positivity)
      refine ⟨k, fun w hw => ?_⟩
      rw [dist_zero_right]
      exact (le1 _ (by positivity) fun u => by rw [fe]; exact (hk w hw u).2).trans_lt (half_lt_self he)
    have t2 := tendsto_finsetSum Finset.univ fun i _ =>
      (((l i).continuous.tendsto 0).comp t).const_mul (G⁻¹.val j i)
    have e : ∀ w, ∑ i, G⁻¹.val j i * l i (φ (ee w)) = si (l j (ee w)) := fun w => by
      simp only [h2]
      change (G⁻¹.val.mulVec (G.val.mulVec fun k => si (l k (ee w)))) j = _
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    simp only [Function.comp, e, map_zero, mul_zero, Finset.sum_const_zero] at t2
    exact Nul_iff_eventually_norm_le.2 (by simpa only [hs] using Nul_iff_eventually_norm_le.1 t2)
  · rw [← h2, ← expand]; simp only [fe]
  · have it : ∀ n, ⇑(φ^[n] (mk0 m hm)) = (ap si Φ)^[n] m := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', f1, ih]
    have ex : ∀ i, ∑' u, l i (ee u) * m u = l i (mk0 m hm) := fun i => expand (l i) (mk0 m hm)
    simp only [ex, ← h3, HasNullIterates, ← it, Metric.tendsto_atTop, dist_zero_right]
    constructor
    · intro H ε he
      obtain ⟨n, hn⟩ := H.2 (ε / 2) (by positivity)
      exact ⟨n, fun i hi => (le1 _ (by positivity) (hn i hi)).trans_lt (half_lt_self he)⟩
    · refine fun H => ⟨hm, fun ε he => ?_⟩
      obtain ⟨n, hn⟩ := H ε he
      exact ⟨n, fun i hi u => (le0 _ u).trans (hn i hi).le⟩

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
