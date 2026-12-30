import Gln.GaussianModel.Cohomology.CommutingProjectors.SpinLabel
import Gln.GaussianModel.Cohomology.CommutingProjectors.Overlap
noncomputable section
namespace GaussianCohomology.Spin.Trials
open Set Function Filter Topology MeasureTheory GaussianFoundations.Laurent Trial
variable {R : Type} [OpField R] {κ d δ : ℝ} (S : Trials R κ d) {a b : Frame}

theorem moment_cycle {j} {a : Fin (j + 2) → Frame} (p : Pairwise (a · ⫫ a ·)) : moment 1 (.ofFn fun e => S.g (a e) (a (e + 1))) = κ ^ (j + 2) * d := by
  refine sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_zero (3 ^ (j + 2) * (j + 2) * 10) fun δ pos => ?_
  obtain ⟨n, l⟩ := exists_many pos
  have ab e : a e ⫫ a (e + 1) := p (by simp)
  obtain ⟨t, o, k⟩ := exists_pairwise_forall_of_eventually (fun i : Fin (j + 2) × Bool × Fin n => far i.2.1 (a i.1) (a (i.1 + 1))) (fun i => (far_on (ab _)).and (far_spec a 0))
    fun _ _ h _ => (eventually_far_ok_of_apart p h.1 ..).mono fun _ k => by apply k <;> exact Frame.apart_pi.1 h.2.2.2.2.1 _
  obtain ⟨_, _, P, A, h, -⟩ := S.splits (fun i => (k i).1.1) o 1 (by simp) (by simp)
  have r e : S.Run (a e) (a (e + 1)) δ (fun i => t (e, i)) (h.label true (e, true, ·)) :=
    ⟨pos, l, fun _ _ n => o (by simpa using n), fun i => (k (e, i)).1, _, _, _, _, h.comp (Prod.mk_right_injective e), rfl⟩
  have one (c : Fin (j + 2) → Fin n) : ∫ ω, ∏ e, sg (ω ∈ A (e, true, c e)) ∂P.law = κ ^ (j + 2) * d := by
    have i : Injective fun e => (e, true, c e) := fun _ _ => congrArg Prod.fst
    have := h.correlation_eq_integral_prod_sign (List.nodup_ofFn.2 i)
    simp only [List.map_ofFn, List.prod_ofFn] at this
    exact this.symm.trans (S.cycle (t := fun e => t (e, true, c e)) (by simpa only [(k _).2.2.1]) (fun _ _ n => o (i.ne n))
      fun e => ⟨(k _).1.1, (k _).2.1, by simp only [(k _).2.2.1, (k _).2.2.2.1]⟩)
  have m : moment 1 (.ofFn fun e => h.label true (e, true, ·)) = κ ^ (j + 2) * d := by
    have : n ≠ 0 := by rintro rfl; norm_num at l
    unfold Splits.label
    rw [moment_ofFn _ _ (by simp [abs_frequency_le_one])]
    simp [h.integral_prod, one, this]
  have := moment_near _ _ (List.finRange _) 1 fun e => (r e).gap_le (ab e)
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, m, abs_sub_comm] at this
  exact this.trans (by simp [mul_assoc])

def overlap : Overlap R κ d := ⟨S.g, fun γ => S.smul_g γ, fun _ => S.small _ _, S.g_comm, S.g_g, S.moment_cycle⟩

theorem tendsto_mean (ab : a ⫫ b) {Z : R} (idem : Z * Z = Z) (ca : ∀ i, ∀ x ∈ S.loc a i, Commute Z x) (cb : ∀ i, ∀ x ∈ S.loc b i, Commute Z x)
    {m : ℕ → ℕ → ℝ} (e : ∀ i j l, l ⫫ (a, b, Z) → corr Z [S.op ⟨true, a, b, l, i, j⟩] = m i j) :
    Tendsto (fun n : ℕ => (∑ i : Fin n, ∑ j : Fin n, m i j) / n ^ 2) atTop (𝓝 (moment Z [S.g a b])) := by
  have key {n : ℕ} {δ : ℝ} (pos : 0 < δ) (many : 1 ≤ n * δ ^ 2) (π : Equiv.Perm (Fin n)) : |(∑ i : Fin n, m i (π i)) / n - moment Z [S.g a b]| ≤ 30 * δ := by
    obtain ⟨l, p, q⟩ := Frame.exists_family (Bool × Fin n) (a, b, Z)
    have q' := q
    simp only [apart_prod] at q'
    let t (i : Bool × Fin n) : Trial := ⟨i.1, a, b, l i, i.2 + if i.1 then 0 else n, π i.2 + if i.1 then 0 else n⟩
    have edge i : (t i).ComparesWithSign i.1 a b := by simp [t, ComparesWithSign, Valid, ab, q']
    have o : Pairwise (AreCompatible on t) := fun i j k => by
      have := (π i.2).2; have := (π j.2).2; have := π.injective.eq_iff (a := i.2) (b := j.2)
      simp only [onFun, AreCompatible, Avoids, Sep, t, q', p k, ab, ab.symm, true_and, true_or, and_true]
      rcases i with ⟨_ | _, i⟩ <;> rcases j with ⟨_ | _, j⟩ <;> grind
    have c i : Commute Z (S.op (t i)) := S.commute_op (edge i).1 (ca _) (cb _) (q' i).2.2
    obtain ⟨_, _, P, A, h, B, mB, rfl⟩ := S.splits (fun i => (edge i).1) o Z idem c
    have r : S.Run a b δ t _ := ⟨pos, many, o, edge, _, _, _, _, h, rfl⟩
    have one (i : Fin n) : ∫ ω in B, sg (ω ∈ A (true, i)) ∂P.law = m i (π i) := by
      have x := integral_sign_mem_mul (μ := P.law.restrict B) (h.meas (true, i)) (integrable_const 1)
      have y := h.rank (P B) (List.nodup_singleton (true, i))
      have c := (c (true, i)).eq
      simp [t, P.mul (h.meas _) mB, P.rank ((h.meas _).inter mB), h.meas] at x y c
      simp [x, ← e _ _ _ (q (true, i)), corr, c, y, P.rank mB]
    have k : moment (P B) [h.label true (true, ·)] = (∑ i : Fin n, m i (π i)) / n := by
      refine (moment_map P (fun _ => (h.measurable_frequency_comp _).const_mul _) (by simp [abs_frequency_le_one]) [()] mB).trans ?_
      simp only [← one]; rw [← integral_finsetSum _ fun i _ => by simpa using (h.integrable [_]).restrict]
      simp [signFrequency, integral_div]
    exact k ▸ (moment_near (fun _ => _) (fun _ => _) [()] (P B) fun _ => r.gap_le ab).trans (by simp; linarith)
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ p => ?_
  obtain ⟨N, l⟩ := exists_many (δ := δ / 30) (by positivity)
  filter_upwards [eventually_gt_atTop N] with n k
  have : NeZero n := ⟨by omega⟩
  have z : (0 : ℝ) < n := by simp; omega
  have := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := .univ) fun (s : Fin n) _ => key (δ := δ / 30) (by positivity) (l.trans (by gcongr)) (.addRight s))
  have s (i : Fin n) : ∑ s : Fin n, m i (Equiv.addRight s i) = ∑ j : Fin n, m i j := Equiv.sum_comp (.addLeft i) (m i ·)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_comm] at this
  simp only [s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
  rw [Metric.mem_closedBall, Real.dist_eq, ← mul_le_mul_iff_right₀ z]
  convert this using 1
  · rw [← abs_of_pos z, ← abs_mul, abs_of_pos z]; field_simp
  · ring

end GaussianCohomology.Spin.Trials
