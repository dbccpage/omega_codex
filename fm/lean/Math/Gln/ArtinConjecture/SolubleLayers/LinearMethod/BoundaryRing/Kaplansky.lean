import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.PrincipalUnitPowers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Laurent
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
open Laurent
variable {X C : Type} [TopologicalSpace X] [CompactSpace X] [NormedField C] [IsUltrametricDist C] (A : Subalgebra C C(X, C))

theorem kaplansky_ball {a : C(X, C)} (ha : a ∈ A) {ε δ : ℝ} (hε : 0 < ε) (δ0 : 0 < δ) (δ1 : δ ≤ 1) :
    ∃ e ∈ A, ∀ x, ‖e x - if ‖a x‖ ≤ ε then 1 else 0‖ ≤ δ := by
  classical
  suffices ∀ S : Finset X, ∃ e ∈ A, (∀ x, ‖a x‖ ≤ ε → ‖e x - 1‖ ≤ δ) ∧ ∀ y ∈ S, ∀ x, ‖a x - a y‖ ≤ ε → ¬ ‖a x‖ ≤ ε → ‖e x‖ ≤ δ by
    obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover (fun y => a ⁻¹' Metric.closedBall (a y) ε)
      fun y => a.continuous.tendsto y (Metric.closedBall_mem_nhds _ hε)
    obtain ⟨e, he, e1, e0⟩ := this S
    refine ⟨e, he, fun x => ?_⟩
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.1 (hS.ge (Set.mem_univ x))
    split_ifs with k
    exacts [e1 x k, by simpa using e0 y hy x (mem_closedBall_iff_norm.1 h) k]
  refine fun S => Finset.induction_on_max_value (‖a ·‖) S ⟨1, one_mem _, by simp [δ0.le]⟩ ?_
  rintro y S - hS ⟨e, he, e1, e0⟩
  simp only [Finset.forall_mem_insert]
  obtain hy | hy := le_or_gt ‖a y‖ ε
  · exact ⟨e, he, e1, fun x h k => (k (by simpa using add_le h hy)).elim, e0⟩
  have y0 := hε.trans hy
  have ρ1 := (div_lt_one y0).2 hy
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ρ1
  obtain ⟨n, n1, n2⟩ := ((lim.eventually_le_const δ0).and ((lim.const_mul ‖e‖).eventually_le_const (u := δ) (by simpa))).exists
  refine ⟨e * (1 - ((a y)⁻¹ • a) ^ n) ^ n, mul_mem he (pow_mem (sub_mem (one_mem _) (pow_mem (A.smul_mem ha _) _)) _), ?_⟩
  have ev (x) : (e * (1 - ((a y)⁻¹ • a) ^ n) ^ n) x = e x * (1 - (a x / a y) ^ n) ^ n := by simp [inv_mul_eq_div]
  simp only [ev]
  refine ⟨fun x h => Pow.mul_sub_one_le δ1 (e1 x h) (Pow.pow_sub_one_le δ1 (le_trans ?_ n1) n),
    fun x h _ => (norm_mul_le_of_le (e.norm_coe_le_norm x) ?_).trans n2, fun z hz x h k => mul_one δ ▸ norm_mul_le_of_le (e0 z hz x h k) ?_⟩
  · simp only [sub_sub_cancel_left, norm_neg, norm_pow, norm_div]; gcongr
  · rw [norm_pow, norm_sub_rev]; gcongr
    refine Pow.pow_sub_one_le ρ1.le ?_ n
    rw [div_sub_one (norm_pos_iff.1 y0), norm_div]; gcongr
  · rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) (sub_le norm_one.le ?_)
    rw [norm_pow, norm_div]
    exact pow_le_one₀ (by positivity) ((div_le_one y0).2 (by simpa using add_le (h.trans hy.le) (hS z hz)))

theorem kaplansky (h : ∀ x y, x ≠ y → ∃ a ∈ A, a x ≠ a y) : Dense (A : Set C(X, C)) := by
  classical
  let B := A.topologicalClosure
  have sep (x : X) {K : Set X} (hK : IsCompact K) (hx : x ∉ K) : ∃ e ∈ B, (∀ z, e z = 0 ∨ e z = 1) ∧ e x = 1 ∧ ∀ z ∈ K, e z = 0 := by
    refine hK.induction_on ⟨1, one_mem _, by simp⟩ (fun _ _ k ⟨e, a, b, c, d⟩ => ⟨e, a, b, c, fun z h => d z (k h)⟩)
      (fun _ _ ⟨e, a, b, c, d⟩ ⟨e', a', b', c', d'⟩ => ⟨e * e', mul_mem a a', fun z => ?_, by simp [c, c'],
        fun z h => mul_eq_zero.2 (h.imp (d z) (d' z))⟩) fun y hy => ?_
    · obtain h | h := b z <;> simp [h, b' z]
    obtain ⟨a, ha, ne⟩ := h y x (ne_of_mem_of_not_mem hy hx)
    obtain ⟨ε, hε, lt⟩ := exists_between (norm_sub_pos_iff.2 ne)
    have cl : IsClopen {z | ‖a z - a x‖ ≤ ε} := by
      simpa [Metric.closedBall, dist_eq_norm] using (IsUltrametricDist.isClopen_closedBall (a x) hε.ne').preimage a.continuous
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (cl.1.compl_mem_nhds lt.not_ge),
      ⟨fun z => if ‖a z - a x‖ ≤ ε then 1 else 0, continuous_const.if (by simp [cl.frontier_eq]) continuous_const⟩, ?_,
      fun z => (ite_eq_or_eq _ _ _).symm, by simp [hε.le], fun z h => if_neg h⟩
    refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun δ hδ => ?_
    obtain ⟨e, he, k⟩ := kaplansky_ball A (sub_mem ha (A.algebraMap_mem (a x))) hε (lt_min hδ one_pos) (min_le_right _ _)
    exact ⟨e, he, (ContinuousMap.dist_le hδ.le).2 fun z => by simpa [dist_eq_norm] using (k z).trans (min_le_left _ _)⟩
  refine dense_closure.1 fun f => (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  suffices ∃ e ∈ B, ∃ g ∈ B, (∀ z, e z = 0 ∨ e z = 1 ∧ dist (g z) (f z) ≤ ε) ∧ ∀ z ∈ Set.univ, e z ≠ 0 from
    let ⟨_, _, g, hg, a, b⟩ := this
    ⟨g, hg, (ContinuousMap.dist_le hε.le).2 fun z => ((a z).resolve_left (b z trivial)).2⟩
  refine (isCompact_univ (X := X)).induction_on ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    (fun _ _ k ⟨e, a, g, b, c, d⟩ => ⟨e, a, g, b, c, fun z h => d z (k h)⟩) ?_ fun x _ => ?_
  · rintro s t ⟨e, a, g, b, c, d⟩ ⟨e', a', g', b', c', d'⟩
    have m := sub_mem (one_mem B) a
    refine ⟨_, add_mem a (mul_mem m a'), _, add_mem (mul_mem a b) (mul_mem m b'), fun z => ?_, fun z hz => ?_⟩
    · obtain h | h := c z <;> simp [h, c' z]
    · obtain h | h := c z <;> simp [h]
      exact d' z (hz.resolve_left fun k => d z k h)
  · obtain ⟨e, a, b, c, d⟩ := sep x (K := {z | ε ≤ dist (f x) (f z)}) (isClosed_le continuous_const (by fun_prop)).isCompact (by simpa)
    exact ⟨{z | e z ≠ 0}, mem_nhdsWithin_of_mem_nhds (e.continuous.continuousAt.eventually_ne (by simp [c])), e, a, _,
      B.algebraMap_mem (f x), fun z => or_iff_not_imp_left.2 fun h => ⟨(b z).resolve_left h, le_of_not_ge (mt (d z) h)⟩, fun _ h => h⟩

end ArtinSoluble.L
