import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.ChartImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.ConnectedLine

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open IntermediateField Polynomial Filter Topology
variable {p : ℕ} [Fact p.Prime]
theorem exists_polynomial_of_ratFunc_polynomialGrowth (u : RatFunc (Qb p)) (m : ℕ) (M : ℝ) (h : ∀ᶠ z in cofinite, ‖u.eval (RingHom.id _) z‖ ≤ M * max 1 ‖z‖ ^ m) :
    ∃ q : (Qb p)[X], q.natDegree ≤ m ∧ ∀ z, u.eval (RingHom.id _) z = q.eval z := by
  have d : u.denom = 1 := by
    refine u.monic_denom.degree_le_zero_iff_eq_one.1 (not_lt.1 fun l => ?_)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root _ l.ne'
    have k : ∀ᶠ z in 𝓝[≠] c, ‖u.num.eval z‖ ≤ M * max 1 ‖z‖ ^ m * ‖u.denom.eval z‖ := by
      refine Eventually.filter_mono (nhdsNE_le_cofinite c) ?_
      filter_upwards [h, eventually_cofinite_not_isRoot u.denom_ne_zero] with z a b
      rwa [← div_le_iff₀ (norm_pos_iff.2 b), ← norm_div]
    have := le_of_tendsto_of_tendsto ((u.num.continuous.norm.tendsto c).mono_left nhdsWithin_le_nhds)
      ((Continuous.tendsto (f := fun z => M * max 1 ‖z‖ ^ m * ‖u.denom.eval z‖) (by fun_prop) c).mono_left nhdsWithin_le_nhds) k
    obtain ⟨a, b, e⟩ := u.isCoprime_num_denom
    have n : u.num.eval c = 0 := by simpa [hc.eq_zero] using this
    simpa [n, hc.eq_zero] using congrArg (eval c) e
  have e : ∀ z, u.eval (RingHom.id _) z = u.num.eval z := fun z => by simp [RatFunc.eval, d]
  refine ⟨u.num, not_lt.1 fun l => ?_, e⟩
  have l0 : 0 < ‖u.num.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 fun z => by simp [z] at l)
  obtain ⟨b, hb⟩ := NormedField.exists_lt_norm (Qb p) (max 1 (M / ‖u.num.leadingCoeff‖))
  obtain ⟨b1, b2⟩ := max_lt_iff.1 hb
  obtain ⟨z, a, z1, g⟩ := exists_generic_point_on_circle_of_eventually (A := {a | a ∈ u.num.roots}) u.num.roots.finite_toSet 0 (norm_pos_iff.1 (one_pos.trans b1)) h
  rw [sub_zero] at z1
  have := (gauss_norm_coeff_mul_pow_le_norm_eval_of_generic u.num z (fun a m => by simp [g a m, z1]) u.num.natDegree).trans (e z ▸ a)
  rw [z1, max_eq_right b1.le] at this
  have := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1.le l) l0.le).trans this
  rw [pow_succ', ← mul_assoc, mul_le_mul_iff_left₀ (by positivity)] at this
  rw [div_lt_iff₀' l0] at b2
  exact b2.not_ge this
theorem gl0_of_ev_gm_ml : PlaceValuesAndConjugacy → MaximumPrinciple₂ → RationalFunctionGluing → ChartCoverGluing := by
  intro ev gm ml p _ X p2 t B n c f m δ M ⟨hB, hc, ht, cv, _⟩ hf d0 h
  choose Y φ a hY hφ y1 y2 using fun i => exists_chart_image_line (c i) ht (hc i)
  choose r _ hr using fun i => exists_ratFunc_value_eq ht (hf i).1
  have pt : ∀ᶠ z in cofinite, ∃ V, (∃ i, z ∈ Y i) ∧ ∀ i, z ∈ Y i → V ∈ (c i).Y0 ∧ X.ev V t = z ∧ X.ev V (f i) = (r i).eval (RingHom.id _) z := by
    filter_upwards [hB.compl_mem_cofinite, (Set.finite_range a).compl_mem_cofinite] with z b k
    obtain ⟨V, v, mt, rfl⟩ := (((ev p X p2).2 t ht).2.1 z).1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (cv.ge ⟨v, mt, b⟩)
    refine ⟨V, ⟨i, (y1 i V hi).2.2⟩, fun i hi => ?_⟩
    have := y2 i V v mt (fun e => k ⟨i, e.symm⟩) hi
    exact ⟨this, rfl, (hr i V v mt).2 ((hf i).2 V this).1⟩
  have sb : ∀ u v : RatFunc (Qb p), ∀ᶠ z in cofinite, (u - v).eval (RingHom.id _) z = u.eval (RingHom.id _) z - v.eval (RingHom.id _) z := fun u v =>
    (eventually_ratFunc_eval_add (u - v) v).mono fun z e => by rw [sub_add_cancel] at e; rw [e, add_sub_cancel_right]
  obtain ⟨u, hu⟩ := ml p n Y r δ d0 hY (pt.mono fun z ⟨_, k, _⟩ => k) fun i j => by
    filter_upwards [pt, sb (r i) (r j)] with z ⟨V, _, k⟩ e ⟨a, b⟩
    rw [e, ← (k i a).2.2, ← (k j b).2.2]; exact h i j V ⟨(k i a).1, (k j b).1⟩
  have hu' : ∀ i, ∀ᶠ z in cofinite, z ∈ Y i → ‖u.eval (RingHom.id _) z - (r i).eval (RingHom.id _) z‖ ≤ δ := fun i => by
    filter_upwards [hu i, sb u (r i)] with z a e; rwa [← e]
  obtain ⟨q, q1, q2⟩ := exists_polynomial_of_ratFunc_polynomialGrowth u m (max δ M) (by
    filter_upwards [pt, eventually_all.2 hu'] with z ⟨V, ⟨i, a⟩, k⟩ e
    have o : 1 ≤ max 1 ‖z‖ ^ m := one_le_pow₀ (le_max_left _ _)
    have := ((hf i).2 V (k i a).1).2
    rw [(k i a).2.2, (k i a).2.1] at this
    rw [← sub_add_cancel (u.eval _ z) ((r i).eval (RingHom.id _) z), max_mul_of_nonneg _ _ (by positivity)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ((e i a).trans (le_mul_of_one_le_right d0 o)) this))
  have e : ∀ i, ∀ V ∈ (c i).Y0, X.ev V (aeval t q - f i) = q.eval (X.ev V t) - X.ev V (f i) := fun i V k => by
    have := aeval_mem_and_ev_aeval k.1 (y1 i V k).1 q
    rw [place_ev_sub k.1 this.1 ((hf i).2 V k).1, this.2]
  refine ⟨q, q1, fun i V k => e i V k ▸ (((gm p X p2 (c i)).1 (aeval t q - f i) ⟨δ, d0⟩).2.1 ?_ V (Y0_subset_Y k)).2⟩
  filter_upwards [(hφ i).tendsto_cofinite.eventually (hu' i), (Set.finite_singleton 0).compl_mem_cofinite] with w a w0 b W ⟨v, s, o⟩
  have k : W ∈ (c i).Y0 := ⟨v, s, o ▸ ⟨b, w0⟩⟩
  obtain ⟨x, y, z⟩ := y1 i W k
  rw [← show _ = w from o, ← y] at a
  rw [e i W k, ← q2, (hr i W v x).2 ((hf i).2 W k).1]
  exact a z
end ProPGrothendieck.SenTheoryCharts
