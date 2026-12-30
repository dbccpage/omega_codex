import Gln.GaussianModel.AllRanks.Ball.Order

noncomputable section
namespace Grand.Ball
open Filter Topology Set MeasureTheory

variable {X : Type*} [Space X] {p : Meas X → Prop}

theorem Jump.eventually_bot (J : Jump X) (e : J.lo = ⊥) (k : ∀ᶠ t in 𝓝[>] 0, p (J.gauss t)) : ∀ᶠ r in atBot, p (rad X r) := by
  obtain ⟨s, q, k⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 k
  filter_upwards [eventually_lt_atBot (J.τ s)] with r l
  obtain ⟨t, a, rfl⟩ := J.exists_τ (r := r) (by simp [e]) ((EReal.coe_lt_coe l).trans (J.lt_hi q))
  exact (J.rad_τ a).symm ▸ k ⟨a, (J.τ_mono.lt_iff_lt a q).1 l⟩

theorem Jump.eventually_top (J : Jump X) (e : J.hi = ⊤) (k : ∀ᶠ t in atTop, p (J.gauss t)) : ∀ᶠ r in atTop, p (rad X r) := by
  obtain ⟨s, q, k⟩ := (atTop_basis_Ioi' (0 : ℝ)).eventually_iff.1 k
  filter_upwards [eventually_gt_atTop (J.τ s)] with r l
  obtain ⟨t, a, rfl⟩ := J.exists_τ (r := r) ((J.lo_lt q).trans (EReal.coe_lt_coe l)) (by simp [e])
  exact (J.rad_τ a).symm ▸ k ((J.τ_mono.lt_iff_lt q a).1 l)

theorem rad_dom : ∃ r, ∀ U ∈ 𝓝 (0 : X), ∀ ε > 0, ∀ᶠ s in atBot, ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → (∀ x ∈ U, f x = 0) → rad X s f ≤ ε * rad X r f := by
  obtain ⟨J, e⟩ | k := exists_jump_bot (X := X)
  · refine ⟨J.τ 1, fun U m ε pos => J.eventually_bot (p := fun ω => ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → (∀ x ∈ U, f x = 0) → ω f ≤ ε * rad X (J.τ 1) f) e ?_⟩
    obtain ⟨δ, d, sub⟩ := Metric.mem_nhds_iff.1 (J.continuous_ι.tendsto' 0 0 (by simp [e]) m)
    filter_upwards [HeatKernel.small (ℓ := J.E.ℓ) d pos, self_mem_nhdsWithin] with t l (q : 0 < t) f nn z
    rw [J.rad_τ one_pos, J.gauss_apply q, J.gauss_apply one_pos, ← integral_const_mul]
    refine integral_mono (integrable_dens J.continuous_ι (HeatKernel.integrable q) f) ((integrable_dens J.continuous_ι (HeatKernel.integrable one_pos) f).const_mul ε) fun x => ?_
    obtain a | a := le_or_gt δ ‖x‖
    · exact (mul_le_mul_of_nonneg_right (l x a) (nn _)).trans_eq (mul_assoc ..)
    · simp [z _ (sub (mem_ball_zero_iff.2 a))]
  refine ⟨0, fun U m ε pos => ?_⟩
  have : Nonempty {e : Idem X // e ≠ ⊥} := ⟨⊤, top_ne_bot⟩
  obtain ⟨e, sub⟩ := (isOpen_interior (s := U)).isClosed_compl.isCompact.elim_directed_cover (fun e : {e : Idem X // e ≠ ⊥} => {x | e.1.1 + x ≠ e.1})
    (fun _ => isOpen_ne_fun (continuous_const_add _) continuous_const) (fun x n => by
      obtain ⟨e, a, b⟩ := (k.and_eventually ((isOpen_ne_fun ((continuous_add_const x).comp continuous_subtype_val) continuous_subtype_val).mem_nhds (x := (⊥ : Idem X))
        fun e => n ((zero_add x).symm.trans e ▸ mem_interior_iff_mem_nhds.2 m))).exists
      exact mem_iUnion.2 ⟨⟨e, a⟩, b⟩)
    (Antitone.directed_le fun e f (l : e.1.1 + f.1 = f.1) x n k => n (by rw [← l, add_right_comm, k]))
  obtain ⟨r, -, l⟩ := EReal.exists_between_coe_real (level_mono e.2.bot_lt)
  filter_upwards [eventually_le_atBot r] with s a f nn z
  rw [under_rad ((EReal.coe_le_coe a).trans l.le) fun x k => z x (interior_subset (by_contra fun n => sub n k))]
  exact mul_nonneg pos.le ((isRad_rad 0).pos nn)

theorem rad_bot : Weakly (rad X) atBot (dirac 0) := by
  have key (h : C(X, ℝ)) (t) (l : h 0 < t) : ∀ᶠ s in atBot, rad X s h < t := by
    obtain ⟨r, k⟩ := rad_dom (X := X)
    obtain ⟨u, a, b⟩ := exists_between l
    obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt (sub_pos.2 b) (rad X r (cut h u))
    filter_upwards [k _ ((h.continuous.tendsto 0).eventually_le_const a) ε pos] with s k
    have := ((isRad_rad s).pos.mono (g := h - u • 1) (by simp)).trans (k (cut h u) (by simp) (by simp))
    simp [(isRad_rad s).one] at this; linarith
  exact fun h => tendsto_order.2 ⟨fun t l => by simpa using key (-h) (-t) (neg_lt_neg l), key h⟩

theorem rad_top : Weakly (rad X) atTop (dirac far) := fun h => by
  obtain ⟨J, e⟩ | k := exists_jump_top (X := X)
  · exact fun U m => J.eventually_top (p := fun ω => ω h ∈ U) e (J.weakly_hi h (by rwa [e]))
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_
  have : Nonempty {e : Idem X // e ≠ ⊤} := ⟨⊥, bot_ne_top⟩
  obtain ⟨e, sub⟩ := (isClosed_le (continuous_const (y := ε)) (h - h far • 1).continuous.abs).isCompact.elim_directed_cover
    (fun e : {e : Idem X // e ≠ ⊤} => {x | e.1.1 + x ≠ x}) (fun _ => isOpen_ne_fun (continuous_const_add _) continuous_id) (fun x n => by
      obtain ⟨e, a, b⟩ := (k.and_eventually (((continuous_add_const x).comp continuous_subtype_val).continuousAt (x := (⊤ : Idem X)).eventually_ne (y := x)
        fun e => pos.not_ge (by simpa [(far_add x).symm.trans e] using n))).exists
      exact mem_iUnion.2 ⟨⟨e, a⟩, b⟩)
    (Monotone.directed_le fun e f (l : e.1.1 + f.1 = f.1) x n k => n (by rw [← k, ← add_assoc, l]))
  obtain ⟨r, l, -⟩ := EReal.exists_between_coe_real (level_mono e.2.lt_top)
  filter_upwards [eventually_ge_atTop r] with s a
  rw [← mul_rad (l.le.trans (EReal.coe_le_coe a)), mul_swap]
  simpa [(isRad_rad s).one, Real.dist_eq] using (rad X s).le_of_opNorm_le_of_le (isRad_rad s).norm_le
    (norm_le (h := T e.1.1 (h - h far • 1)) fun x => le_of_not_ge fun m => sub m (e.1.2.add_left x))

end Grand.Ball
