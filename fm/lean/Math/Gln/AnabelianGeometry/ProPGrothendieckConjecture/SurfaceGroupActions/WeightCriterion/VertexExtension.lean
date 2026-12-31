import Mathlib

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open Filter Topology
section
variable {Q A : Type} [Group Q] [NormedAddCommGroup A]
theorem exists_doubleCoset_representatives (N H : Subgroup Q) [N.Normal] : ∃ ρ d : Q → Q, (∀ f, d f ∈ H ∧ f⁻¹ * (ρ f * d f) ∈ N) ∧ (∀ f, ∀ h ∈ H, ρ (f * h) = ρ f) ∧
    ∀ f, ∀ n ∈ N, ρ (f * n) = ρ f ∧ d (f * n) = d f := by
  let ρ : Q → Q := fun f => (QuotientGroup.mk f : Q ⧸ (H ⊔ N)).out
  have hρ : ∀ f, ∀ k ∈ H ⊔ N, ρ (f * k) = ρ f := fun f k hk => by
    have : (QuotientGroup.mk (f * k) : Q ⧸ (H ⊔ N)) = QuotientGroup.mk f := QuotientGroup.mk_mul_of_mem f hk
    simp only [ρ, this]
  have ex : ∀ f, ∃ d, d ∈ H ∧ f⁻¹ * (ρ f * d) ∈ N := fun f => by
    have h1 : (ρ f)⁻¹ * f ∈ H ⊔ N := by
      rw [← QuotientGroup.eq]; simp [ρ]
    have h2 : (ρ f)⁻¹ * f ∈ ((H ⊔ N : Subgroup Q) : Set Q) := h1
    rw [Subgroup.mul_normal] at h2
    obtain ⟨h, hh, n, hn, e⟩ := h2
    refine ⟨h, hh, ?_⟩
    have : f⁻¹ * (ρ f * h) = n⁻¹ := by
      have e' : h = (ρ f)⁻¹ * f * n⁻¹ := by rw [← e]; simp
      rw [e']; group
    rw [this]; exact N.inv_mem hn
  refine ⟨ρ, fun f => Classical.epsilon fun d => d ∈ H ∧ f⁻¹ * (ρ f * d) ∈ N, fun f => Classical.epsilon_spec (ex f),
    fun f h hh => hρ f h (Subgroup.mem_sup_left hh), fun f n hn => ⟨hρ f n (Subgroup.mem_sup_right hn), ?_⟩⟩
  simp only [hρ f n (Subgroup.mem_sup_right hn)]
  congr 1
  funext d
  rw [mul_inv_rev, mul_assoc, N.mul_mem_cancel_left (N.inv_mem hn)]

theorem exists_approx_coboundary_norm_le [IsUltrametricDist A] (N H : Subgroup Q) [N.Normal] (c : Q → Q → A) (ε r : ℝ)
    (hc : ∀ f, ∀ u ∈ H, ∀ w ∈ H, c f (u * w) = c f u + c (f * u) w) (hr : ∀ f, ∀ u ∈ H, ‖c f u‖ ≤ r)
    (h1 : ∀ f, ∀ n ∈ N, ∀ u ∈ H, ‖c (f * n) u - c f u‖ ≤ ε) (h2 : ∀ f, ∀ u ∈ H, u ∈ N → ‖c f u‖ ≤ ε) :
    ∃ a : Q → A, (∀ f, ‖a f‖ ≤ r) ∧ (∀ f, ∀ n ∈ N, a (f * n) = a f) ∧ ∀ f, ∀ u ∈ H, ‖a (f * u) - a f - c f u‖ ≤ ε := by
  obtain ⟨ρ, d, hd, hH, hN⟩ := exists_doubleCoset_representatives N H
  refine ⟨fun f => c (ρ f) (d f), fun f => hr _ _ (hd f).1, fun f n hn => by simp only [(hN f n hn).1, (hN f n hn).2], fun f u hu => ?_⟩
  simp only [hH f u hu]
  have hn : (d f * u)⁻¹ * d (f * u) ∈ N := by
    have a := (hd (f * u)).2
    rw [hH f u hu] at a
    have b := (inferInstance : N.Normal).conj_mem' _ (N.inv_mem (hd f).2) u
    convert N.mul_mem b a using 1
    group
  have hm : (d f * u)⁻¹ * d (f * u) ∈ H := H.mul_mem (H.inv_mem (H.mul_mem (hd f).1 hu)) (hd _).1
  have e : d (f * u) = d f * u * ((d f * u)⁻¹ * d (f * u)) := by group
  have e2 : ρ f * d f = f * (f⁻¹ * (ρ f * d f)) := by group
  have e3 := hc (ρ f) _ (H.mul_mem (hd f).1 hu) _ hm
  rw [← e, hc _ _ (hd f).1 _ hu] at e3
  have := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 f _ (hd f).2 u hu) (h2 (ρ f * (d f * u)) _ hm hn))
  rw [← e2] at this
  refine le_of_eq_of_le (congrArg _ ?_) this
  rw [e3]
  abel

theorem exists_norm_le_and_eq_of_approx {G H : Type} [NormedAddCommGroup G] [IsUltrametricDist G] [CompleteSpace G] [NormedAddCommGroup H] (T : G →+ H) (hT : Continuous T)
    (K : H → Prop) (hK : ∀ c a, K c → K (c - T a)) (ap : ∀ c ε, K c → 0 < ε → ∃ a, ‖a‖ ≤ ‖c‖ ∧ ‖c - T a‖ ≤ ε) (c : H) (hc : K c) :
    ∃ a, ‖a‖ ≤ ‖c‖ ∧ T a = c := by
  have st : ∀ c, ∃ a, K c → ‖a‖ ≤ ‖c‖ ∧ ‖c - T a‖ ≤ ‖c‖ / 2 := fun c => by
    by_cases h : c = 0
    · exact ⟨0, fun _ => by simp [h]⟩
    by_cases k : K c
    · obtain ⟨a, ha⟩ := ap c (‖c‖ / 2) k (half_pos (norm_pos_iff.2 h)); exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (k h).elim⟩
  choose s hs using st
  let x : ℕ → H := fun n => (fun c => c - T (s c))^[n] c
  have xs : ∀ n, x (n + 1) = x n - T (s (x n)) := fun n => Function.iterate_succ_apply' _ _ _
  have hx : ∀ n, K (x n) ∧ ‖x n‖ ≤ ‖c‖ * (1 / 2) ^ n := fun n => by
    induction n with
    | zero => exact ⟨hc, by simp [x]⟩
    | succ n ih => rw [xs]; exact ⟨hK _ _ ih.1, (hs _ ih.1).2.trans (by rw [pow_succ]; linarith [ih.2])⟩
  have sm : Summable fun n => s (x n) := Summable.of_norm_bounded (summable_geometric_two.mul_left ‖c‖) fun n => (hs _ (hx n).1).1.trans (hx n).2
  refine ⟨∑' n, s (x n), IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => (hs _ (hx n).1).1.trans ((hx n).2.trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))), ?_⟩
  have h1 := (sm.hasSum.map T hT).tendsto_sum_nat
  have h2 : ∀ n, ∑ i ∈ Finset.range n, (T ∘ fun n => s (x n)) i = c - x n := fun n => by
    induction n with
    | zero => simp [x]
    | succ n ih => rw [Finset.sum_range_succ, ih, xs]; simp only [Function.comp]; abel
  simp only [h2] at h1
  have h3 : Tendsto x atTop (𝓝 0) := squeeze_zero_norm (fun n => (hx n).2) (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul ‖c‖)
  simpa using tendsto_nhds_unique h1 (h3.const_sub c)
end
section
variable {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [NormedAddCommGroup A]
theorem continuous_of_eq_continuous_on_cosets (N : Subgroup Q) (hN : IsOpen (N : Set Q)) (a : Q → A) (h : ∀ f, ∃ b : Q → A, Continuous b ∧ ∀ n ∈ N, a (f * n) = b (f * n)) : Continuous a := by
  refine continuous_iff_continuousAt.2 fun f => ?_
  obtain ⟨b, hb, e⟩ := h f
  refine hb.continuousAt.congr ?_
  have : ∀ᶠ x in 𝓝 f, f⁻¹ * x ∈ (N : Set Q) := (continuous_const_mul f⁻¹).continuousAt.eventually_mem (hN.mem_nhds (by simp))
  filter_upwards [this] with x hx
  simpa using (e _ hx).symm
variable [CompactSpace Q] [TotallyDisconnectedSpace Q] [IsUltrametricDist A] [CompleteSpace A]
omit [IsUltrametricDist A] [CompleteSpace A] in
theorem exists_openNormalSubgroup_of_eventually₂ {P : Q → Prop} (h : ∀ᶠ x in 𝓝 (1 : Q), P x) : ∃ N : OpenNormalSubgroup Q, ∀ x ∈ N, P x := by
  obtain ⟨U, hU, o, m⟩ := mem_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  exact ⟨N, fun x hx => hU (hN hx)⟩
theorem exists_continuous_sub_eq_of_additive (U : Subgroup Q) (hU : IsClosed (U : Set Q)) (l : Q → A) (M : ℝ) (hM : 0 ≤ M) (hl : ContinuousOn l U) (hb : ∀ u ∈ U, ‖l u‖ ≤ M)
    (ha : ∀ u ∈ U, ∀ w ∈ U, l (u * w) = l u + l w) : ∃ b : Q → A, Continuous b ∧ (∀ f, ‖b f‖ ≤ M) ∧ ∀ f, ∀ u ∈ U, b (f * u) - b f = l u := by
  classical
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  let μ : C(Q × U, Q) := ⟨fun z => z.1 * z.2, by fun_prop⟩
  let T : C(Q, A) →+ C(Q × U, A) := AddMonoidHom.mk' (fun a => a.comp μ - a.comp ContinuousMap.fst) fun a b => by ext; simp; abel
  have hT : Continuous T := (ContinuousMap.continuous_precomp μ).sub (ContinuousMap.continuous_precomp _)
  have Ta : ∀ a f (u : U), T a (f, u) = a (f * u) - a f := fun _ _ _ => rfl
  let c₀ : C(Q × U, A) := ⟨fun z => l z.2, hl.domRestrict.comp continuous_snd⟩
  obtain ⟨b, h1, h2⟩ := exists_norm_le_and_eq_of_approx T hT (fun c => ∀ f (u w : U), c (f, u * w) = c (f, u) + c (f * u, w)) (fun c a k f u w => by
      simp only [ContinuousMap.sub_apply, Ta, k, Subgroup.coe_mul, mul_assoc]; abel) (fun c ε k hε => by
    have k1 : ∀ f, c (f, 1) = 0 := fun f => by simpa using k f 1 1
    have e1 : ∀ᶠ n in 𝓝 (1 : Q), ∀ z ∈ (Set.univ : Set (Q × U)), ‖c (z.1 * n, z.2) - c z‖ ≤ ε :=
      isCompact_univ.eventually_forall_of_forall_eventually fun z _ => by
        have : Continuous fun y : Q × Q × U => ‖c (y.2.1 * y.1, y.2.2) - c y.2‖ := by fun_prop
        exact (this.continuousAt.eventually_lt_const (by simpa using hε)).mono fun _ h => h.le
    have e2 : ∀ᶠ n in 𝓝 (1 : U), ∀ f ∈ (Set.univ : Set Q), ‖c (f, n)‖ ≤ ε :=
      isCompact_univ.eventually_forall_of_forall_eventually fun z _ => by
        have : Continuous fun y : U × Q => ‖c (y.2, y.1)‖ := by fun_prop
        exact (this.continuousAt.eventually_lt_const (by simpa [k1] using hε)).mono fun _ h => h.le
    rw [nhds_subtype, eventually_comap] at e2
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_of_eventually₂ (e1.and e2)
    obtain ⟨a, a1, a2, a3⟩ := exists_approx_coboundary_norm_le N.toSubgroup U (fun f u => if h : u ∈ U then c (f, ⟨u, h⟩) else 0) ε ‖c‖
      (fun f u hu w hw => by simp only [hu, hw, U.mul_mem hu hw, dif_pos]; exact k f ⟨u, hu⟩ ⟨w, hw⟩)
      (fun f u hu => by simp only [hu, dif_pos]; exact c.norm_coe_le_norm _)
      (fun f n hn u hu => by simp only [hu, dif_pos]; exact (hN n hn).1 (f, ⟨u, hu⟩) trivial)
      (fun f u hu hn => by simp only [hu, dif_pos]; exact (hN u hn).2 ⟨u, hu⟩ rfl f trivial)
    refine ⟨⟨a, continuous_of_eq_continuous_on_cosets N.toSubgroup N.isOpen a fun f => ⟨fun _ => a f, continuous_const, a2 f⟩⟩, (ContinuousMap.norm_le _ (norm_nonneg _)).2 a1,
      (ContinuousMap.norm_le _ hε.le).2 fun z => ?_⟩
    have := a3 z.1 z.2 z.2.2
    simp only [z.2.2, dif_pos] at this
    rw [norm_sub_rev] at this
    exact this) c₀ fun f u w => ha _ u.2 _ w.2
  refine ⟨b, b.2, fun f => (b.norm_coe_le_norm f).trans (h1.trans ((ContinuousMap.norm_le _ hM).2 fun z => hb _ z.2.2)), fun f u hu => ?_⟩
  rw [← Ta b f ⟨u, hu⟩, h2]; rfl
theorem exists_bounded_primitive_on_vertex (O : OpenNormalSubgroup Q) (D : Subgroup Q) (hD : IsClosed (D : Set Q)) (l : Q → Q → A) (M : ℝ) (hM : 0 ≤ M)
    (hl : ∀ f, ContinuousOn (l f) (D ∩ O) ∧ ∀ u ∈ (D ∩ O : Set Q), ‖l f u‖ ≤ M ∧ (∀ w ∈ (D ∩ O : Set Q), l f (u * w) = l f u + l f w) ∧
      ∀ o ∈ O, ∀ d ∈ (D : Set Q), l (o * f * d) u = l f (d * u * d⁻¹)) :
    ∃ a : Q → A, Continuous a ∧ (∀ f, ‖a f‖ ≤ M) ∧ (∀ f, ∀ u ∈ (D ∩ O : Set Q), a (f * u) - a f = l f u) ∧
      ∀ f, ∀ o ∈ O, ∀ e ∈ D, a (f * o * e) - a (f * o) = a (f * e) - a f := by
  have nO : O.toSubgroup.Normal := inferInstance
  obtain ⟨ρ, d, hd, hH, hN⟩ := exists_doubleCoset_representatives O.toSubgroup D
  choose b b1 b2 b3 using fun g => exists_continuous_sub_eq_of_additive (D ⊓ O.toSubgroup) (hD.inter O.isClosed) (l g) M hM (hl g).1 (fun u hu => ((hl g).2 u hu).1)
    fun u hu => ((hl g).2 u hu).2.1
  have key : ∀ f, ∀ e ∈ D, b (ρ (f * e)) (f * e * (d (f * e))⁻¹) - b (ρ f) (f * (d f)⁻¹) = l (ρ f) (d f * e * (d (f * e))⁻¹) := fun f e he => by
    have m : d f * e * (d (f * e))⁻¹ ∈ D ⊓ O.toSubgroup := by
      refine Subgroup.mem_inf.2 ⟨D.mul_mem (D.mul_mem (hd f).1 he) (D.inv_mem (hd _).1), ?_⟩
      have a := (hd (f * e)).2
      rw [hH f e he] at a
      have := nO.conj_mem' _ (O.toSubgroup.mul_mem (O.toSubgroup.inv_mem a) (nO.conj_mem' _ (hd f).2 e)) (d (f * e))⁻¹
      convert this using 1
      group
    rw [hH f e he, ← b3 (ρ f) (f * (d f)⁻¹) _ m]
    congr 2
    group
  refine ⟨fun f => b (ρ f) (f * (d f)⁻¹), continuous_of_eq_continuous_on_cosets O.toSubgroup O.isOpen _ fun f => ⟨fun x => b (ρ f) (x * (d f)⁻¹), (b1 _).comp (continuous_mul_const _),
    fun n hn => by simp only [(hN f n hn).1, (hN f n hn).2]⟩, fun f => b2 _ _, fun f u hu => ?_, fun f o ho e he => ?_⟩
  · rw [key f u hu.1, (hN f u hu.2).2, ← ((hl _).2 u hu).2.2 _ (O.toSubgroup.inv_mem (nO.conj_mem _ (hd f).2 f)) _ (hd f).1]
    congr 1
    group
  · have : f * o * e = f * e * (e⁻¹ * o * e) := by group
    rw [key _ e he, key _ e he, this, (hN f o ho).1, (hN f o ho).2, (hN _ _ (nO.conj_mem' _ ho e)).2]
end
end ProPGrothendieck.SurfaceActionWeightCriterion
