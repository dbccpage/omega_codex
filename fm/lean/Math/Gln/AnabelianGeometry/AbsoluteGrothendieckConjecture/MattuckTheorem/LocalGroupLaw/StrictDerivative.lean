import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.LocalGroupLaw.UltrametricBallEquations

namespace AbsoluteGrothendieck.CurvePlaceCharts
open Metric Filter Topology
section
variable {C : Type} [NontriviallyNormedField C] {E : Type} [NormedAddCommGroup E] [NormedSpace C E]

theorem strictFDeriv_apply_eq_of_eventually_eq_id {f : E → E} {M : E →L[C] E} (h : HasStrictFDerivAt f M 0) (he : ∀ᶠ a : E in 𝓝 0, f a = a) (a : E) :
    M a = a := by
  have h1 : HasFDerivAt (fun a : E => a) M 0 := h.hasFDerivAt.congr_of_eventuallyEq (he.mono fun _ h => h.symm)
  rw [h1.unique (hasFDerivAt_id 0)]; rfl

theorem strictFDeriv_local_group_law_eq_add {G : Type} [AddCommGroup G] {c : E → G} {s : E × E → E} {L : E × E →L[C] E} (hc : c 0 = 0)
    (h0 : s 0 = 0) (hs : HasStrictFDerivAt s L 0) (h1 : ∀ᶠ p : E × E in 𝓝 0, c (s p) = c p.1 + c p.2)
    (h2 : ∀ᶠ p : E × E in 𝓝 0, c p.1 = c p.2 → p.1 = p.2) (p : E × E) : L p = p.1 + p.2 := by
  have key : ∀ M : E →L[C] E × E, (∀ a : E, c (M a).1 + c (M a).2 = c a) → ∀ a : E, L (M a) = a := by
    intro M hM a
    have hM0 : Tendsto M (𝓝 0) (𝓝 0) := by simpa using M.continuous.tendsto 0
    have hd : HasStrictFDerivAt (fun a : E => s (M a)) (L.comp M) 0 :=
      HasStrictFDerivAt.comp 0 (by rwa [map_zero]) M.hasStrictFDerivAt
    have ht : Tendsto (fun a : E => (s (M a), a)) (𝓝 0) (𝓝 0) := by
      have := hd.continuousAt.tendsto.prodMk_nhds (tendsto_id (x := 𝓝 (0 : E)))
      show Tendsto _ _ (𝓝 ((0 : E), (0 : E)))
      simpa [h0] using this
    refine strictFDeriv_apply_eq_of_eventually_eq_id hd ?_ a
    filter_upwards [hM0.eventually h1, ht.eventually h2] with a ha hb
    exact hb (ha.trans (hM a))
  have k1 := key (ContinuousLinearMap.inl C E E) (by simp [hc]) p.1
  have k2 := key (ContinuousLinearMap.inr C E E) (by simp [hc]) p.2
  rw [← k1, ← k2, ← map_add]; simp

theorem eventually_forall_norm_le_of_eventually_nhds_zero {P : E → Prop} (h : ∀ᶠ a : E in 𝓝 0, P a) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a : E, ‖a‖ ≤ r → P a :=
  ((eventually_closedBall_subset h).filter_mono nhdsWithin_le_nhds).mono fun _ hr _ ha =>
    hr (mem_closedBall_zero_iff.2 ha)
end

theorem groupProperty_holds₃ : GroupProperty := by
  intro C _ _ _ I _ G _ c s L l hl hc h0 hs h1 h2
  have hL := strictFDeriv_local_group_law_eq_add hc h0 hs h1 h2
  have h3 := hs.isLittleO.def (c := 1 / 2) (by norm_num)
  filter_upwards [eventually_forall_norm_le_of_eventually_nhds_zero h1, eventually_forall_norm_le_of_eventually_nhds_zero h2, eventually_forall_norm_le_of_eventually_nhds_zero (E := ((I → C) × (I → C)) × ((I → C) × (I → C))) h3,
    self_mem_nhdsWithin] with r k1 k2 k3 hr
  have hr0 : 0 ≤ r := le_of_lt hr
  have nr : ∀ {a b : I → C}, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖(a, b)‖ ≤ r := fun ha hb => by
    rw [Prod.norm_def]; exact max_le ha hb
  have hz : ‖(0 : I → C)‖ ≤ r := by simpa using hr0
  have k4 : ∀ p q : (I → C) × (I → C), ‖p‖ ≤ r → ‖q‖ ≤ r →
      ‖s p - s q - ((p.1 - q.1) + (p.2 - q.2))‖ ≤ 1 / 2 * ‖p - q‖ := by
    intro p q hp hq
    have := k3 (p, q) (by rw [Prod.norm_def]; exact max_le hp hq)
    rwa [hL] at this
  have k5 : ∀ a : I → C, ‖a‖ ≤ r → ∀ n : ℕ, c (gp_m s a n) = n • c a := by
    intro a ha n
    induction n with
    | zero => simpa [gp_m] using hc
    | succ n ih => rw [gp_m, k1 _ (nr (m_ball hr0 h0 k4 ha n) ha), ih, succ_nsmul]
  have k6 : ∀ x x' : I → C, ‖x‖ ≤ r → ‖x'‖ ≤ r →
      ‖gp_m s x l - gp_m s x' l - (l : C) • (x - x')‖ ≤ 1 / 2 * ‖x - x'‖ := by
    intro x x' hx hx'
    rw [Nat.cast_smul_eq_nsmul]; exact m_app hr0 h0 k4 hx hx' l
  refine ⟨{ carrier := c '' closedBall 0 r, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl, ?_, ?_⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [mem_closedBall_zero_iff] at ha hb
    exact ⟨s (a, b), mem_closedBall_zero_iff.2 (norm_apply_pair_le_of_approx_add hr0 h0 k4 ha hb), k1 _ (nr ha hb)⟩
  · exact ⟨0, mem_closedBall_self hr0, hc⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [mem_closedBall_zero_iff] at ha
    obtain ⟨x, hx, hx'⟩ := exists_norm_le_and_eq_of_approx_linear (fun x => s (a, x)) (1 : C) norm_one r hr0 (fun x x' hx hx' => by
      simpa [Prod.norm_def] using k4 (a, x) (a, x') (nr ha hx) (nr ha hx')) (norm_apply_pair_le_of_approx_add hr0 h0 k4 ha hz) 0 hz
    refine ⟨x, mem_closedBall_zero_iff.2 hx, ?_⟩
    have := k1 _ (nr ha hx)
    rw [hx', hc] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  · rintro _ ⟨a, ha, rfl⟩
    rw [mem_closedBall_zero_iff] at ha
    obtain ⟨x, hx, hx'⟩ := exists_norm_le_and_eq_of_approx_linear (fun x => gp_m s x l) (l : C) hl r hr0 k6
      (by rw [local_group_law_iterate_zero h0]; exact hz) a ha
    exact ⟨c x, ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩, by rw [← k5 x hx, hx']⟩
  · rintro _ ⟨a, ha, rfl⟩ hx
    rw [mem_closedBall_zero_iff] at ha
    have e1 : gp_m s a l = 0 := k2 (gp_m s a l, 0) (nr (m_ball hr0 h0 k4 ha l) hz) (by rw [k5 a ha, hx, hc])
    have e2 := k6 a 0 ha hz
    rw [e1, local_group_law_iterate_zero h0, sub_zero, sub_zero, zero_sub, norm_neg, norm_smul, hl] at e2
    have e3 : a = 0 := norm_eq_zero.1 (by linarith [norm_nonneg a])
    rw [e3, hc]

end AbsoluteGrothendieck.CurvePlaceCharts
