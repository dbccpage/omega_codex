import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.PolarPart

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime]
theorem eventually_cofinite_eval_ne_zero {Q : (Qb p)[X]} (hQ : Q ≠ 0) : ∀ᶠ z in cofinite, Q.eval z ≠ 0 := by
  rw [eventually_cofinite]; simpa using finite_setOfPred_isRoot hQ
theorem eventually_cofinite_eval_add (r s : RatFunc (Qb p)) : ∀ᶠ z in cofinite, (r + s).eval (RingHom.id _) z = r.eval (RingHom.id _) z + s.eval (RingHom.id _) z := by
  filter_upwards [eventually_cofinite_eval_ne_zero r.denom_ne_zero, eventually_cofinite_eval_ne_zero s.denom_ne_zero] with z h1 h2 using RatFunc.eval_add _ _ h1 h2
theorem eventually_cofinite_eval_div (A Q : (Qb p)[X]) (hQ : Q ≠ 0) : ∀ᶠ z in cofinite, (algebraMap _ _ A / algebraMap _ _ Q : RatFunc (Qb p)).eval (RingHom.id _) z = A.eval z / Q.eval z := by
  set r : RatFunc (Qb p) := algebraMap _ _ A / algebraMap _ _ Q with hr
  filter_upwards [eventually_cofinite_eval_ne_zero r.denom_ne_zero, eventually_cofinite_eval_ne_zero hQ] with z h1 h2
  have := congrArg (eval z) ((RatFunc.num_mul_eq_mul_denom_iff hQ).2 hr)
  simp only [eval_mul] at this
  exact (div_eq_div_iff h1 h2).2 this
theorem small_on_add {Y : Set (Qb p)} {r s δ} (h : IsSmallOffFiniteSet p Y r δ) (h' : IsSmallOffFiniteSet p Y s δ) : IsSmallOffFiniteSet p Y (r + s) δ := by
  filter_upwards [h, h', eventually_cofinite_eval_add r s] with z h1 h2 h3 hz
  rw [h3]; exact ultrametric_norm_add_le_of_le₁₀ (h1 hz) (h2 hz)
theorem small_on_sub {Y : Set (Qb p)} {r s δ} (h : IsSmallOffFiniteSet p Y r δ) (h' : IsSmallOffFiniteSet p Y s δ) : IsSmallOffFiniteSet p Y (r - s) δ := by
  filter_upwards [h, h', eventually_cofinite_eval_add (r - s) s] with z h1 h2 h3 hz
  rw [sub_add_cancel] at h3
  rw [eq_sub_of_add_eq h3.symm]; exact ultrametric_norm_sub_le_of_le₇ (h1 hz) (h2 hz)
theorem small_ratFunc_mono {Y Z : Set (Qb p)} {r δ} (h : IsSmallOffFiniteSet p Y r δ) (e : Z ⊆ Y) : IsSmallOffFiniteSet p Z r δ := by
  filter_upwards [h] with z h1 hz using h1 (e hz)
theorem small_ratFunc_zero (Y : Set (Qb p)) {δ : ℝ} (h : 0 ≤ δ) : IsSmallOffFiniteSet p Y 0 δ := .of_forall fun z _ => by simpa using h
theorem isAffinoidOrLineDomain_inter_of_both {Y Z : Set (Qb p)} (hY : IsAffinoidOrLineDomain p Y) (hZ : IsAffinoidOrLineDomain p Z) : IsAffinoidOrLineDomain p (Y ∩ Z) := by
  classical
  obtain ⟨S, T, h, rfl⟩ := hY
  obtain ⟨S', T', h', rfl⟩ := hZ
  refine ⟨S ∪ S', T ∪ T', fun q hq => ?_, ?_⟩
  · simp only [Finset.mem_union] at hq; have := h q; have := h' q; tauto
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]; tauto
theorem isOpen_of_isAffinoidOrLineDomain {Y : Set (Qb p)} (hY : IsAffinoidOrLineDomain p Y) : IsOpen Y := by
  obtain ⟨S, T, h, rfl⟩ := hY
  have : {z : Qb p | (∀ q ∈ S, ‖q.2‖ ≤ ‖z - q.1‖) ∧ ∀ q ∈ T, ‖z - q.1‖ ≤ ‖q.2‖} = (⋂ q ∈ S, (Metric.ball q.1 ‖q.2‖)ᶜ) ∩ ⋂ q ∈ T, Metric.closedBall q.1 ‖q.2‖ := by
    ext z; simp [dist_eq_norm]
  rw [this]
  exact (isOpen_biInter_finset fun q _ => (IsUltrametricDist.isClosed_ball _ _).isOpen_compl).inter
    (isOpen_biInter_finset fun q hq => IsUltrametricDist.isOpen_closedBall _ (norm_ne_zero_iff.2 (h q (.inr hq))))
theorem exists_small_splitting_one_hole {W : Set (Qb p)} (hW : IsAffinoidOrLineDomain p W) {a c x : Qb p} (hc : c ≠ 0) (hx : x ∈ W) (hx' : ‖c‖ ≤ ‖x - a‖) {r δ} (hδ : 0 ≤ δ)
    (hr : IsSmallOffFiniteSet p ({z | ‖c‖ ≤ ‖z - a‖} ∩ W) r δ) : ∃ u, IsSmallOffFiniteSet p {z | ‖c‖ ≤ ‖z - a‖} u δ ∧ IsSmallOffFiniteSet p W (r - u) δ := by
  by_cases hw : ∀ w ∈ W, ‖c‖ ≤ ‖w - a‖
  · exact ⟨0, small_ratFunc_zero _ hδ, by rw [sub_zero]; exact small_ratFunc_mono hr fun w h => ⟨hw w h, h⟩⟩
  push Not at hw
  obtain ⟨w, wW, hw⟩ := hw
  obtain ⟨𝒢, _, hle, hG⟩ := exists_circle_generic_filter a c hc
  have GW : ∀ᶠ z in 𝒢, z ∈ W := by
    obtain ⟨S, T, h, rfl⟩ := hW
    refine ((eventually_all_finset S).2 fun q hq => ?_).and ((eventually_all_finset T).2 fun q hq => ?_)
    · filter_upwards [hG q.1] with z hz
      have := wW.1 q hq
      have := ultrametric_triangle_cases w q.1 a
      grind
    · filter_upwards [hG q.1] with z hz
      have := wW.2 q hq
      have := hx.2 q hq
      have := ultrametric_triangle_cases w q.1 a
      have := ultrametric_triangle_cases w q.1 x
      have := ultrametric_triangle_cases w a x
      grind
  obtain ⟨A, B, Q₁, Q₂, e1, e2, h2, hA, hB⟩ := exists_polarPart_ball hG (norm_pos_iff.2 hc) r.denom r.denom_ne_zero r.num δ hδ (by
    filter_upwards [hle hr, GW, hG a, hle (eventually_cofinite_eval_ne_zero r.denom_ne_zero)] with z h1 h2 h3 h4
    have h5 : ‖r.num.eval z / r.denom.eval z‖ ≤ δ := h1 ⟨(le_max_left _ _).trans h3.ge, h2⟩
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 h4)] at h5)
  have n := r.denom_ne_zero
  rw [e1] at n
  have n1 := left_ne_zero_of_mul n
  have n2 := right_ne_zero_of_mul n
  have hu : IsSmallOffFiniteSet p {z | ‖c‖ ≤ ‖z - a‖} (algebraMap _ _ A / algebraMap _ _ Q₁) δ := by
    filter_upwards [eventually_cofinite_eval_div A Q₁ n1, eventually_cofinite_eval_ne_zero n1] with z h1 h3 hz
    rw [h1, norm_div, div_le_iff₀ (norm_pos_iff.2 h3)]; exact hA z hz
  refine ⟨_, hu, ?_⟩
  have e : r - algebraMap _ _ A / algebraMap _ _ Q₁ = algebraMap _ _ B / algebraMap _ _ Q₂ := by
    have := RatFunc.algebraMap_ne_zero n1
    have := RatFunc.algebraMap_ne_zero n2
    rw [← r.num_div_denom, e1, e2]; simp only [map_add, map_mul]; field_simp; ring
  filter_upwards [small_on_sub hr (small_ratFunc_mono hu Set.inter_subset_left), eventually_cofinite_eval_div B Q₂ n2] with z h1 h3 hz
  by_cases h : ‖c‖ ≤ ‖z - a‖
  · exact h1 ⟨h, hz⟩
  · rw [e, h3]; exact norm_eval_div_le_of_eventually_generic hG (not_le.1 h) B Q₂ h2 hδ hB
def hasSmallSplitting (Y Z : Set (Qb p)) (δ : ℝ) : Prop := ∀ r, IsSmallOffFiniteSet p (Y ∩ Z) r δ → ∃ u, IsSmallOffFiniteSet p Y u δ ∧ IsSmallOffFiniteSet p Z (r - u) δ
theorem hasSmallSplitting_symm {Y Z : Set (Qb p)} {δ} (h : hasSmallSplitting Y Z δ) : hasSmallSplitting Z Y δ := fun r hr => by
  obtain ⟨u, h1, h2⟩ := h r (Set.inter_comm Z Y ▸ hr)
  exact ⟨r - u, h2, by rwa [sub_sub_cancel]⟩
def discIntersectionDomain (S T : Finset (Qb p × Qb p)) : Set (Qb p) := {z | (∀ q ∈ S, ‖q.2‖ ≤ ‖z - q.1‖) ∧ ∀ q ∈ T, ‖z - q.1‖ ≤ ‖q.2‖}
theorem hasSmallSplitting_discIntersectionDomain {Z : Set (Qb p)} (hZ : IsAffinoidOrLineDomain p Z) {x δ} (hx : x ∈ Z) (hδ : 0 ≤ δ) (T : Finset (Qb p × Qb p)) (h0 : hasSmallSplitting (discIntersectionDomain ∅ T) Z δ) (S : Finset (Qb p × Qb p)) :
    (∀ q, q ∈ S ∨ q ∈ T → q.2 ≠ 0) → x ∈ discIntersectionDomain S T → hasSmallSplitting (discIntersectionDomain S T) Z δ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun _ _ => h0
  | insert q S _ ih =>
    intro h hxY r hr
    have e : discIntersectionDomain (insert q S) T = {z | ‖q.2‖ ≤ ‖z - q.1‖} ∩ discIntersectionDomain S T := by
      ext z; simp only [discIntersectionDomain, Finset.forall_mem_insert, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    have h' : ∀ q, q ∈ S ∨ q ∈ T → q.2 ≠ 0 := fun q hq => h q (hq.imp_left Finset.mem_insert_of_mem)
    rw [e] at hxY hr ⊢
    obtain ⟨u, h1, h2⟩ := exists_small_splitting_one_hole (isAffinoidOrLineDomain_inter_of_both (Y := discIntersectionDomain S T) ⟨S, T, h', rfl⟩ hZ) (h q (by simp)) ⟨hxY.2, hx⟩ hxY.1 hδ (Set.inter_assoc _ _ _ ▸ hr)
    obtain ⟨v, h3, h4⟩ := ih h' hxY.2 _ h2
    exact ⟨u + v, small_on_add (small_ratFunc_mono h1 Set.inter_subset_left) (small_ratFunc_mono h3 Set.inter_subset_right), by rwa [← sub_sub]⟩
theorem hasSmallSplitting_discIntersectionDomain₂ (T T' : Finset (Qb p × Qb p)) {x δ} (hδ : 0 ≤ δ) (hx : x ∈ discIntersectionDomain ∅ T) (hx' : x ∈ discIntersectionDomain ∅ T') : hasSmallSplitting (discIntersectionDomain ∅ T) (discIntersectionDomain ∅ T') δ := by
  have key : ∀ U : Finset (Qb p × Qb p), x ∈ discIntersectionDomain ∅ U → ∀ y ∈ discIntersectionDomain ∅ U, ∀ z, ‖z - x‖ ≤ ‖y - x‖ → z ∈ discIntersectionDomain ∅ U := fun U hU y hy z hz => ⟨by simp, fun q hq => by
    have := hU.2 q hq
    have := hy.2 q hq
    have := ultrametric_triangle_cases z x q.1
    have := ultrametric_triangle_cases y x q.1
    grind⟩
  intro r hr
  by_cases h : discIntersectionDomain ∅ T ⊆ discIntersectionDomain ∅ T'
  · exact ⟨r, small_ratFunc_mono hr (Set.subset_inter subset_rfl h), by rw [sub_self]; exact small_ratFunc_zero _ hδ⟩
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 h
  refine ⟨0, small_ratFunc_zero _ hδ, ?_⟩
  rw [sub_zero]
  refine small_ratFunc_mono hr fun z hz => ⟨?_, hz⟩
  exact key T hx y hy z (le_of_not_ge fun e => hy' (key T' hx' z hz y e))
theorem isAffinoidOrLineDomain_union {Y Z : Set (Qb p)} (hY : IsAffinoidOrLineDomain p Y) (hZ : IsAffinoidOrLineDomain p Z) {x} (hx : x ∈ Y) (hx' : x ∈ Z) : IsAffinoidOrLineDomain p (Y ∪ Z) := by
  classical
  obtain ⟨S, T, h, eY⟩ := hY
  obtain ⟨S', T', h', eZ⟩ := hZ
  refine ⟨(S ∪ S').filter fun q => ∀ w ∈ Y ∪ Z, ‖q.2‖ ≤ ‖w - q.1‖, (T ∪ T').filter fun q => ∀ w ∈ Y ∪ Z, ‖w - q.1‖ ≤ ‖q.2‖, fun q hq => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_union] at hq; have := h q; have := h' q; tauto
  refine Set.Subset.antisymm (fun z hz => ⟨fun q hq => (Finset.mem_filter.1 hq).2 z hz, fun q hq => (Finset.mem_filter.1 hq).2 z hz⟩) fun z hz => ?_
  by_contra hn
  have k : ∀ (U V : Finset (Qb p × Qb p)) (A B : Set (Qb p)), U ⊆ S ∪ S' → V ⊆ T ∪ T' → A = discIntersectionDomain U V → A ∪ B = Y ∪ Z →
      ∃ w ∈ B, ∃ b : Qb p, ∃ σ : ℝ, (‖z - b‖ < σ ∧ ‖w - b‖ < σ ∧ ∀ y ∈ A, σ ≤ ‖y - b‖) ∨ (σ < ‖z - b‖ ∧ σ < ‖w - b‖ ∧ ∀ y ∈ A, ‖y - b‖ ≤ σ) := by
    rintro U V _ B hU hV rfl e
    have hA : z ∉ discIntersectionDomain U V := fun h => hn (e ▸ Or.inl h)
    simp only [discIntersectionDomain, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hA
    rcases hA with ⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩
    · by_contra! H
      refine hq'.not_ge (hz.1 q (Finset.mem_filter.2 ⟨hU hq, fun w hw => ?_⟩))
      rcases e ▸ hw with hw | hw
      · exact hw.1 q hq
      · by_contra! H'
        obtain ⟨y, hy, hy'⟩ := (H w hw q.1 _).1 hq' H'
        exact hy'.not_ge (hy.1 q hq)
    · by_contra! H
      refine hq'.not_ge (hz.2 q (Finset.mem_filter.2 ⟨hV hq, fun w hw => ?_⟩))
      rcases e ▸ hw with hw | hw
      · exact hw.2 q hq
      · by_contra! H'
        obtain ⟨y, hy, hy'⟩ := (H w hw q.1 _).2 hq' H'
        exact hy'.not_ge (hy.2 q hq)
  obtain ⟨w, hw, b, σ, H⟩ := k S T Y Z Finset.subset_union_left Finset.subset_union_left eY rfl
  obtain ⟨w', hw', b', σ', H'⟩ := k S' T' Z Y Finset.subset_union_right Finset.subset_union_right eZ (Set.union_comm _ _)
  have k1 : ∀ {z w w' x b : Qb p} {σ : ℝ}, ‖z - b‖ < σ → ‖w - b‖ < σ → σ ≤ ‖w' - b‖ → σ ≤ ‖x - b‖ →
      ‖z - w‖ < ‖z - w'‖ ∧ ‖z - w‖ < ‖x - w‖ := fun {z w w' x b σ} h1 h2 h3 h4 => by
    have := ultrametric_triangle_cases z w b
    have := ultrametric_triangle_cases z w' b
    have := ultrametric_triangle_cases x w b
    grind
  have k2 : ∀ {z w w' x b : Qb p} {σ : ℝ}, σ < ‖z - b‖ → σ < ‖w - b‖ → ‖w' - b‖ ≤ σ → ‖x - b‖ ≤ σ →
      ‖x - w'‖ < ‖x - w‖ ∧ ‖x - w'‖ < ‖z - w'‖ := fun {z w w' x b σ} h1 h2 h3 h4 => by
    have := ultrametric_triangle_cases x w b
    have := ultrametric_triangle_cases z w' b
    have := ultrametric_triangle_cases x w' b
    grind
  rcases H with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases H' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
  · exact (k1 a1 a2 (a3 _ hw') (a3 _ hx)).1.not_gt (k1 b1 b2 (b3 _ hw) (b3 _ hx')).1
  · exact (k1 a1 a2 (a3 _ hw') (a3 _ hx)).2.not_gt (k2 b1 b2 (b3 _ hw) (b3 _ hx')).2
  · exact (k2 a1 a2 (a3 _ hw') (a3 _ hx)).2.not_gt (k1 b1 b2 (b3 _ hw) (b3 _ hx')).2
  · exact (k2 a1 a2 (a3 _ hw') (a3 _ hx)).1.not_gt (k2 b1 b2 (b3 _ hw) (b3 _ hx')).1
theorem m1_holds₃ : M1 := by
  rintro p _ Y Z hY hZ ⟨x, hx, hx'⟩
  refine ⟨isAffinoidOrLineDomain_union hY hZ hx hx', fun r δ hr => ?_⟩
  have hδ : 0 ≤ δ := by
    have := (infinite_of_mem_nhds x ((isOpen_of_isAffinoidOrLineDomain (isAffinoidOrLineDomain_inter_of_both hY hZ)).mem_nhds ⟨hx, hx'⟩))
    obtain ⟨z, h1, h2⟩ := ((Set.infinite_iff_frequently_cofinite.1 this).and_eventually hr).exists
    exact (norm_nonneg _).trans (h2 h1)
  obtain ⟨S, T, h, rfl⟩ := hY
  refine hasSmallSplitting_discIntersectionDomain hZ hx' hδ T (hasSmallSplitting_symm ?_) S h hx r hr
  obtain ⟨S', T', h', rfl⟩ := hZ
  have x0 : x ∈ discIntersectionDomain ∅ T := ⟨by simp, hx.2⟩
  exact hasSmallSplitting_discIntersectionDomain ⟨∅, T, fun q hq => h q (.inr (by simpa using hq)), rfl⟩ x0 hδ T' (hasSmallSplitting_discIntersectionDomain₂ T' T hδ ⟨by simp, hx'.2⟩ x0) S' h' hx'
end ProPGrothendieck.SenTheoryCharts
