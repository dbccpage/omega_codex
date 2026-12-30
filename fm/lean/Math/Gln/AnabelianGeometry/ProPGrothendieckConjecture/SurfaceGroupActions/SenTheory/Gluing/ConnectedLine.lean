import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open Polynomial Filter
variable {p : ℕ} [Fact p.Prime]
theorem exists_norm_between₂ {u y : Qb p} (h : ‖u‖ < ‖y‖) : ∃ x : Qb p, ‖u‖ < ‖x‖ ∧ ‖x‖ < ‖y‖ := by
  by_cases u0 : u = 0
  · subst u0; simpa using NormedField.exists_norm_lt (Qb p) (by simpa using h)
  obtain ⟨x, e⟩ := IsAlgClosed.exists_eq_mul_self (u * y)
  have e' := congrArg norm e
  have := norm_pos_iff.2 u0
  have := norm_nonneg x
  rw [norm_mul, norm_mul] at e'
  exact ⟨x, by nlinarith, by nlinarith⟩
theorem eventually_ratFunc_eval_add (r s : RatFunc (Qb p)) : ∀ᶠ z in cofinite, (r + s).eval (RingHom.id _) z = r.eval (RingHom.id _) z + s.eval (RingHom.id _) z :=
  ((eventually_cofinite_not_isRoot r.denom_ne_zero).and (eventually_cofinite_not_isRoot s.denom_ne_zero)).mono fun _ h => RatFunc.eval_add _ _ h.1 h.2
theorem Sm_add₂ {Y : Set (Qb p)} {r s δ} (h : IsSmallOffFiniteSet p Y r δ) (k : IsSmallOffFiniteSet p Y s δ) : IsSmallOffFiniteSet p Y (r + s) δ := by
  filter_upwards [h, k, eventually_ratFunc_eval_add r s] with z a b e m
  rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a m) (b m))
theorem Sm_neg₂ {Y : Set (Qb p)} {r δ} (h : IsSmallOffFiniteSet p Y r δ) : IsSmallOffFiniteSet p Y (-r) δ := by
  filter_upwards [h, eventually_ratFunc_eval_add r (-r)] with z a e m
  rw [add_neg_cancel, RatFunc.eval_zero] at e
  rw [← neg_eq_of_add_eq_zero_right e.symm, norm_neg]; exact a m
theorem Sm_of_subset {Y Z : Set (Qb p)} {r δ} (l : Y ⊆ Z) (h : IsSmallOffFiniteSet p Z r δ) : IsSmallOffFiniteSet p Y r δ := h.mono fun _ a m => a (l m)
theorem line_cover_connected {n : ℕ} (Y : Fin n → Set (Qb p)) (hY : ∀ i, IsAffinoidOrLineDomain p (Y i)) (cv : ∀ᶠ z in cofinite, ∃ i, z ∈ Y i) (P : Fin n → Prop)
    (dj : ∀ i j z, z ∈ Y i → z ∈ Y j → P i → P j) {i j a b} (ha : a ∈ Y i) (hb : b ∈ Y j) (hi : P i) : P j := by
  classical
  choose S T h0 hY using hY
  let F : Finset (Qb p × Qb p) := Finset.univ.biUnion fun i => S i ∪ T i
  have mS : ∀ i, ∀ q ∈ S i, q ∈ F := fun i q h => by simp only [F, Finset.mem_biUnion, Finset.mem_union]; exact ⟨i, by simp, .inl h⟩
  have mT : ∀ i, ∀ q ∈ T i, q ∈ F := fun i q h => by simp only [F, Finset.mem_biUnion, Finset.mem_union]; exact ⟨i, by simp, .inr h⟩
  have F0 : ∀ q ∈ F, q.2 ≠ 0 := fun q h => by
    simp only [F, Finset.mem_biUnion, Finset.mem_union] at h; obtain ⟨i, -, h⟩ := h; exact h0 i q h
  let R : Fin n → Qb p → ℝ → Prop := fun i a r => (∀ q ∈ S i, ‖q.2‖ ≤ max r ‖q.1 - a‖) ∧ ∀ q ∈ T i, max r ‖q.1 - a‖ ≤ ‖q.2‖
  have gen : ∀ a x : Qb p, x ≠ 0 → ∃ z, (∃ i, z ∈ Y i) ∧ ∀ i, z ∈ Y i ↔ R i a ‖x‖ := fun a x x0 => by
    obtain ⟨z, c, -, g⟩ := exists_generic_point_on_circle_of_eventually (F.finite_toSet.image Prod.fst) a x0 cv
    refine ⟨z, c, fun i => ?_⟩
    rw [hY i]
    exact and_congr (forall₂_congr fun q h => by rw [g _ ⟨q, mS i q h, rfl⟩]) (forall₂_congr fun q h => by rw [g _ ⟨q, mT i q h, rfl⟩])
  have dn : ∀ i a r s, s ≤ r → (∀ q ∈ F, ‖q.2‖ ≤ r → ‖q.2‖ ≤ s) → R i a r → R i a s := fun i a r s l h k =>
    ⟨fun q m => le_max_iff.2 ((le_max_iff.1 (k.1 q m)).imp_left (h q (mS i q m))), fun q m => (max_le_max_right _ l).trans (k.2 q m)⟩
  have up : ∀ i a r s, r ≤ s → (∀ q ∈ F, r ≤ ‖q.2‖ → s ≤ ‖q.2‖) → R i a r → R i a s := fun i a r s l h k =>
    ⟨fun q m => (k.1 q m).trans (max_le_max_right _ l), fun q m => max_le_iff.2 ((max_le_iff.1 (k.2 q m)).imp_left (h q (mT i q m)))⟩
  have key : ∀ a i, a ∈ Y i → ∀ m (r : ℝ), 0 ≤ r → (F.filter (‖·.2‖ ≤ r)).card = m → ∀ j, R j a r → (P i ↔ P j) := fun a i ha m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
    intro r r0 hm j hj
    rcases (F.filter (‖·.2‖ ≤ r)).eq_empty_or_nonempty with e | e
    · have := dn j a r 0 r0 (fun q h l => absurd l (Finset.filter_eq_empty_iff.1 e h)) hj
      have : a ∈ Y j := by rw [hY j]; simpa only [R, norm_sub_rev a, max_eq_right (norm_nonneg _), Set.mem_ofPred_eq] using this
      exact ⟨dj _ _ a ha this, dj _ _ a this ha⟩
    obtain ⟨y, my, hy⟩ := Finset.exists_max_image _ (‖·.2‖) e
    have my' := Finset.mem_filter.1 my
    have y0 := F0 y my'.1
    have hs := dn j a r _ my'.2 (fun q h l => hy q (Finset.mem_filter.2 ⟨h, l⟩)) hj
    obtain ⟨u, mu, hu⟩ := Finset.exists_max_image (insert 0 (F.filter (‖·.2‖ < ‖y.2‖))) (‖·.2‖) (Finset.insert_nonempty _ _)
    obtain ⟨x, x1, x2⟩ := exists_norm_between₂ (u := u.2) (y := y.2) (by
      rcases Finset.mem_insert.1 mu with rfl | h
      · simpa using y0
      · exact (Finset.mem_filter.1 h).2)
    obtain ⟨z, ⟨k, hk⟩, g⟩ := gen a x (norm_pos_iff.1 ((norm_nonneg _).trans_lt x1))
    have Rk := (g k).1 hk
    have ik := ih _ (hm ▸ Finset.card_lt_card ⟨fun q h => by
      rw [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.trans (x2.le.trans my'.2)⟩, fun h => x2.not_ge (Finset.mem_filter.1 (h my)).2⟩) ‖x‖ (norm_nonneg _) rfl k Rk
    have Rs := up k a _ _ x2.le (fun q h l => not_lt.1 fun n => (hu q (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h, n⟩))).not_gt (x1.trans_le l)) Rk
    obtain ⟨w, -, g⟩ := gen a y.2 y0
    exact ik.trans ⟨dj _ _ w ((g k).2 Rs) ((g j).2 hs), dj _ _ w ((g j).2 hs) ((g k).2 Rs)⟩
  by_cases e : a = b
  · exact dj _ _ a ha (e ▸ hb) hi
  obtain ⟨z, ⟨k, hk⟩, g⟩ := gen a (a - b) (sub_ne_zero.2 e)
  have Rk := (g k).1 hk
  have l : ∀ a b q : Qb p, max ‖a - b‖ ‖q - b‖ ≤ max ‖a - b‖ ‖q - a‖ := fun a b q =>
    max_le (le_max_left _ _) (by simpa using IsUltrametricDist.norm_add_le_max (a - b) (q - a))
  have l' : ∀ q, max ‖a - b‖ ‖q - b‖ = max ‖a - b‖ ‖q - a‖ := fun q => (l a b q).antisymm (norm_sub_rev b a ▸ l b a q)
  exact (key b j hb _ _ (norm_nonneg (a - b)) rfl k (by simpa only [R, l'] using Rk)).2 ((key a i ha _ _ (norm_nonneg _) rfl k Rk).1 hi)
theorem ml_of_m1 : M1 → RationalFunctionGluing := by
  intro m1 p _ n Y r δ d0 hY cv h
  classical
  obtain ⟨a, i, ha⟩ := cv.exists
  let G : Finset (Fin n) → Prop := fun I => i ∈ I ∧ IsAffinoidOrLineDomain p (⋃ j ∈ I, Y j) ∧ ∃ u, ∀ j ∈ I, IsSmallOffFiniteSet p (Y j) (u - r j) δ
  have g0 : G {i} := ⟨by simp, by simpa using hY i, r i, by simp [IsSmallOffFiniteSet, d0.not_gt]⟩
  obtain ⟨I, mI, hI⟩ := Finset.exists_max_image (Finset.univ.filter G) Finset.card ⟨_, by simpa using g0⟩
  obtain ⟨iI, aI, u, hu⟩ := (Finset.mem_filter.1 mI).2
  have dj : ∀ j k z, z ∈ Y j → z ∈ Y k → j ∈ I → k ∈ I := fun j k z zj zk jI => by_contra fun kI => by
    obtain ⟨af, sp⟩ := m1 p _ _ aI (hY k) ⟨z, Set.mem_biUnion jI zj, zk⟩
    have s : IsSmallOffFiniteSet p ((⋃ j ∈ I, Y j) ∩ Y k) (u - r k) δ := by
      have : ∀ j ∈ I, IsSmallOffFiniteSet p (Y j ∩ Y k) (u - r k) δ := fun j m => by
        simpa using Sm_add₂ (Sm_of_subset Set.inter_subset_left (hu j m)) (h j k)
      filter_upwards [(eventually_all_finset I).2 this] with w hw m
      obtain ⟨j, b, c⟩ := Set.mem_iUnion₂.1 m.1
      exact hw j b ⟨c, m.2⟩
    obtain ⟨v, v1, v2⟩ := sp _ _ s
    have : G (insert k I) := ⟨Finset.mem_insert_of_mem iI, by rwa [Finset.set_biUnion_insert, Set.union_comm], u - v, fun j m => by
      rcases Finset.mem_insert.1 m with rfl | m
      · rwa [sub_right_comm]
      · rw [sub_right_comm, sub_eq_add_neg]
        exact Sm_add₂ (hu j m) (Sm_neg₂ (Sm_of_subset (Set.subset_biUnion_of_mem (u := Y) m) v1))⟩
    have := hI _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩)
    rw [Finset.card_insert_of_notMem kI] at this
    omega
  refine ⟨u, fun j => ?_⟩
  rcases (Y j).eq_empty_or_nonempty with e | ⟨b, hb⟩
  · simp [IsSmallOffFiniteSet, e]
  · exact hu j (line_cover_connected Y hY cv (· ∈ I) dj ha hb iI)
end ProPGrothendieck.SenTheoryCharts
