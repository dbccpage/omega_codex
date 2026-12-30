import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

private theorem map_yy_of_map_generators {G H : Type} [Group G] [Group H] (u : G →* H) (σ : ℕ → G) (τ : ℕ → H)
    (n : ℕ) (h : ∀ i < n, u (σ i) = τ i) : ∀ i ≤ n, u (yy σ i) = yy τ i := by
  intro i
  induction i with
  | zero => intro _; simp [yy]
  | succ i ih => intro hi; simp [yy, ih (by omega), h i (by omega)]

private theorem monoidHom_map_om₂ {G H : Type} [Group G] [Group H] (u : G →* H) (σ : ℕ → G) (τ : ℕ → H)
    (n : ℕ) (h : ∀ i < n, u (σ i) = τ i) : ∀ k ≤ n + 1, u (om σ k) = om τ k := by
  intro k
  induction k with
  | zero => intro _; simp [om]
  | succ k ih => intro hk; simp [om, ih (by omega), map_yy_of_map_generators u σ τ n h k (by omega)]

private theorem sd_satisfiesBraidRelations (n : ℕ) : SatisfiesBraidRelations n (sd n) := by
  have key : ∀ r ∈ artinBraidRelations n, (PresentedGroup.mk (artinBraidRelations n) r) = 1 := fun r hr =>
    PresentedGroup.one_of_mem hr
  constructor
  · intro i hi
    have := key _ ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, Or.inl ⟨rfl, rfl⟩⟩
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    simp only [sd, dif_pos hi, dif_pos (show i < n by omega)]
    simpa [PresentedGroup.of] using this
  · intro i j hij hj
    have := key _ ⟨⟨i, by omega⟩, ⟨j, hj⟩, Or.inr ⟨hij, rfl⟩⟩
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    simp only [sd, dif_pos hj, dif_pos (show i < n by omega)]
    simpa [PresentedGroup.of, Commute, SemiconjBy] using this

private theorem satisfiesBraidRelations_map {G H : Type} [Group G] [Group H] (u : G →* H) (σ : ℕ → G) (n : ℕ)
    (h : SatisfiesBraidRelations n σ) : SatisfiesBraidRelations n (fun i => u (σ i)) :=
  ⟨fun i hi => by simpa using congrArg u (h.1 i hi), fun i j a b => (h.2 i j a b).map u⟩

private theorem satisfiesBraidRelations_lift {G : Type} [Group G] (n : ℕ) (τ : ℕ → G) (h : SatisfiesBraidRelations n τ) :
    ∃ u : Br n →* G, ∀ i < n, u (sd n i) = τ i := by
  refine ⟨PresentedGroup.toGroup (f := fun i : Fin n => τ i) ?_, fun i hi => ?_⟩
  · rintro r ⟨i, j, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · rw [map_mul, map_inv, mul_inv_eq_one]
      simp only [map_mul, FreeGroup.lift_apply_of, ← e]
      exact h.1 i (by omega)
    · rw [map_mul, map_inv, mul_inv_eq_one]
      simp only [map_mul, FreeGroup.lift_apply_of]
      exact h.2 i j e j.2
  · simp [sd, hi]

private def pq (n : ℕ) : Br n →* ProfiniteBraidModFullTwist n := Hat.of.comp (QuotientGroup.mk' _)

private theorem sq_eq (n i : ℕ) : sq n i = pq n (sd n i) := Hat.lift_of _ _

private theorem braidModFullTwist_fg (n : ℕ) : Group.FG (BraidModFullTwist n) := by
  have : Group.FG (Br n) := inferInstanceAs
    (Group.FG (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (artinBraidRelations n)))
  infer_instance

private theorem QQ_mem_of_isClosed_of_generators_mem (n : ℕ) (S : Subgroup (ProfiniteBraidModFullTwist n)) (c : IsClosed (S : Set (ProfiniteBraidModFullTwist n)))
    (h : ∀ i < n, sq n i ∈ S) (w : ProfiniteBraidModFullTwist n) : w ∈ S := by
  refine hat_ind c (fun g => ?_) w
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ g
  have : b ∈ S.comap (pq n) := by
    refine PresentedGroup.generated_by _ _ (fun j => ?_) b
    have := h j j.2
    rw [sq_eq] at this
    simpa [sd] using this
  exact this

private theorem mem_closed_subgroup_of_tA_mem {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] {m : ProfiniteInt₃} {f : F2}
    (hs : Function.Surjective (act m f)) (S : Subgroup P) (c : IsClosed (S : Set P)) {v s : P}
    (hv : lp v m ∈ S) (ht : tA (ph P f) (mu P m) v s ∈ S) : s ∈ S := by
  change (ev v (s ^ 2) f)⁻¹ * lp s m * ev v (s ^ 2) f ∈ S at ht
  have h2 : zp (s ^ 2) m = zp s m * zp s m := by rw [pow_two, mul_profinitePow_of_commute (Commute.refl s)]
  have hc : Commute s (zp s m) := commute_profinitePow_right (Commute.refl s) m
  have h3 : lp (s ^ 2) m = lp s m * lp s m := by
    have h4 := (hc.mul_right hc).eq
    rw [lp, lp, h2, pow_two]
    rw [mul_assoc _ s, ← mul_assoc s, h4]
    simp only [mul_assoc]
  have all : ∀ w, ev v (s ^ 2) w ∈ S := by
    intro w
    obtain ⟨w, rfl⟩ := hs w
    rw [act, ev_map]
    refine ev_mem S c ?_ ?_ w
    · rw [lp_map, ev_x]; exact hv
    · rw [map_mul, map_mul, map_inv, lp_map, ev_y, h3]
      convert S.mul_mem ht ht using 1
      group
  have h5 : s ^ 2 ∈ S := by simpa using all fy
  have h6 : lp s m ∈ S := by
    have := S.mul_mem (S.mul_mem (all f) ht) (S.inv_mem (all f))
    convert this using 1
    group
  rw [lp, ← h2] at h6
  exact (S.mul_mem_cancel_left (profinitePow_mem_of_isClosed S c h5 m)).1 h6

theorem actOf_holds : ActOf := by
  intro hO hC h3 hH m f hG n
  have bt : SatisfiesBraidRelations n (sq n) := by
    have := satisfiesBraidRelations_map (pq n) _ n (sd_satisfiesBraidRelations n)
    simpa only [← sq_eq] using this
  obtain ⟨b1, b2, b3⟩ := h3 (ProfiniteBraidModFullTwist n) (ph _ f) (mu _ m)
    (hO m f ⟨hG.der, hG.two, hG.three, hG.bij⟩ _) (hC m f hG _) n (sq n) bt
  obtain ⟨u, hu⟩ := satisfiesBraidRelations_lift n _ b1
  have o1 : om (sq n) (n + 1) = 1 := by
    rw [← monoidHom_map_om₂ (pq n) (sd n) (sq n) n (fun i _ => (sq_eq n i).symm) _ le_rfl]
    have : QuotientGroup.mk' (Subgroup.normalClosure {om (sd n) (n + 1)}) (om (sd n) (n + 1)) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    rw [pq, MonoidHom.comp_apply, this, map_one]
  have hk : Subgroup.normalClosure {om (sd n) (n + 1)} ≤ u.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ rfl
    change u _ = 1
    rw [monoidHom_map_om₂ u _ _ n hu _ le_rfl, b3 _ le_rfl, o1]
    simp [lm, mu, one_profinitePow]
  let s : ProfiniteBraidModFullTwist n →ₜ* ProfiniteBraidModFullTwist n := Hat.lift (QuotientGroup.lift _ u hk)
  have hs : ∀ i < n, s (sq n i) = sa (ph _ f) (mu _ m) (sq n) i := by
    intro i hi
    rw [← hu i hi, sq_eq]
    exact Hat.lift_of _ _
  have onto : Function.Surjective s := by
    have c : IsClosed (s.toMonoidHom.range : Set (ProfiniteBraidModFullTwist n)) :=
      (isCompact_range s.continuous).isClosed
    refine QQ_mem_of_isClosed_of_generators_mem n s.toMonoidHom.range c (fun i hi => ?_)
    refine mem_closed_subgroup_of_tA_mem hG.bij.2 _ c (v := yy (sq n) i) ⟨yy (sq n) i, ?_⟩ ⟨sq n i, hs i hi⟩
    rw [map_yy_of_map_generators s.toMonoidHom _ _ n hs i hi.le, b2 i hi.le]
    rfl
  have := braidModFullTwist_fg n
  refine ⟨s, ⟨hH _ s onto, onto⟩, hs, fun k hk => ?_⟩
  exact (monoidHom_map_om₂ s.toMonoidHom _ _ n hs k hk).trans (b3 k hk)

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
