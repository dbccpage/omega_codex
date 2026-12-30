import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [TotallyDisconnectedSpace Q] {N : Subgroup Q} [N.Normal] [CompactSpace N]
  {m : ProfiniteInt₃} {f : F2} {β : N →ₜ* N}

omit [CompactSpace Q] [TotallyDisconnectedSpace Q] [CompactSpace N] in
theorem braidEndomorphismRelation_comp_conj (hc : ∀ b, ∃ u, ∀ g, β (normalSubgroupConj N b g) = u * normalSubgroupConj N b (β g) * u⁻¹)
    {D : N →ₜ* F2} (e : BraidEndomorphismRelation m f β D) (b : Q) : BraidEndomorphismRelation m f β (D.comp (normalSubgroupConj N b)) := by
  obtain ⟨u, hu⟩ := hc b
  obtain ⟨t, ht⟩ := e
  refine ⟨(D u)⁻¹ * t, fun g => ?_⟩
  have : normalSubgroupConj N b (β g) = u⁻¹ * β (normalSubgroupConj N b g) * u := by rw [hu]; group
  show D (normalSubgroupConj N b (β g)) = _ * act m f (D (normalSubgroupConj N b g)) * _
  rw [this, map_mul, map_mul, map_inv, ht]; group

omit [CompactSpace Q] in
theorem isConj_lp_of_conj (hc : ∀ b, ∃ u, ∀ g, β (normalSubgroupConj N b g) = u * normalSubgroupConj N b (β g) * u⁻¹)
    {r s : N} (b : Q) (hs : b * r.1 * b⁻¹ = s.1) (h : IsConj (lp r m) (β r)) :
    IsConj (lp s m) (β s) := by
  obtain rfl : normalSubgroupConj N b r = s := Subtype.ext hs
  obtain ⟨u, hu⟩ := hc b
  rw [hu, ← lp_map]
  exact ((normalSubgroupConj N b).toMonoidHom.map_isConj h).trans (isConj_iff.2 ⟨u, rfl⟩)

omit [CompactSpace Q] in
theorem kernelCondition_of_conj {D E : N →ₜ* F2} {r s : N} (b : Q) (hs : b * r.1 * b⁻¹ = s.1)
    (hE : ∀ g, E g = 1 → D (normalSubgroupConj N b g) = 1) (h : A4Ker D s) : A4Ker E r := by
  obtain rfl : normalSubgroupConj N b r = s := Subtype.ext hs
  intro g hg c
  obtain ⟨k, hk⟩ := h _ (hE g hg) (c.map _)
  refine ⟨k, (MulAut.conjNormal b).injective ?_⟩
  exact (map_profinitePow (normalSubgroupConj N b) r k).trans hk
end

theorem braidActionImplication5_holds : BraidActionImplication5 := by
  intro _ hK h3 hE hU hX hC m β f hS hf hT
  obtain ⟨D, hD⟩ := a4_D h3 hE hU
  have hab := (braid_relations_quotient_generators 3).1 0 (by norm_num)
  have hbc := (braid_relations_quotient_generators 3).1 1 (by norm_num)
  have hac := (braid_relations_quotient_generators 3).2 0 2 (by norm_num) (by norm_num)
  simp only [zero_add, Nat.reduceAdd] at hab hbc
  have sa : (sq 3 0, sq 2 0) ∈ EraseStrandGraphQuotient 2 := Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (Or.inl ⟨0, by norm_num, rfl⟩))
  have sb' : (sq 3 1, sq 2 1) ∈ EraseStrandGraphQuotient 2 := Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (Or.inl ⟨1, by norm_num, rfl⟩))
  have sc : (sq 3 2 ^ 2, 1) ∈ EraseStrandGraphQuotient 2 := Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (Or.inr rfl))
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := a4_vals hab hbc hac (EraseStrandGraphQuotient 2) sa sb' sc
    (by rw [← om_three_eq_fullTwistTwoLetters]; exact om_sq_two_three_eq_one₂ hK)
  obtain ⟨t, ta, tb, tc⟩ := exists_conj_swap_braid_generators hab hbc hac
  have Dx : ∀ (g : AuxiliaryBraidTypeOfRank 3) x, g.1 = x → (x, sq 2 0 ^ 2) ∈ EraseStrandGraphQuotient 2 → D g = fx := by
    rintro g _ rfl h; rw [hD, e3, ev_x]; exact h
  have Dy : ∀ (g : AuxiliaryBraidTypeOfRank 3) x, g.1 = x → (x, sq 2 1 ^ 2) ∈ EraseStrandGraphQuotient 2 → D g = fy := by
    rintro g _ rfl h; rw [hD, e3, ev_y]; exact h
  have D1 : ∀ (g : AuxiliaryBraidTypeOfRank 3) x, g.1 = x → (x, 1) ∈ EraseStrandGraphQuotient 2 → D g = 1 := by
    rintro g _ rfl h; rw [hD, map_one]; exact h
  have D1' : ∀ (g : AuxiliaryBraidTypeOfRank 3), D g = 1 → (g.1, 1) ∈ EraseStrandGraphQuotient 2 := by
    intro g h; rw [hD, map_one] at h; exact h
  have hr : ∀ g, β 3 g ∈ AuxiliaryBraidTypeOfRank 3 := fun g => by
    have : β 3 g ∈ Set.range (β 3) := ⟨g, rfl⟩
    rw [hS.rng] at this; exact this
  obtain ⟨B, hB⟩ : ∃ B : AuxiliaryBraidTypeOfRank 3 →ₜ* AuxiliaryBraidTypeOfRank 3, ∀ g, (B g).1 = β 3 g :=
    ⟨⟨(β 3).toMonoidHom.codRestrict _ hr, (β 3).continuous.subtype_mk hr⟩, fun _ => rfl⟩
  have hc : ∀ b, ∃ u, ∀ g, B (normalSubgroupConj _ b g) = u * normalSubgroupConj _ b (B g) * u⁻¹ := fun b => by
    obtain ⟨u, hu, h⟩ := hS.cj 3 b
    refine ⟨⟨u, hu⟩, fun g => Subtype.ext ?_⟩
    rw [hB, h g _ (normalSubgroupConj_val _ b g)]
    show _ = u * (b * (B g).1 * b⁻¹) * u⁻¹
    rw [hB]; group
  have eD : BraidEndomorphismRelation m f B D := by
    obtain ⟨u, hu, h⟩ := hS.forgetAux 2
    obtain ⟨u', hu', h'⟩ := hT
    obtain ⟨w, -, hw⟩ := h3.surjOn ((AuxiliaryBraidTypeOfRank 2).mul_mem hu hu')
    refine ⟨w, fun g => ?_⟩
    have := h g ⟨e3 (D g), h3.mapsTo trivial⟩ ((hD _ _).1 rfl)
    rw [h' (D g) _ rfl] at this
    rw [hD, hB, map_mul, map_mul, map_inv, hw]
    convert this using 2
    group
  have tw : ∀ k ≤ 4, ∀ r : AuxiliaryBraidTypeOfRank 3, r.1 = om (sq 3) k → IsConj (lp r m) (B r) := fun k hk r h => by
    obtain ⟨u, hu, h'⟩ := hS.tw 3 k hk
    refine isConj_iff.2 ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    rw [hB, h' r h, ← a4_lp_val]; rfl
  have kD : ∀ r : AuxiliaryBraidTypeOfRank 3, (r.1 = sq 3 2 ^ 2 ∨ r.1 = om (sq 3) 3) → A4Ker D r := by
    intro r h g hg c
    obtain ⟨k, hk⟩ := hX g.1 r.1 h (D1' g hg) g.2 (c.map (AuxiliaryBraidTypeOfRank 3).subtype)
    exact ⟨k, Subtype.ext ((coe_zp_subgroup _ _ _).trans hk)⟩
  have m1 : fullTwistTwoLetters (sq 3 0) (sq 3 1) ∈ AuxiliaryBraidTypeOfRank 3 := by
    have := ((hK 3).2.2.1 _).2 ((hK 3).2.2.2 3)
    simpa [om, yy, sq, fullTwistTwoLetters] using this
  have t0 : t * sq 3 0 ^ 2 * t⁻¹ = sq 3 2 ^ 2 := by rw [← ta, conj_pow]
  have t2 : t * sq 3 1 ^ 2 * t⁻¹ = sq 3 1 ^ 2 := by rw [← conj_pow, tb]
  have t4 : t * sq 3 2 ^ 2 * t⁻¹ = sq 3 0 ^ 2 := by rw [← tc, conj_pow]
  have t1 : t * fullTwistTwoLetters (sq 3 0) (sq 3 1) * t⁻¹ = fullTwistTwoLetters (sq 3 1) (sq 3 2) := by
    rw [conj_fullTwistTwoLetters, ta, tb, fullTwistTwoLetters_swap hbc]
  have t3 : t * fullTwistTwoLetters (sq 3 1) (sq 3 2) * t⁻¹ = fullTwistTwoLetters (sq 3 0) (sq 3 1) := by
    rw [conj_fullTwistTwoLetters, tc, tb, fullTwistTwoLetters_swap hab]
  have m3 : fullTwistTwoLetters (sq 3 1) (sq 3 2) ∈ AuxiliaryBraidTypeOfRank 3 := t1 ▸ (a4_normal _).conj_mem _ m1 t
  have bc : sq 3 1 * sq 3 2 * sq 3 1 ^ 2 * (sq 3 1 * sq 3 2)⁻¹ = sq 3 2 ^ 2 := by
    rw [← conj_pow, hbc, mul_assoc (sq 3 2), mul_inv_cancel_right]
  have ab : sq 3 0 * sq 3 1 * sq 3 0 ^ 2 * (sq 3 0 * sq 3 1)⁻¹ = sq 3 1 ^ 2 := by
    rw [← conj_pow, hab, mul_assoc (sq 3 1), mul_inv_cancel_right]
  have j0 := tw 2 (by norm_num) ⟨_, a4_sq_mem _ 0⟩ (a4_om' _).symm
  have j1 := tw 3 (by norm_num) ⟨_, m1⟩ (om_three_eq_fullTwistTwoLetters _).symm
  have k1 := kD ⟨_, m1⟩ (Or.inr (om_three_eq_fullTwistTwoLetters _).symm)
  have k4 := kD ⟨_, a4_sq_mem _ 2⟩ (Or.inl rfl)
  have key := a4_asm hC hf B ⟨_, a4_sq_mem _ 0⟩ ⟨_, m1⟩ ⟨_, a4_sq_mem _ 1⟩ ⟨_, m3⟩
    ⟨_, a4_sq_mem _ 2⟩ D (D.comp (normalSubgroupConj _ t)) (D.comp (normalSubgroupConj _ (sq 3 2)))
    (Subtype.ext ((commute_left_fullTwistTwoLetters hab).pow_left 2).eq)
    (Subtype.ext ((commute_right_fullTwistTwoLetters hab).pow_left 2).symm.eq)
    (Subtype.ext ((commute_left_fullTwistTwoLetters hbc).pow_left 2).eq)
    (Subtype.ext ((commute_right_fullTwistTwoLetters hbc).pow_left 2).symm.eq)
    (Subtype.ext (hac.pow_pow 2 2).symm.eq)
    j0 j1 (isConj_lp_of_conj hc _ ab j0) (isConj_lp_of_conj hc t t1 j1) (isConj_lp_of_conj hc t t0 j0)
    ⟨Dx _ _ rfl v0, D1 _ _ rfl v1, Dy _ _ rfl v2, Dy _ _ rfl v3, D1 _ _ rfl sc⟩
    ⟨D1 _ _ t0 sc, Dy _ _ t1 v3, Dy _ _ t2 v2, D1 _ _ t3 v1, Dx _ _ t4 v0⟩
    ⟨Dx _ _ (hac.symm.pow_right 2).mul_inv_cancel v0, Dx _ _ rfl v4, D1 _ _ rfl v5,
      Dy _ _ (commute_right_fullTwistTwoLetters hbc).mul_inv_cancel v3,
      D1 _ _ ((Commute.refl _).pow_right 2).mul_inv_cancel sc⟩
    eD (braidEndomorphismRelation_comp_conj hc eD _) (braidEndomorphismRelation_comp_conj hc eD _)
    (kernelCondition_of_conj t t0 (fun _ h => h) k4) k1
    (kernelCondition_of_conj _ bc (fun g h => by
      have h1 := D1' _ h
      have := (EraseStrandGraphQuotient 2).mul_mem ((EraseStrandGraphQuotient 2).mul_mem sb' h1) ((EraseStrandGraphQuotient 2).inv_mem sb')
      simp only [Prod.inv_mk, Prod.mk_mul_mk, mul_one, mul_inv_cancel] at this
      refine D1 _ _ ?_ this
      rw [normalSubgroupConj_val]
      show _ = sq 3 1 * (sq 3 2 * g.1 * (sq 3 2)⁻¹) * (sq 3 1)⁻¹
      group) k4)
    (kernelCondition_of_conj t t3 (fun _ h => h) k1) k4
  have := congrArg Subtype.val key
  simp only [Subgroup.coe_mul, a4_ev_val, Subgroup.coe_one] at this
  simp only [IharaCondition, om_three_eq_fullTwistTwoLetters]
  exact this

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
