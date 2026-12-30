import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup
theorem wt_fin {p : ℕ} [hp : Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Finite E] (P : Subgroup E) (h : ProPResidual₃ p P = ⊥) : IsPGroup p P := by
  intro y
  refine ⟨Nat.card P, Subtype.ext ?_⟩
  have : ((y ^ p ^ Nat.card P : P) : E) ∈ ProPResidual₃ p P := by
    refine ⟨y ^ p ^ Nat.card P, mem_sInf.2 ?_, rfl⟩
    rintro U ⟨hn, -, e, he⟩
    have h1 : p ^ e ≤ Nat.card P := he ▸ Nat.le_of_dvd Nat.card_pos U.index_dvd_card
    have h2 : e ≤ Nat.card P := (Nat.lt_pow_self hp.out.one_lt).le.trans h1
    obtain ⟨k, hk⟩ := pow_dvd_pow p h2
    rw [hk, pow_mul, ← he]
    exact U.pow_mem (U.pow_index_mem y) k
  rw [h] at this
  exact mem_bot.1 this

theorem wt_of (bu : BU) (_ : OpenSubgroupGeneration) (hl : HallAutomorphismTheorem) : TrivialOnFrattiniQuotient := by
  intro p _ E _ _ _ Q H hQ hc hf hk x hx
  rw [mem_centralizer_iff]
  intro u hu
  by_contra hne
  have h1 : (1 : E) ∈ ({x * u * x⁻¹ * u⁻¹}ᶜ : Set E) := fun h => hne (by
    have h' : 1 = x * u * x⁻¹ * u⁻¹ := h
    calc u * x = 1 * (u * x) := (one_mul _).symm
      _ = x * u := by rw [h']; group)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton h1
  refine hV (a := x * u * x⁻¹ * u⁻¹) ?_ rfl
  have : DiscreteTopology (E ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
  have : Finite (E ⧸ V.toSubgroup) := finite_of_compact_of_discrete
  let r : E →* E ⧸ V.toSubgroup := QuotientGroup.mk' _
  have hr : Continuous r := QuotientGroup.continuous_mk
  have hP : IsPGroup p (Q.map r) := wt_fin _ (by
    rw [← ((bu p E Q hc).2.2.2.2.2.2 _ r hr).1, hf.1, Subgroup.map_bot])
  have : (Q.map r).Normal := hQ.map r (QuotientGroup.mk'_surjective _)
  let φ : H →* MulAut (Q.map r) := (MulAut.conjNormal.comp r).comp H.subtype
  have hH : IsPGroup p φ.range := hl p _ _ hP (by
    rintro _ ⟨h, rfl⟩ f ⟨_, v, hv, rfl⟩
    obtain ⟨c, hc1, hc2⟩ := hk h h.2 v hv
    have hl : IsLocallyConstant (f.comp (r.subgroupMap Q)) := by
      refine IsLocallyConstant.comp (f := r.subgroupMap Q) ?_ f
      exact (IsLocallyConstant.iff_continuous _).2 ((hr.comp continuous_subtype_val).subtype_mk _)
    have h2 : f (r.subgroupMap Q c) = 1 := mem_iInf.1 hc1 ⟨_, hl⟩
    have h3 : φ h ⟨r v, v, hv, rfl⟩ = r.subgroupMap Q c * ⟨r v, v, hv, rfl⟩ := by
      refine Subtype.ext ?_
      change r h * r v * (r h)⁻¹ = r (Q.subtype c) * r v
      rw [hc2]; simp only [map_mul, map_inv]; group
    rw [h3, map_mul, h2, one_mul])
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : y ∈ φ.ker := mem_sInf.1 hy _ ⟨inferInstance, by
    refine isOpen_mono (H₁ := V.toSubgroup.subgroupOf H) (fun z hz => ?_) (V.isOpen.preimage continuous_subtype_val)
    have : r z = 1 := (QuotientGroup.eq_one_iff _).2 hz
    change MulAut.conjNormal (r z) = 1
    rw [this, map_one], by
    rw [index_ker]
    exact IsPGroup.iff_card.1 hH⟩
  have h4 : r y * r u * (r y)⁻¹ = r u := congrArg (fun a : MulAut (Q.map r) => (a ⟨r u, u, hu, rfl⟩).1) hy'
  refine (QuotientGroup.eq_one_iff (N := V.toSubgroup) _).1 ?_
  change r _ = 1
  simp only [map_mul, map_inv]
  change r y * r u * (r y)⁻¹ * _ = 1
  rw [h4, mul_inv_cancel]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
