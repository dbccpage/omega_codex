import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem isAbelianSimpleQuotient_inf_ker {G H : Type} [Group G] [Group H] (Γ B U : Subgroup G) [hB : B.Normal] (le : B ≤ Γ) (ψ : Γ →* H)
    (sj : Function.Surjective ψ) (hU : ∀ g : Γ, g.1 ∈ U ↔ ψ g = 1) (hH : IsSimpleGroup H ∨ ∀ a b : H, a * b = b * a) :
    IsAbelianSimpleQuotient B (B ⊓ U) := by
  refine ⟨inf_le_left, fun b hb u hu => ⟨B.mul_mem (B.mul_mem hb hu.1) (B.inv_mem hb), ?_⟩, ?_⟩
  · refine (hU (⟨b, le hb⟩ * ⟨u, le hu.1⟩ * ⟨b, le hb⟩⁻¹)).2 ?_
    rw [map_mul, map_mul, (hU ⟨u, le hu.1⟩).1 hu.2, mul_one, map_inv, mul_inv_cancel]
  rcases hH with hs | hc
  · right
    intro W h1 h2 h3
    have nB : ((B.subgroupOf Γ).map ψ).Normal := Subgroup.Normal.map inferInstance ψ sj
    have bot : ∀ V : Subgroup G, V ≤ B → (V.subgroupOf Γ).map ψ = ⊥ → V ≤ B ⊓ U := fun V hV e v hv =>
      ⟨hV hv, (hU ⟨v, le (hV hv)⟩).2 (Subgroup.mem_bot.1 (e ▸ Subgroup.mem_map_of_mem ψ (show (⟨v, le (hV hv)⟩ : Γ) ∈ V.subgroupOf Γ from hv)))⟩
    rcases hs.eq_bot_or_eq_top_of_normal _ nB with e | e
    · exact .inr (le_antisymm h2 ((bot B le_rfl e).trans h1))
    · have nW : ((W.subgroupOf Γ).map ψ).Normal := by
        constructor
        rintro _ ⟨w, hw, rfl⟩ h
        obtain ⟨b, hb, rfl⟩ : h ∈ (B.subgroupOf Γ).map ψ := e ▸ Subgroup.mem_top h
        exact ⟨b * w * b⁻¹, h3 b.1 hb w.1 hw, by rw [map_mul, map_mul, map_inv]⟩
      rcases hs.eq_bot_or_eq_top_of_normal _ nW with e' | e'
      · exact .inl (le_antisymm (bot W h2 e') h1)
      · refine .inr (le_antisymm h2 fun b hb => ?_)
        obtain ⟨w, hw, hw'⟩ : ψ ⟨b, le hb⟩ ∈ (W.subgroupOf Γ).map ψ := e' ▸ Subgroup.mem_top _
        have hw0 : w.1 ∈ W := hw
        have m : b * w.1⁻¹ ∈ B ⊓ U := ⟨B.mul_mem hb (B.inv_mem (h2 hw0)), (hU (⟨b, le hb⟩ * w⁻¹)).2 (by
          rw [map_mul, map_inv, hw', mul_inv_cancel])⟩
        have := W.mul_mem (h1 m) hw0
        rwa [inv_mul_cancel_right] at this
  · left
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [commutatorElement_def]
    refine ⟨B.mul_mem (B.mul_mem (B.mul_mem ha hb) (B.inv_mem ha)) (B.inv_mem hb), ?_⟩
    refine (hU (⟨a, le ha⟩ * ⟨b, le hb⟩ * ⟨a, le ha⟩⁻¹ * ⟨b, le hb⟩⁻¹)).2 ?_
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hc (ψ ⟨a, le ha⟩), mul_inv_cancel_right, mul_inv_cancel]

theorem generalized_derived_fixes_compositum : HilbertianFields.GeneralizedDerivedFixesCompositum := by
  intro K E _ _ _ _ F B _ cl le g hg
  have gB : g ∈ B := by
    refine Subgroup.mem_sInf.1 hg B ⟨cl, le_rfl, fun b hb u hu => B.mul_mem (B.mul_mem hb hu) (B.inv_mem hb), .inr ?_⟩
    exact fun W h1 h2 _ => .inl (le_antisymm h2 h1)
  have key : sSup {L : IntermediateField F E | IsGalois F L ∧ (IsSimpleGroup Gal(L/F) ∨ IsMulCommutative Gal(L/F))} ≤
      IntermediateField.fixedField (Subgroup.zpowers (IntermediateField.fixingSubgroupEquiv F ⟨g, le gB⟩)) := by
    refine sSup_le ?_
    rintro L ⟨hL, hs⟩
    rw [IntermediateField.le_iff_le, Subgroup.zpowers_le, IntermediateField.mem_fixingSubgroup_iff]
    have hU : ∀ h : F.fixingSubgroup, h.1 ∈ (L.restrictScalars K).fixingSubgroup ↔
        ((AlgEquiv.restrictNormalHom (F := F) (K₁ := E) L).comp (IntermediateField.fixingSubgroupEquiv F).toMonoidHom) h = 1 := by
      intro h
      rw [MonoidHom.comp_apply, ← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
        IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
      exact Iff.rfl
    have nice := isAbelianSimpleQuotient_inf_ker F.fixingSubgroup B (L.restrictScalars K).fixingSubgroup le _
      ((AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) E).comp (IntermediateField.fixingSubgroupEquiv F).surjective) hU
      (hs.imp id fun c a b => c.is_comm.comm a b)
    have m := Subgroup.mem_sInf.1 hg _ ⟨cl.inter (InfiniteGalois.fixingSubgroup_isClosed (L.restrictScalars K)), nice⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 m.2
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact key hx ⟨_, Subgroup.mem_zpowers _⟩

end HilbertianFields.HilbertianProofs
