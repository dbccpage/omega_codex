import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem generalizedDerivedSeriesLeKernel_of_comap (hN : HilbertianFields.AbelianSimpleQuotientComap) (hD : HilbertianFields.GeneralizedDerivedSubgroupNormal) : HilbertianFields.GeneralizedDerivedSeriesLeKernel := by
  intro G H _ _ _ _ φ n ho hl
  have key : ∀ m : ℕ, IsClosed ((closedGeneralizedDerivedSubgroup^[m] (⊤ : Subgroup G) : Subgroup G) : Set G) ∧ (closedGeneralizedDerivedSubgroup^[m] (⊤ : Subgroup G)).Normal ∧
      (closedGeneralizedDerivedSubgroup^[m] (⊤ : Subgroup G)).map φ.rangeRestrict ≤ generalizedDerivedSubgroup^[m] (⊤ : Subgroup φ.range) := by
    intro m
    induction m with
    | zero => exact ⟨isClosed_univ, Subgroup.normal_top, le_top⟩
    | succ m ih =>
      obtain ⟨c, nm, le⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨-, c', nm'⟩ := hD.2 G _ c
      refine ⟨c', nm' nm, le_sInf fun U hU => Subgroup.map_le_iff_le_comap.2 ?_⟩
      have n2 := nm.map φ.rangeRestrict φ.rangeRestrict_surjective
      have ni := hN G φ.range φ.rangeRestrict _ _ U le (fun b _ u hu => n2.conj_mem u hu b) hU
      have op : IsOpen ((U.comap φ.rangeRestrict : Subgroup G) : Set G) :=
        Subgroup.isOpen_mono (H₁ := φ.ker) (fun x hx => by
          rw [← MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hx
          rw [Subgroup.mem_comap, hx]
          exact one_mem _) ho
      refine le_trans (sInf_le ⟨?_, ni⟩) inf_le_right
      rw [Subgroup.coe_inf]
      exact c.inter (Subgroup.isClosed_of_isOpen _ op)
  have h := (key n).2.2
  rw [show generalizedDerivedSubgroup^[n] (⊤ : Subgroup φ.range) = ⊥ from hl, le_bot_iff, Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict] at h
  exact h

end HilbertianFields.HilbertianProofs
