import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem generalizedDerivedSubgroupNormal_of_comap (h1 : HilbertianFields.AbelianSimpleQuotientComap) : HilbertianFields.GeneralizedDerivedSubgroupNormal := by
  have rf : ∀ (G : Type) [Group G] (B : Subgroup G), IsAbelianSimpleQuotient B B := fun G _ B =>
    ⟨le_rfl, fun b hb u hu => mul_mem (mul_mem hb hu) (inv_mem hb), Or.inr fun W h h' _ => Or.inl (le_antisymm h' h)⟩
  have cj : ∀ (G : Type) [Group G] (B U : Subgroup G) (g : G), B.Normal → IsAbelianSimpleQuotient B U →
      IsAbelianSimpleQuotient B (B ⊓ U.comap (MulAut.conj g).toMonoidHom) := by
    intro G _ B U g hB hU
    have e : B.map (MulAut.conj g).toMonoidHom = B := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact hB.conj_mem x hx g
      · intro x hx
        refine ⟨g⁻¹ * x * g⁻¹⁻¹, hB.conj_mem x hx g⁻¹, ?_⟩
        show g * (g⁻¹ * x * g⁻¹⁻¹) * g⁻¹ = x
        group
    exact h1 G G _ B B U e.le (by rw [e]; exact (rf G B).2.1) hU
  refine ⟨fun G _ B => ⟨sInf_le (rf G B), fun hB => ⟨fun x hx g => Subgroup.mem_sInf.2 fun U hU =>
      (Subgroup.mem_sInf.1 hx _ (cj G B U g hB hU)).2⟩⟩,
    fun G _ _ _ B hc => ⟨sInf_le ⟨hc, rf G B⟩, ?_, fun hB => ⟨fun x hx g => Subgroup.mem_sInf.2 fun U hU =>
      (Subgroup.mem_sInf.1 hx _ ⟨?_, cj G B U g hB hU.2⟩).2⟩⟩⟩
  · rw [closedGeneralizedDerivedSubgroup, Subgroup.coe_sInf]
    exact isClosed_biInter fun U hU => hU.1
  · exact hc.inter (hU.1.preimage (show Continuous fun x : G => g * x * g⁻¹ from (continuous_const.mul continuous_id).mul continuous_const))

end HilbertianFields.HilbertianProofs
