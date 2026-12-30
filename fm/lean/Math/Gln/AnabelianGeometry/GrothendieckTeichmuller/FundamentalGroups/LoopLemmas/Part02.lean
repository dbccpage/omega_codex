import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part03
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
theorem A1_holds : A1 := by
  intro G J iJ P Th Γ y j0 ys W N hB hs hN
  obtain ⟨θ, hθ, hval⟩ := A1w G J P Th Γ y j0 ys W N hB hs hN
  refine ⟨θ, hθ, ?_, hval⟩
  intro g hg
  have hmem : ∀ u ∈ Th ⊓ P, g * u * g⁻¹ ∈ Th ⊓ P := fun u hu =>
    ⟨Th.mul_mem (Th.mul_mem hg hu.1) (Th.inv_mem hg), hB.norm g (hB.TΓ hg) u hu.2⟩
  have hf : IsContinuousHomOn₂ (Th ⊓ P) (fun u => θ (g * u * g⁻¹)) := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      simp only [this]
      exact hθ.1 _ (hmem a ha) _ (hmem b hb)
    · let φ : (Th ⊓ P : Subgroup G) → (Th ⊓ P : Subgroup G) := fun u => ⟨g * u * g⁻¹, hmem u u.2⟩
      have hφ : Continuous φ := by
        apply Continuous.subtype_mk
        exact (continuous_const.mul continuous_subtype_val).mul continuous_const
      exact hθ.2.preimage hφ
  have key := hm_eqOn_cl_of_eqOn hB.gen hf hθ (fun z hz => by
    obtain ⟨j, hj⟩ := hz
    have hj' := hB.subgroupGeneratorCondition_conj hj hg
    show θ (g * z * g⁻¹) = θ z
    rw [hval j _ hj', hval j z hj]
    have hgK : g ∈ Th ⊔ (P ⊓ W.toSubgroup) := Subgroup.mem_sup_left hg
    have : IsConjugateIn (Th ⊔ (P ⊓ W.toSubgroup)) (g * z * g⁻¹) ys ↔ IsConjugateIn (Th ⊔ (P ⊓ W.toSubgroup)) z ys := by
      constructor
      · rintro ⟨k, hk, hk'⟩
        refine ⟨g⁻¹ * k, Subgroup.mul_mem _ (Subgroup.inv_mem _ hgK) hk, ?_⟩
        have : z = g⁻¹ * (g * z * g⁻¹) * g := by group
        rw [this, hk']; group
      · rintro ⟨k, hk, hk'⟩
        exact ⟨g * k, Subgroup.mul_mem _ hgK hk, by rw [hk']; group⟩
    simp only [this])
  exact key
end PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
