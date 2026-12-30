import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.LayerData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerIsomorphism.Gluing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerIsomorphism.ConstantsIntegrallyClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerIsomorphism.NonConstant
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.EqualValuations
import Gln.AnabelianGeometry.Foundations.FieldTheory.FieldMapGluing.ConstantRatio

noncomputable section

namespace PadicSections
namespace G

open B

def LayerElementHasOrder : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → ∀ W : fullTowerPlace k L A l,
      W.1.comap (fixedLayer H).val.toRingHom ≠ ⊤ → ∀ f : fixedLayer H, f ≠ 0 →
        ∃ m : ℤ, HasOrderAtValuationSubring (W.1.comap (fixedLayer H).val.toRingHom) f m

set_option maxHeartbeats 1000000 in
theorem layerMapsTowerCompatible_of (hO : LayerElementHasOrder) : LayerMapsTowerCompatible := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al be th hS hb hP hE H₁ H₂ h₁ h₂ n₁ n₂ hle x y hxy
  obtain ⟨hP1, hP2, hP3⟩ := hP
  obtain ⟨hp, hl, hlp, -, hs', -, -⟩ := hS
  have hk' : IsAlgClosed k' := hs'.1
  have hF' : IsFunField k' L' := hs'.2.2.1
  have hO' := partnerSubgroup_isOpen al H₂ h₂
  have hanti : ∀ a : maximalProLExtension k L A l, a ∈ fixedLayer H₂ → a ∈ fixedLayer H₁ := fun a ha =>
    fixedLayer_anti hle ha
  have hanti' : ∀ a : maximalProLExtension k' L' A' l, a ∈ fixedLayer (partnerSubgroup₂ al H₂) → a ∈ fixedLayer (partnerSubgroup₂ al H₁) :=
    fun a ha => fixedLayer_anti (Subgroup.map_mono hle) ha
  have hpart : ∀ g' ∈ partnerSubgroup₂ al H₂, ∃ g ∈ H₂, al g = g' := by
    intro g' hg₁
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hg₁
    exact ⟨g, hg, rfl⟩
  let T₁ := th H₁ h₁ n₁
  let T₂ := th H₂ h₂ n₂
  let inc : fixedLayer H₂ →+* fixedLayer H₁ :=
    { toFun := fun a => ⟨a, hanti a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ₁ : fixedLayer H₂ →+* maximalProLExtension k' L' A' l := T₁.comp inc
  let φ₂ : fixedLayer H₂ →+* maximalProLExtension k' L' A' l := T₂
  have hm₁ : ∀ a, φ₁ a ∈ fixedLayer (partnerSubgroup₂ al H₂) := by
    intro a
    rw [IntermediateField.mem_fixedField_iff]
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := hpart g' hg'
    have ha : g (a : maximalProLExtension k L A l) = a :=
      (IntermediateField.mem_fixedField_iff _ _).1 a.2 g hg
    exact hE g H₁ h₁ n₁ (inc a) (inc a) ha.symm
  have hm₂ : ∀ a, φ₂ a ∈ fixedLayer (partnerSubgroup₂ al H₂) := fun a => hP1 H₂ h₂ n₂ a
  let ψ₁ : fixedLayer H₂ →+* fixedLayer (partnerSubgroup₂ al H₂) := φ₁.codRestrict _ hm₁
  let ψ₂ : fixedLayer H₂ →+* fixedLayer (partnerSubgroup₂ al H₂) := φ₂.codRestrict _ hm₂
  have hs₂ : Function.Surjective ψ₂ := by
    intro y'
    obtain ⟨a, ha⟩ := hP2 H₂ h₂ n₂ _ y'.2
    exact ⟨a, Subtype.ext ha⟩
  have hs₁ : Function.Surjective ψ₁ := by
    intro y'
    obtain ⟨a₁, ha₁⟩ := hP2 H₁ h₁ n₁ _ (hanti' _ y'.2)
    have hfix : (a₁ : maximalProLExtension k L A l) ∈ fixedLayer H₂ := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      let b : fixedLayer H₁ := ⟨g a₁, apply_mem_fixedLayer_of_normal H₁ n₁ g a₁ a₁.2⟩
      have e1 := hE g H₁ h₁ n₁ a₁ b rfl
      have e2 : al g (y' : maximalProLExtension k' L' A' l) = y' :=
        (IntermediateField.mem_fixedField_iff _ _).1 y'.2 (al g) (Subgroup.mem_map_of_mem _ hg)
      have e3 : T₁ b = T₁ a₁ := by
        rw [← e1, show T₁ a₁ = y' from ha₁, e2]
      have e4 : b = a₁ := T₁.injective e3
      exact congrArg Subtype.val e4
    refine ⟨⟨a₁, hfix⟩, Subtype.ext ?_⟩
    show T₁ (inc ⟨a₁, hfix⟩) = y'
    have : inc ⟨a₁, hfix⟩ = a₁ := rfl
    rw [this]; exact ha₁
  have hlev : ∀ (W : fullTowerPlace k' L' A' l) a,
      ψ₁ a ∈ W.1.comap (fixedLayer (partnerSubgroup₂ al H₂)).val.toRingHom ↔
        ψ₂ a ∈ W.1.comap (fixedLayer (partnerSubgroup₂ al H₂)).val.toRingHom := by
    intro W a
    show φ₁ a ∈ W.1 ↔ φ₂ a ∈ W.1
    have hW : W = be (be.symm W) := (be.apply_symm_apply W).symm
    rw [hW]
    exact (hP3 H₁ h₁ n₁ _ (inc a)).symm.trans (hP3 H₂ h₂ n₂ _ a)
  have hconst : ∀ a : fixedLayer H₂, a ≠ 0 → ∃ c : k', φ₁ a / φ₂ a = proLTowerConstant k' L' A' l c := by
    intro a ha
    apply memAllPlacesConstant_holds k' L' A' l hk'
    intro W
    have hr := gLEquivA_ratio (W.1.comap (fixedLayer (partnerSubgroup₂ al H₂)).val.toRingHom) ψ₁ ψ₂ hs₁ hs₂
      (hlev W) (hO p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H₂) hO' W) a ha
    have e : ((fixedLayer (partnerSubgroup₂ al H₂)).val.toRingHom (ψ₁ a / ψ₂ a)) = φ₁ a / φ₂ a := by
      rw [map_div₀]; rfl
    rw [← e]; exact hr
  let kc := towerConstants₂ k' L' A' l
  have heq : φ₁ = φ₂ := by
    apply endSame_eq kc
    · obtain ⟨y', hy', hnc⟩ := layerHasNonConstant_holds k' L' A' l hF' (partnerSubgroup₂ al H₂)
      obtain ⟨a, ha⟩ := hs₂ ⟨y', hy'⟩
      refine ⟨a, fun h => ?_⟩
      have e : φ₂ a = y' := congrArg Subtype.val ha
      rw [e, mem_towerConstants_iff] at h
      obtain ⟨c, hc⟩ := h
      exact hnc c hc
    · intro h
      by_cases h0 : h = 0
      · exact ⟨0, kc.zero_mem, by rw [h0, map_zero, map_zero, zero_mul]⟩
      · obtain ⟨c, hc⟩ := hconst h h0
        refine ⟨φ₁ h / φ₂ h, ?_, ?_⟩
        · rw [hc]; exact const_mem_towerConstants c
        · rw [div_mul_cancel₀ _ ((map_ne_zero φ₂).2 h0)]
  have e := congrArg (fun φ : fixedLayer H₂ →+* maximalProLExtension k' L' A' l => φ x) heq
  have hy : inc x = y := Subtype.ext hxy
  simp only [φ₁, φ₂, RingHom.comp_apply, hy] at e
  exact e

end G
end PadicSections

end
