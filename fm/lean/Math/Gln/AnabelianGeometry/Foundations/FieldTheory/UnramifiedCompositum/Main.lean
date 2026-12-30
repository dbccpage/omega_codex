import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.UnramifiedCompositum.CoordinateChange

noncomputable section

namespace PadicSections
namespace G

open IntermediateFieldPreimage TameExtensionGenerators TameExtensionGeneratorMap TameExtensionRoots TameExtensionTransfer

theorem tame_extension_coordinate_change_holds : PadicSections.G.MobiusCoordinateExtensionNormal := by
  intro p _ F₁ _ hF₁ c₁ _ φ hφ a₀ b₀ c₀ d₀ hdet hz
  classical
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  haveI : CharP F₁ p := RingHom.charP F₁.subtype Subtype.val_injective p
  haveI : CharP (HE.Cl (RatFunc F₁)) p :=
    charP_of_injective_algebraMap (algebraMap F₁ (HE.Cl (RatFunc F₁))).injective p
  have hφc : ∀ x : F₁, φ.symm (x : HE.Cl (RatFunc (ZMod p))) = algebraMap F₁ _ x := fun x => by
    rw [RingEquiv.symm_apply_eq, hφ]
  have hkS0 : ∀ x : F₁, (x : HE.Cl (RatFunc (ZMod p))) ∈ HE.kz (F := ZMod p) p :=
    fun x => constantSet_le_constantExtension p (hF₁ x x.2)
  have hm0 : φ (HE.ratFuncVariableInClosure (F := F₁)) ≠ 0 := (map_ne_zero φ).2 chosenElement_ne
  have h1 : ∀ r : RatFunc F₁, φ (algebraMap (RatFunc F₁) _ r) ∈ HE.kz (F := ZMod p) p := by
    have hc : ∀ k : F₁, ((φ.toRingHom).comp (algebraMap (RatFunc F₁) (HE.Cl (RatFunc F₁))))
        (algebraMap F₁ (RatFunc F₁) k) ∈ HE.kz (F := ZMod p) p := fun k => by
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hφ]; exact hkS0 k
    let S1 := pull (K := F₁) ((φ.toRingHom).comp (algebraMap (RatFunc F₁) (HE.Cl (RatFunc F₁))))
      (HE.kz (F := ZMod p) p) hc
    have hX : (RatFunc.X : RatFunc F₁) ∈ S1 := by
      show φ (HE.ratFuncVariableInClosure (F := F₁)) ∈ HE.kz (F := ZMod p) p
      rw [hz]
      exact div_mem (add_mem (mul_mem (hkS0 a₀) (chosenElement_mem₂ p)) (hkS0 b₀))
        (add_mem (mul_mem (hkS0 c₀) (chosenElement_mem₂ p)) (hkS0 d₀))
    have hle : (⊤ : IntermediateField F₁ (RatFunc F₁)) ≤ S1 := by
      rw [← RatFunc.adjoin_X]
      exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hX)
    exact fun r => hle (IntermediateField.mem_top (x := r))
  have h2 : ∀ r : RatFunc (ZMod p), φ.symm (algebraMap (RatFunc (ZMod p)) _ r) ∈ HE.kz (F := F₁) p := by
    have hc : ∀ k : ZMod p, ((φ.symm.toRingHom).comp
        (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))))
        (algebraMap (ZMod p) (RatFunc (ZMod p)) k) ∈ HE.kz (F := F₁) p := fun k => by
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
      apply constantSet_le_constantExtension p
      rw [← kSet_map p φ]
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
      exact ⟨1, le_refl _, by rw [pow_one, ← map_pow, ZMod.pow_card]⟩
    let S2 := pull (K := ZMod p) ((φ.symm.toRingHom).comp
      (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))))) (HE.kz (F := F₁) p) hc
    have hX : (RatFunc.X : RatFunc (ZMod p)) ∈ S2 := by
      show φ.symm (HE.ratFuncVariableInClosure (F := ZMod p)) ∈ HE.kz (F := F₁) p
      set m := φ (HE.ratFuncVariableInClosure (F := F₁)) with hmdef
      have hden : ((c₀ : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure (F := ZMod p) +
          (d₀ : HE.Cl (RatFunc (ZMod p)))) ≠ 0 := by
        intro h; apply hm0; rw [hz, h, div_zero]
      have hmul : m * ((c₀ : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure (F := ZMod p) + d₀) =
          a₀ * HE.ratFuncVariableInClosure (F := ZMod p) + b₀ := by
        rw [hz, div_mul_cancel₀ _ hden]
      have hden2 : ((a₀ : HE.Cl (RatFunc (ZMod p))) - c₀ * m) ≠ 0 := by
        intro h
        have e1 : (a₀ : HE.Cl (RatFunc (ZMod p))) = c₀ * m := sub_eq_zero.1 h
        have e2 : (b₀ : HE.Cl (RatFunc (ZMod p))) = d₀ * m := by
          linear_combination (-1 : HE.Cl (RatFunc (ZMod p))) * hmul - HE.ratFuncVariableInClosure (F := ZMod p) * h
        apply hdet; apply Subtype.ext
        push_cast
        rw [e1, e2]; ring
      have hXe : HE.ratFuncVariableInClosure (F := ZMod p) =
          ((d₀ : HE.Cl (RatFunc (ZMod p))) * m - b₀) / (a₀ - c₀ * m) := by
        rw [eq_div_iff hden2]; linear_combination (-1 : HE.Cl (RatFunc (ZMod p))) * hmul
      rw [hXe]
      simp only [map_div₀, map_sub, map_mul, hφc, hmdef, RingEquiv.symm_apply_apply]
      exact div_mem (sub_mem (mul_mem (const_mem p d₀) (chosenElement_mem₂ p)) (const_mem p b₀))
        (sub_mem (const_mem p a₀) (mul_mem (const_mem p c₀) (chosenElement_mem₂ p)))
    have hle : (⊤ : IntermediateField (ZMod p) (RatFunc (ZMod p))) ≤ S2 := by
      rw [← RatFunc.adjoin_X]
      exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hX)
    exact fun r => hle (IntermediateField.mem_top (x := r))
  have hk : ∀ x, φ x ∈ HE.kz (F := ZMod p) p ↔ x ∈ HE.kz (F := F₁) p := fun x =>
    ⟨fun h => by simpa using kz_transfer_ringEquiv p φ.symm h2 _ h, fun h => kz_transfer_ringEquiv p φ h1 x h⟩
  have hk' : ∀ x, φ.symm x ∈ HE.kz (F := F₁) p ↔ x ∈ HE.kz (F := ZMod p) p := fun x => by
    rw [← hk, RingEquiv.apply_symm_apply]
  have ne1 : (HE.ratFuncVariableInClosure (F := F₁)) - 1 ≠ 0 :=
    sub_ne_zero.2 (by simpa using zz_ne_constant (F := F₁) 1)
  have nec : (HE.ratFuncVariableInClosure (F := F₁)) - algebraMap F₁ _ c₁ ≠ 0 := sub_ne_zero.2 (zz_ne_constant c₁)
  have hkσ : ∀ σ : HE.GK (RatFunc F₁), ∀ x, σ.toRingEquiv x ∈ HE.kz (F := F₁) p ↔
      x ∈ HE.kz (F := F₁) p := by
    intro σ x
    have hr : ∀ (τ : HE.GK (RatFunc F₁)) (r : RatFunc F₁),
        τ.toRingEquiv (algebraMap (RatFunc F₁) _ r) ∈ HE.kz (F := F₁) p := fun τ r => by
      rw [AlgEquiv.coe_ringEquiv, τ.commutes]; exact IntermediateField.algebraMap_mem _ _
    refine ⟨fun h => ?_, fun h => kz_transfer_ringEquiv p σ.toRingEquiv (hr σ) x h⟩
    have := kz_transfer_ringEquiv p σ.symm.toRingEquiv (hr σ.symm) _ h
    simpa using this
  have hPσ : ∀ σ : HE.GK (RatFunc F₁), ∀ w' : ValuationSubring (HE.Cl (RatFunc F₁)), w' ≠ ⊤ →
      HE.OffFour c₁ w' → HE.OffFour c₁ (w'.comap σ.toRingEquiv.toRingHom) := by
    intro σ w' _ h
    have hσz : σ (HE.ratFuncVariableInClosure (F := F₁)) = HE.ratFuncVariableInClosure := σ.commutes _
    have hσc : σ (algebraMap F₁ (HE.Cl (RatFunc F₁)) c₁) = algebraMap F₁ _ c₁ := by
      rw [IsScalarTower.algebraMap_apply F₁ (RatFunc F₁), σ.commutes]
    rw [offFour_iff] at h ⊢
    simp only [mem_comap_equiv, AlgEquiv.coe_ringEquiv, map_inv₀, map_sub, map_one, hσz, hσc]
    exact h
  set m := φ (HE.ratFuncVariableInClosure (F := F₁)) with hmdef
  let T : Finset (HE.Cl (RatFunc (ZMod p))) := {m, m - 1, m - (c₁ : HE.Cl (RatFunc (ZMod p))), m⁻¹}
  have em1 : φ (HE.ratFuncVariableInClosure - 1) = m - 1 := by rw [map_sub, map_one]
  have emc : φ (HE.ratFuncVariableInClosure - algebraMap F₁ _ c₁) = m - (c₁ : HE.Cl (RatFunc (ZMod p))) := by
    rw [map_sub, hφ]
  have emi : φ (HE.ratFuncVariableInClosure (F := F₁))⁻¹ = m⁻¹ := map_inv₀ φ _
  have e0 : φ.symm m = HE.ratFuncVariableInClosure := φ.symm_apply_apply _
  refine ⟨?_, ⟨T, ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩, ?_⟩
  · rw [IntermediateField.normal_iff_forall_map_le']
    intro σ x hx
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
    have := gen_map p (HE.OffFour c₁) (HE.OffFour c₁) σ.toRingEquiv (hkσ σ) (hPσ σ) y hy
    simpa [MV_eq_gen] using this
  · intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨hm0, (hk _).2 (chosenElement_mem₂ p)⟩
    · rw [← em1]; exact ⟨(map_ne_zero φ).2 ne1, (hk _).2 (sub_mem (chosenElement_mem₂ p) (one_mem _))⟩
    · rw [← emc]
      exact ⟨(map_ne_zero φ).2 nec, (hk _).2 (sub_mem (chosenElement_mem₂ p) (const_mem p c₁))⟩
    · rw [← emi]
      exact ⟨(map_ne_zero φ).2 (inv_ne_zero chosenElement_ne), (hk _).2 (inv_mem (chosenElement_mem₂ p))⟩
  · refine gen_map p (HE.OffFour c₁) _ φ hk ?_ y hy
    intro w' _ h
    rw [forall_not_valuation_lt_one_iff] at h
    rw [offFour_iff]
    have hm := h m (by simp [T])
    have h1' := h (m - 1) (by simp [T])
    have hc' := h (m - (c₁ : HE.Cl (RatFunc (ZMod p)))) (by simp [T])
    have hi := h m⁻¹ (by simp [T])
    refine ⟨⟨chosenElement_ne, ?_⟩, ⟨ne1, ?_⟩, ⟨nec, ?_⟩, ?_⟩
    · show φ (HE.ratFuncVariableInClosure (F := F₁))⁻¹ ∈ w'
      rw [emi]; exact hm.2
    · show φ (HE.ratFuncVariableInClosure (F := F₁) - 1)⁻¹ ∈ w'
      rw [map_inv₀, em1]; exact h1'.2
    · show φ (HE.ratFuncVariableInClosure (F := F₁) - algebraMap F₁ _ c₁)⁻¹ ∈ w'
      rw [map_inv₀, emc]; exact hc'.2
    · show φ (HE.ratFuncVariableInClosure (F := F₁)) ∈ w'
      simpa using hi.2
  · have := gen_map p _ (HE.OffFour c₁) φ.symm hk' ?_ (φ y) hy
    · simpa [MV_eq_gen] using this
    intro w _ h
    rw [offFour_iff] at h
    rw [forall_not_valuation_lt_one_iff]
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨hm0, ?_⟩
      show φ.symm m⁻¹ ∈ w
      rw [map_inv₀, e0]; exact h.1.2
    · refine ⟨by rw [← em1]; exact (map_ne_zero φ).2 ne1, ?_⟩
      show φ.symm (m - 1)⁻¹ ∈ w
      rw [map_inv₀, map_sub, map_one, e0]; exact h.2.1.2
    · refine ⟨by rw [← emc]; exact (map_ne_zero φ).2 nec, ?_⟩
      show φ.symm (m - (c₁ : HE.Cl (RatFunc (ZMod p))))⁻¹ ∈ w
      rw [map_inv₀, map_sub, e0, hφc]; exact h.2.2.1.2
    · refine ⟨inv_ne_zero hm0, ?_⟩
      show φ.symm m⁻¹⁻¹ ∈ w
      rw [inv_inv, e0]; exact h.2.2.2
  · intro n hn hpn y hy
    exact root_mem p (HE.OffFour c₁)
      (fun w h => le_antisymm (not_lt.1 h.2.2.2) (not_lt.1 h.1)) n hn hpn y hy

end G
end PadicSections
