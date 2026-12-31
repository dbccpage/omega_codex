import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.Extensions
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Field

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Volume
open KaehlerDifferential Module MomentField Function

variable {p : ℕ} [Fact p.Prime] {U V V' W : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [FiniteDimensional ℚ_[p] U] [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  [NormedAddCommGroup V'] [NormedSpace ℚ_[p] V'] [FiniteDimensional ℚ_[p] V']
  [NormedAddCommGroup W] [NormedSpace ℚ_[p] W] [FiniteDimensional ℚ_[p] W]

theorem comp_eq {φ : V →ₗ[ℚ_[p]] U} {ψ : W →ₗ[ℚ_[p]] V} {χ : W →ₗ[ℚ_[p]] U} {hφ hψ hχ a b c}
    (h : ∀ z, φ (ψ z + b) + a = χ z + c) : (pullback ψ hψ b).comp (pullback φ hφ a) = pullback χ hχ c :=
  AlgHom.ext fun f => MomentField.ext <| by
    filter_upwards [coe_pullback ψ hψ b (pullback φ hφ a f), coe_pullback χ hχ c f,
      (tendsto_affine ψ hψ b).eventually (coe_pullback φ hφ a f)] with z h₁ h₂ h₃
    rw [AlgHom.comp_apply, h₁, h₂, h₃, h]

theorem comp_eq_comp {φ : V →ₗ[ℚ_[p]] U} {ψ : W →ₗ[ℚ_[p]] V} {φ' : V' →ₗ[ℚ_[p]] U} {ψ' : W →ₗ[ℚ_[p]] V'}
    {hφ hψ hφ' hψ' a b a' b'} (h : ∀ z, φ (ψ z + b) + a = φ' (ψ' z + b') + a') :
    (pullback ψ hψ b).comp (pullback φ hφ a) = (pullback ψ' hψ' b').comp (pullback φ' hφ' a') :=
  (comp_eq (χ := φ ∘ₗ ψ) (hχ := hφ.comp hψ) (c := φ b + a) (by simp [add_assoc])).trans
    (comp_eq fun z => (h z).symm.trans (by simp [add_assoc])).symm

variable (U) (α β : ℚ_[p]) (hα : α ≠ 0)

def dilate : MomentField p U →ₐ[Qbar] MomentField p U :=
  pullback (α • .id) (fun x => ⟨α⁻¹ • x, smul_inv_smul₀ hα x⟩) 0

def shear : MomentField p U →ₐ[Qbar] MomentField p (U × U) :=
  pullback (β • .fst _ U U + .snd _ U U) (fun y => ⟨(0, y), by simp⟩) 0

def triangular : MomentField p (U × U) →ₐ[Qbar] MomentField p (U × U) :=
  pullback (.prod (α • .fst _ U U) (β • .fst _ U U + .snd _ U U))
    (fun z => ⟨(α⁻¹ • z.1, z.2 - β • α⁻¹ • z.1), by simp [hα]⟩) 0

theorem dilate_one : dilate U (1 : ℚ_[p]) one_ne_zero = .id _ _ :=
  AlgHom.ext fun f => by simpa [dilate, MomentField.translate] using f.translate_zero

theorem shear_zero : shear U (0 : ℚ_[p]) = inr U := by simp [shear, MomentField.inr]

theorem triangular_inl : (triangular U α β hα).comp (inl U) = (inl U).comp (dilate U α hα) :=
  comp_eq_comp (by simp)

theorem triangular_inr : (triangular U α β hα).comp (inr U) = shear U β := comp_eq (by simp)

theorem triangular_comul : (triangular U α β hα).comp comul = shear U (α + β) :=
  comp_eq (by simp [add_smul, add_assoc])

variable {U}

theorem translate_inl (a : U × U) :
    (MomentField.translate a).comp (inl (p := p) U) = (inl U).comp (MomentField.translate a.1) :=
  comp_eq_comp (by simp)

theorem translate_inr (a : U × U) :
    (MomentField.translate a).comp (inr (p := p) U) = (inr U).comp (MomentField.translate a.2) :=
  comp_eq_comp (by simp)

theorem translate_comul (a : U × U) :
    (MomentField.translate a).comp (comul (p := p)) = comul.comp (MomentField.translate (a.1 + a.2)) :=
  comp_eq_comp (by simp [add_add_add_comm])

theorem translate_dilate (a : U) :
    (MomentField.translate a).comp (dilate U α hα) = (dilate U α hα).comp (MomentField.translate (α • a)) :=
  comp_eq_comp (by simp)

theorem eq_zero_of_inl_eq_inr {ω η : Ω[MomentField p U⁄Qbar]} (h : mapForm (inl U) ω = mapForm (inr U) η) :
    η = 0 := by
  have : ω = 0 := eq_zero_of_disjoint (productMap_injective p U U) <| by
    rw [h]
    exact mapForm_mem_of_D_mem (inr U) (Set.range_subset_iff.1 Submodule.subset_span) η
  exact mapForm_injective (inr U) (by rw [← h, this, map_zero, map_zero])

theorem exists_addMonoidHom {ω η θ : Ω[MomentField p U⁄Qbar]}
    (h : mapForm comul ω = mapForm (inl U) η + mapForm (inr U) θ) :
    ∃ W : ℚ_[p] →+ Ω[MomentField p U⁄Qbar], ∀ α hα, W α = mapForm (dilate U α hα) ω := by
  classical
  let W (α : ℚ_[p]) := if h : α = 0 then 0 else mapForm (dilate U α h) η
  have key α β (hα : α ≠ 0) : mapForm (shear U (α + β)) ω = mapForm (inl U) (W α) + mapForm (shear U β) θ := by
    simpa only [W, dite_eq_right hα, map_add, mapForm_mapForm, triangular_inl, triangular_inr, triangular_comul] using
      congrArg (mapForm (triangular U α β hα)) h
  obtain rfl : ω = θ := sub_eq_zero.1 <| eq_zero_of_inl_eq_inr (ω := W (-1) + W 2 - W 1) <| by
    have h₁ := key (-1) 1 (by simp)
    have h₂ := key 1 1 (by simp)
    have h₃ := key 2 0 (by simp)
    simp only [neg_add_cancel, one_add_one_eq_two, add_zero, shear_zero, map_add, map_sub] at h₁ h₂ h₃ ⊢
    linear_combination (norm := abel) h₂ - h₁ - h₃
  obtain rfl : η = ω := sub_eq_zero.1 <| eq_zero_of_inl_eq_inr (ω := η - ω) <| by
    let s := pullback (LinearEquiv.prodComm ℚ_[p] U U).toLinearMap (LinearEquiv.surjective _) 0
    have h' := congrArg (mapForm s) h
    simp only [map_add, mapForm_mapForm, show s.comp comul = comul from comp_eq (by simp [add_comm]),
      show s.comp (inl U) = inr U from comp_eq (by simp), show s.comp (inr U) = inl U from comp_eq (by simp),
      map_sub] at h' ⊢
    linear_combination (norm := abel) h' - h
  have e α β : mapForm (inl U) (W α) = mapForm (shear U (α + β)) η - mapForm (shear U β) η := by
    obtain rfl | hα := eq_or_ne α 0
    · simp only [W, dite_eq_left, map_zero, zero_add, sub_self]
    · exact eq_sub_of_add_eq (key α β hα).symm
  exact ⟨.mk' W fun α β => mapForm_injective (inl U) (by
    rw [map_add, e _ 0, e α β, e β 0, add_zero, add_zero, sub_add_sub_cancel]), fun _ h => dite_eq_right h⟩

section fields
open IntermediateField
variable {K E : IntermediateField Qbar (MomentField p U)} (hK : K.map comul ≤ K.map (inl U) ⊔ K.map (inr U))
include hK

theorem map_inl_le : K.map (inl U) ≤ K.map comul ⊔ (inr U).fieldRange := by
  let s := pullback (.prod (.fst ℚ_[p] U U + .snd _ U U) (-.snd _ U U)) (fun z => ⟨(z.1 + z.2, -z.2), by simp⟩) 0
  have := map_mono s hK
  simp only [IntermediateField.map_sup, map_map, show s.comp comul = inl U from comp_eq (by simp),
    show s.comp (inl U) = comul from comp_eq (by simp),
    show s.comp (inr U) = (inr U).comp (dilate U (-1) (by simp)) from comp_eq_comp (by simp)] at this
  exact this.trans (sup_le_sup_left (fun _ ⟨_, _, e⟩ => ⟨_, e⟩) _)

theorem map_dilate_add_le (hβ : β ≠ 0) (h : α + β ≠ 0) (h₁ : K.map (dilate U α hα) ≤ E)
    (h₂ : K.map (dilate U β hβ) ≤ E) : K.map (dilate U (α + β) h) ≤ E := by
  have step α β hα (h : K.map (dilate U α hα) ≤ E) (h' : K.map (shear U β) ≤ E.map (inl U) ⊔ (inr U).fieldRange) :
      K.map (shear U (α + β)) ≤ E.map (inl U) ⊔ (inr U).fieldRange := by
    have := map_mono (triangular U α β hα) hK
    simp only [IntermediateField.map_sup, map_map, triangular_inl, triangular_inr, triangular_comul] at this
    exact this.trans (sup_le (le_sup_of_le_left ((map_map ..).ge.trans (map_mono _ h))) h')
  have := map_mono (triangular U (α + β) 0 h) (map_inl_le hK)
  simp only [IntermediateField.map_sup, map_map, AlgHom.map_fieldRange, triangular_inl, triangular_inr,
    triangular_comul, shear_zero, add_assoc] at this
  rintro _ ⟨f, hf, rfl⟩
  refine mem_of_disjoint (productMap_injective p U U) (this.trans (sup_le (step α _ hα h₁
    (step β 0 hβ h₂ ?_)) le_sup_right) ⟨f, hf, rfl⟩)
  rw [shear_zero]
  exact le_sup_of_le_right fun _ ⟨_, _, e⟩ => ⟨_, e⟩

end fields

end MainClauses.AnabelianReciprocity.Forms.Theta.Volume
