import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FieldMapGluing.ConstantRatio
import Gln.AnabelianGeometry.Foundations.FieldTheory.FieldMapGluing.DirectedGluing

namespace PadicSections
namespace G

section
variable {A₂ F₂ A₁ F₁ : Type} [CommRing A₂] [Field F₂] [Algebra A₂ F₂] [CommRing A₁] [Field F₁]
  [Algebra A₁ F₁]

structure CompatibleLayerMapData (al : (F₂ ≃ₐ[A₂] F₂) ≃* (F₁ ≃ₐ[A₁] F₁)) : Type 1 where
  ι : Type
  L : ι → Subfield F₂
  th : ∀ i, L i →+* F₁
  kc : Subfield F₁
  stab : ∀ (g : F₂ ≃ₐ[A₂] F₂) i x, x ∈ L i → g x ∈ L i
  dir : ∀ i j, ∃ k, L i ≤ L k ∧ L j ≤ L k
  cover : ∀ x : F₂, ∃ i, x ∈ L i
  surj : ∀ y : F₁, ∃ i, ∃ x : L i, th i x = y
  nc : ∀ i, ∃ h : L i, th i h ∉ kc
  same : ∀ i j (hij : L i ≤ L j) (h : L i), ∃ c ∈ kc, th j ⟨h, hij h.2⟩ = c * th i h
  geo : ∀ (g : F₂ ≃ₐ[A₂] F₂) i (x : L i),
    ∃ c ∈ kc, al g (th i x) = c * th i ⟨g x, stab g i x x.2⟩

noncomputable def CompatibleLayerMapData.res {al : (F₂ ≃ₐ[A₂] F₂) ≃* (F₁ ≃ₐ[A₁] F₁)} (D : CompatibleLayerMapData al)
    (g : F₂ ≃ₐ[A₂] F₂) (i : D.ι) : D.L i →+* D.L i where
  toFun x := ⟨g x, D.stab g i x x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem CompatibleLayerMapData.compat {al : (F₂ ≃ₐ[A₂] F₂) ≃* (F₁ ≃ₐ[A₁] F₁)} (D : CompatibleLayerMapData al)
    (i j : D.ι) (hij : D.L i ≤ D.L j) (h : D.L i) : D.th j ⟨h, hij h.2⟩ = D.th i h := by
  have e := endSame_eq D.kc ((D.th j).comp (Subfield.inclusion hij)) (D.th i) (D.nc i)
    (fun h => D.same i j hij h)
  exact RingHom.congr_fun e h

theorem CompatibleLayerMapData.layerMap_equivariant {al : (F₂ ≃ₐ[A₂] F₂) ≃* (F₁ ≃ₐ[A₁] F₁)} (D : CompatibleLayerMapData al)
    (g : F₂ ≃ₐ[A₂] F₂) (i : D.ι) (x : D.L i) :
    al g (D.th i x) = D.th i ⟨g x, D.stab g i x x.2⟩ := by
  have hne : ∃ h₀, ((D.th i).comp (D.res g i)) h₀ ∉ D.kc := by
    obtain ⟨h₀, hh⟩ := D.nc i
    refine ⟨⟨g⁻¹ h₀, D.stab g⁻¹ i h₀ h₀.2⟩, ?_⟩
    have : (D.res g i) ⟨g⁻¹ h₀, D.stab g⁻¹ i h₀ h₀.2⟩ = h₀ := by
      apply Subtype.ext
      show g (g⁻¹ (h₀ : F₂)) = h₀
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [RingHom.comp_apply, this]; exact hh
  have e := endSame_eq D.kc ((al g : F₁ ≃ₐ[A₁] F₁).toRingEquiv.toRingHom.comp
    (D.th i)) ((D.th i).comp (D.res g i)) hne (fun h => D.geo g i h)
  exact RingHom.congr_fun e x

theorem exists_equivariant_ringEquiv_of_compatibleLayerMapData {al : (F₂ ≃ₐ[A₂] F₂) ≃* (F₁ ≃ₐ[A₁] F₁)} (D : CompatibleLayerMapData al) :
    ∃ t : F₂ ≃+* F₁, ∀ (g : F₂ ≃ₐ[A₂] F₂) (x : F₂), al g (t x) = t (g x) := by
  obtain ⟨t, ht⟩ := glueLeaf _ _ D.ι D.L D.th D.dir D.cover D.surj D.compat
  refine ⟨t, fun g x => ?_⟩
  obtain ⟨i, hi⟩ := D.cover x
  have h1 := ht i ⟨x, hi⟩
  have h2 := ht i ⟨g x, D.stab g i x hi⟩
  simp only at h1 h2
  rw [h1, h2]
  exact D.layerMap_equivariant g i ⟨x, hi⟩

end
end G
end PadicSections
