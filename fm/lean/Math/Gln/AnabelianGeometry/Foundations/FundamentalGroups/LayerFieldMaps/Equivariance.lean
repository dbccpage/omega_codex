import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.LayerData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.Rigidity

noncomputable section

namespace PadicSections
namespace G

open B

def LayerPlaceIsRestriction : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    fullTowerHypotheses p l k L A → ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ∀ V : layerPlace H, ∃ W : fullTowerPlace k L A l, liesOverLayerPlace H W V

section SbGEq

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem fixedLayer_stable_of_normal (H : Subgroup (fullTowerGaloisGroup k L A l)) (hN : H.Normal) (g : fullTowerGaloisGroup k L A l)
    (x : maximalProLExtension k L A l) (hx : x ∈ fixedLayer H) : g x ∈ fixedLayer H := by
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro h hh
  have h1 : g⁻¹ * h * g ∈ H := by
    have := hN.conj_mem h hh g⁻¹
    simpa using this
  have h2 := hx _ h1
  have e : h (g x) = g ((g⁻¹ * h * g) x) := by
    show h (g x) = g (g⁻¹ (h (g x)))
    exact (g.apply_symm_apply _).symm
  rw [e, h2]

def normalLayerAction (H : Subgroup (fullTowerGaloisGroup k L A l)) (hN : H.Normal) (g : fullTowerGaloisGroup k L A l) :
    fixedLayer H ≃+* fixedLayer H where
  toFun x := ⟨g (x : maximalProLExtension k L A l), fixedLayer_stable_of_normal H hN g _ x.2⟩
  invFun x := ⟨g.symm (x : maximalProLExtension k L A l), fixedLayer_stable_of_normal H hN g.symm _ x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : maximalProLExtension k L A l))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : maximalProLExtension k L A l))
  map_mul' x y := Subtype.ext (map_mul g (x : maximalProLExtension k L A l) y)
  map_add' x y := Subtype.ext (map_add g (x : maximalProLExtension k L A l) y)

theorem exists_translated_towerPlace (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l)
    (hb : matchesPlacesByInertia al be) (g : fullTowerGaloisGroup k L A l) (W : fullTowerPlace k L A l) :
    ∃ W₂ : fullTowerPlace k L A l, (∀ x : maximalProLExtension k L A l, x ∈ W₂.1 ↔ g x ∈ W.1) ∧
      ∀ y : maximalProLExtension k' L' A' l, y ∈ (be W₂).1 ↔ al g y ∈ (be W).1 := by
  let W₂ : fullTowerPlace k L A l := ⟨W.1.comap (g : maximalProLExtension k L A l →+* maximalProLExtension k L A l), by
      intro h; apply W.2.1; rw [eq_top_iff]; intro y _
      have : g.symm y ∈ W.1.comap (g : maximalProLExtension k L A l →+* maximalProLExtension k L A l) := by rw [h]; trivial
      rw [ValuationSubring.mem_comap] at this
      simpa using this,
    fun c => by
      rw [ValuationSubring.mem_comap]
      have := W.2.2 c
      convert this using 1
      exact g.commutes _⟩
  have h2 := hb.2 g⁻¹ W W₂ rfl
  refine ⟨W₂, fun x => Iff.rfl, fun y => ?_⟩
  rw [h2, ValuationSubring.mem_comap]
  have : ((al g⁻¹).symm : maximalProLExtension k' L' A' l →+* maximalProLExtension k' L' A' l) y = al g y := by
    rw [map_inv]; rfl
  rw [this]

end SbGEq

theorem layerMapsEquivariant_of_restriction (hS : LayerConstantsFunField) (hR : LayerPlaceIsRestriction) : LayerMapsEquivariant := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al be th hH hb hP g H hO hN x y hxy
  obtain ⟨hp, hl, hlp, hs, -, -, -⟩ := id hH
  obtain ⟨-, -, hcl, hF⟩ := hS p l k L A hp hl hlp hs H hO
  have hN' : (partnerSubgroup₂ al H).Normal := hN.map al.toMonoidHom al.surjective
  let φ := th H hO hN
  let ψ : fixedLayer H →+* fixedLayer (partnerSubgroup₂ al H) :=
    { toFun := fun u => ⟨φ u, hP.1 H hO hN u⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun u v => Subtype.ext (map_mul φ u v)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun u v => Subtype.ext (map_add φ u v) }
  have hbij : Function.Bijective ψ := by
    refine ⟨ψ.injective, fun w => ?_⟩
    obtain ⟨u, hu⟩ := hP.2.1 H hO hN w.1 w.2
    exact ⟨u, Subtype.ext hu⟩
  let e : fixedLayer H ≃+* fixedLayer (partnerSubgroup₂ al H) := RingEquiv.ofBijective ψ hbij
  have he : ∀ u, ((e u : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) = φ u := fun u => rfl
  let gE := normalLayerAction H hN g
  let gE' := normalLayerAction (partnerSubgroup₂ al H) hN' (al g)
  let ρ : fixedLayer H ≃+* fixedLayer H := gE.symm.trans (e.trans (gE'.trans e.symm))
  have hρ : ∀ (V : HPlace (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)) (u : fixedLayer H), u ∈ V.1 ↔ ρ u ∈ V.1 := by
    intro V u
    obtain ⟨W, hW⟩ := hR p l k L A hs H hO V
    have hm : ∀ v : fixedLayer H, v ∈ V.1 ↔ (v : maximalProLExtension k L A l) ∈ W.1 := fun v => by rw [← hW]; rfl
    obtain ⟨W₂, h1, h2⟩ := exists_translated_towerPlace al be hb g W
    have k1 : (u : maximalProLExtension k L A l) ∈ W.1 ↔ ((gE.symm u : fixedLayer H) : maximalProLExtension k L A l) ∈ W₂.1 := by
      rw [h1]; show _ ↔ g (g.symm (u : maximalProLExtension k L A l)) ∈ W.1; rw [g.apply_symm_apply]
    have k2 := hP.2.2 H hO hN W₂ (gE.symm u)
    have k3 := h2 (φ (gE.symm u))
    have k4 : φ (ρ u) = al g (φ (gE.symm u)) := by
      rw [← he (ρ u)]
      show ((e (e.symm (gE' (e (gE.symm u)))) : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) = _
      rw [e.apply_symm_apply]
      rfl
    have k5 := hP.2.2 H hO hN W (ρ u)
    rw [hm, hm, k1, k2, k3, ← k4, ← k5]
  have hfix := ringEquiv_apply_eq_self_of_places_fixed hF ρ hρ (gE x)
  have hy : gE x = y := Subtype.ext hxy.symm
  have k6 : gE' (e x) = e (gE x) := by
    have := congrArg e hfix
    simpa [ρ] using this
  have k7 := congrArg (fun w : fixedLayer (partnerSubgroup₂ al H) => (w : maximalProLExtension k' L' A' l)) k6
  rw [hy] at k7
  exact k7

end G
end PadicSections

end
