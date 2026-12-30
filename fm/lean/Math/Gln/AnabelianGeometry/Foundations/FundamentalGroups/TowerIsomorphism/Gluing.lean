import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerIsomorphism.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.CompatibleLayerMaps

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem apply_mem_fixedLayer_of_normal (H : Subgroup (fullTowerGaloisGroup k L A l)) (hN : H.Normal) (g : fullTowerGaloisGroup k L A l)
    (x : maximalProLExtension k L A l) (hx : x ∈ fixedLayer H) : g x ∈ fixedLayer H := by
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro h hh
  have h1 : g⁻¹ * h * g ∈ H := by
    have := hN.conj_mem h hh g⁻¹
    simpa using this
  have h2 := hx _ h1
  have h3 : g (g⁻¹ (h (g x))) = g x := by
    change g ((g⁻¹ * h * g) x) = g x
    rw [h2]
  simpa using h3

theorem isOpen_inf_towerSubgroup {H₁ H₂ : Subgroup (fullTowerGaloisGroup k L A l)} (h₁ : IsOpen (H₁ : Set (fullTowerGaloisGroup k L A l)))
    (h₂ : IsOpen (H₂ : Set (fullTowerGaloisGroup k L A l))) : IsOpen ((H₁ ⊓ H₂ : Subgroup (fullTowerGaloisGroup k L A l)) :
      Set (fullTowerGaloisGroup k L A l)) := by
  rw [Subgroup.coe_inf]; exact h₁.inter h₂

theorem fixedLayer_anti {H₁ H₂ : Subgroup (fullTowerGaloisGroup k L A l)} (h : H₁ ≤ H₂) : fixedLayer H₂ ≤ fixedLayer H₁ :=
  IntermediateField.fixedField_antitone h

end

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def layerFieldMap (th : ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → H.Normal →
    fixedLayer H →+* maximalProLExtension k' L' A' l)
    (i : {H : Subgroup (fullTowerGaloisGroup k L A l) // IsOpen (H : Set (fullTowerGaloisGroup k L A l)) ∧ H.Normal}) :
    (fixedLayer i.1).toSubfield →+* maximalProLExtension k' L' A' l where
  toFun x := th i.1 i.2.1 i.2.2 ⟨x.1, x.2⟩
  map_one' := (th i.1 i.2.1 i.2.2).map_one
  map_mul' x y := (th i.1 i.2.1 i.2.2).map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  map_zero' := (th i.1 i.2.1 i.2.2).map_zero
  map_add' x y := (th i.1 i.2.1 i.2.2).map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩

def towerConstants₂ (k' L' A' : Type) [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (l : ℕ) : Subfield (maximalProLExtension k' L' A' l) :=
  ((algebraMap L' (maximalProLExtension k' L' A' l)).comp (algebraMap k' L')).fieldRange

theorem const_mem_towerConstants (c : k') : proLTowerConstant k' L' A' l c ∈ towerConstants₂ k' L' A' l :=
  ⟨c, rfl⟩

theorem mem_towerConstants_iff (y : maximalProLExtension k' L' A' l) :
    y ∈ towerConstants₂ k' L' A' l ↔ ∃ c : k', y = proLTowerConstant k' L' A' l c := by
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩; exact const_mem_towerConstants c

end

set_option maxHeartbeats 1000000 in
theorem layerMapsGlue_of_cover_nonConstant (hCov : TowerCoveredByLayers) (hN : LayerHasNonConstant) : LayerMapsGlueToIso := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al be h hGs
  obtain ⟨th, _hin, honto, hval, htow, hgeo⟩ := hGs
  have hAlg : Algebra.IsAlgebraic L A := h.2.2.2.1.2.2.2.2.1
  have hAlg' : Algebra.IsAlgebraic L' A' := h.2.2.2.2.1.2.2.2.2.1
  have hF' : IsFunField k' L' := h.2.2.2.2.1.2.2.1
  let kc := towerConstants₂ k' L' A' l
  let ι := {H : Subgroup (fullTowerGaloisGroup k L A l) // IsOpen (H : Set (fullTowerGaloisGroup k L A l)) ∧ H.Normal}
  let Lf : ι → Subfield (maximalProLExtension k L A l) := fun i => (fixedLayer i.1).toSubfield
  let T : ∀ i, Lf i →+* maximalProLExtension k' L' A' l := layerFieldMap th
  let D : CompatibleLayerMapData al.toMulEquiv := {
    ι := ι, L := Lf, th := T, kc := kc
    stab := fun g i x hx => apply_mem_fixedLayer_of_normal i.1 i.2.2 g x hx
    dir := by
      intro i j
      refine ⟨⟨i.1 ⊓ j.1, isOpen_inf_towerSubgroup i.2.1 j.2.1,
        by have := i.2.2; have := j.2.2; infer_instance⟩, ?_, ?_⟩
      · exact fun x hx => fixedLayer_anti inf_le_left hx
      · exact fun x hx => fixedLayer_anti inf_le_right hx
    cover := by
      intro x
      obtain ⟨H, hO, hNm, hx⟩ := hCov k L A l hAlg x
      exact ⟨⟨H, hO, hNm⟩, hx⟩
    surj := by
      intro y
      obtain ⟨H', hO, hNm, hy⟩ := hCov k' L' A' l hAlg' y
      let H := H'.comap al.toMulEquiv.toMonoidHom
      have hO' : IsOpen (H : Set (fullTowerGaloisGroup k L A l)) := hO.preimage al.continuous
      have hN' : H.Normal := Subgroup.Normal.comap hNm _
      have hp : partnerSubgroup₂ al H = H' :=
        Subgroup.map_comap_eq_self_of_surjective al.toMulEquiv.surjective H'
      obtain ⟨x, hx⟩ := honto H hO' hN' y (hp ▸ hy)
      exact ⟨⟨H, hO', hN'⟩, ⟨x.1, x.2⟩, hx⟩
    nc := by
      intro i
      obtain ⟨y, hy, hny⟩ := hN k' L' A' l hF' (partnerSubgroup₂ al i.1)
      obtain ⟨x, hx⟩ := honto i.1 i.2.1 i.2.2 y hy
      refine ⟨⟨x.1, x.2⟩, ?_⟩
      show th i.1 i.2.1 i.2.2 ⟨x.1, x.2⟩ ∉ kc
      rw [hx, mem_towerConstants_iff]
      rintro ⟨c, hc⟩; exact hny c hc
    same := by
      intro i j hij hh
      have h3O := isOpen_inf_towerSubgroup i.2.1 j.2.1
      have := i.2.2; have := j.2.2
      have h3N : (i.1 ⊓ j.1).Normal := inferInstance
      obtain ⟨c₁, e₁⟩ := htow (i.1 ⊓ j.1) i.1 h3O i.2.1 h3N i.2.2 inf_le_left
        ⟨hh.1, hh.2⟩ ⟨hh.1, fixedLayer_anti inf_le_left hh.2⟩ rfl
      obtain ⟨c₂, e₂⟩ := htow (i.1 ⊓ j.1) j.1 h3O j.2.1 h3N j.2.2 inf_le_right
        ⟨hh.1, hij hh.2⟩ ⟨hh.1, fixedLayer_anti inf_le_left hh.2⟩ rfl
      show ∃ c ∈ kc, th j.1 j.2.1 j.2.2 ⟨hh.1, hij hh.2⟩ = c * th i.1 i.2.1 i.2.2 ⟨hh.1, hh.2⟩
      by_cases hz : th j.1 j.2.1 j.2.2 ⟨hh.1, hij hh.2⟩ = 0
      · exact ⟨0, kc.zero_mem, by rw [hz, zero_mul]⟩
      · have hc2 : proLTowerConstant k' L' A' l c₂ ≠ 0 := by
          intro h0; rw [h0, zero_mul] at e₂
          apply hz
          have hy : (⟨hh.1, fixedLayer_anti inf_le_left hh.2⟩ : fixedLayer (i.1 ⊓ j.1)) = 0 :=
            (map_eq_zero_iff _ (th _ h3O h3N).injective).1 e₂
          have : hh.1 = 0 := congrArg Subtype.val hy
          have : (⟨hh.1, hij hh.2⟩ : fixedLayer j.1) = 0 := Subtype.ext this
          rw [this, map_zero]
        refine ⟨(proLTowerConstant k' L' A' l c₂)⁻¹ * proLTowerConstant k' L' A' l c₁,
          kc.mul_mem (kc.inv_mem (const_mem_towerConstants c₂)) (const_mem_towerConstants c₁), ?_⟩
        rw [e₁] at e₂
        field_simp
        linear_combination e₂.symm
    geo := by
      intro g i x
      obtain ⟨c, e⟩ := hgeo g i.1 i.2.1 i.2.2 ⟨x.1, x.2⟩
        ⟨g x.1, apply_mem_fixedLayer_of_normal i.1 i.2.2 g x.1 x.2⟩ rfl
      exact ⟨proLTowerConstant k' L' A' l c, const_mem_towerConstants c, e⟩ }
  obtain ⟨t, ht⟩ := glueLeaf _ _ D.ι D.L D.th D.dir D.cover D.surj D.compat
  refine ⟨t, fun g x => ?_, fun W x => ?_⟩
  · obtain ⟨i, hi⟩ := D.cover x
    have h1 := ht i ⟨x, hi⟩
    have h2 := ht i ⟨g x, D.stab g i x hi⟩
    simp only at h1 h2
    rw [h1, h2]
    exact D.layerMap_equivariant g i ⟨x, hi⟩
  · obtain ⟨i, hi⟩ := D.cover x
    have h1 := ht i ⟨x, hi⟩
    simp only at h1
    rw [h1]
    exact hval i.1 i.2.1 i.2.2 W ⟨x, hi⟩

theorem towerIsomorphismExists_of3 (hCov : TowerCoveredByLayers) (hN : LayerHasNonConstant) (hW : MemAllPlacesConstant) :
    TowerIsomorphismExists :=
  towerIsomorphismExists_of4 layerMapsGlue_of_cover_nonConstant hCov hN hW

end G
end PadicSections

end
