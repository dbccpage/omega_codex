import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.K

section OpenLayerGenusInvariance

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem isOpen_map_towerGaloisGroup {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S') (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    IsOpen ((H.map al.toMulEquiv.toMonoidHom : Subgroup _) : Set (towerGaloisGroup₂ k' L' A' l S')) := by
  rw [Subgroup.coe_map]
  exact al.toHomeomorph.isOpenMap _ hH

theorem isGenus_towerLayerField_map (hFun : LayerIsFunctionField) (apply_eq_root_pow_mul : KummerPicTorsionCount) (hU : UnramifiedHomCountInvariant)
    {S : Set (HPlace k L)} {S' : Set (HPlace k' L')} {Q : ℕ}
    {ph : twT k L A l S ≃+* twT k L A l S} {ps : twT k' L' A' l S' ≃+* twT k' L' A' l S'}
    {al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'} (hM : twMatch S S' Q ph ps al)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hHo : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (g0 : ℤ)
    (hg0 : @IsGenus k (towerLayerField H) _ _ (layerConstantAlgebra H) g0) :
    @IsGenus k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) _ _
      (layerConstantAlgebra (H.map al.toMulEquiv.toMonoidHom)) g0 := by
  letI := layerConstantAlgebra H
  letI := layerConstantAlgebra (H.map al.toMulEquiv.toMonoidHom)
  obtain ⟨hk, hk', hL, hL', hA, hLA, hA', hLA', hl0, hl0', hl, hS, hS', hc, hc', -⟩ := id hM
  have hT : twTowHyp k L A l S := ⟨hk, hc, hL, hA, hLA, hl, hl0, hS⟩
  have hT' : twTowHyp k' L' A' l S' := ⟨hk', hc', hL', hA', hLA', hl, hl0', hS'⟩
  haveI : IsAlgClosed k := hk
  haveI : IsAlgClosed k' := hk'
  have hHo' := isOpen_map_towerGaloisGroup al H hHo
  obtain ⟨hF, g, hg, hgu⟩ := hFun k L A l S hT H hHo
  obtain ⟨hF', g', hg', -⟩ := hFun k' L' A' l S' hT' _ hHo'
  have hK := apply_eq_root_pow_mul k L A l S hT H hHo
  have hK' := apply_eq_root_pow_mul k' L' A' l S' hT' _ hHo'
  have hUr := hU k L A k' L' A' l S S' Q ph ps al hM H hHo
  have hP := (picZero_torsion_card_finiteField_closure k (towerLayerField H) hc hF g hg l hl.one_lt.le hl0).2
  have hP' := (picZero_torsion_card_finiteField_closure k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) hc' hF' g' hg' l
    hl.one_lt.le hl0').2
  have hlt : Nat.card (Pic0Tors k (towerLayerField H) l) =
      Nat.card (Pic0Tors k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) l) := by
    rw [← hK, ← hK', hUr]
  rw [hP, hP'] at hlt
  have hgg : g = g' := by
    have := Nat.pow_right_injective hl.two_le hlt
    omega
  rw [hgu g0 hg0, hgg]
  exact hg'

end OpenLayerGenusInvariance

end G
end PadicSections

end
