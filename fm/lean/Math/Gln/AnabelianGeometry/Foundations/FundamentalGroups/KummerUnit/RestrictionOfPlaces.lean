import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

section One
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem placeRestrictionMatched_trans (H : Subgroup (fullTowerGaloisGroup k L A l)) (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l)))
    (W W₂ : ValuationSubring (maximalProLExtension k L A l))
    (h : W.comap (fixedLayer H).val.toRingHom = W₂.comap (fixedLayer H).val.toRingHom) :
    ∃ g ∈ H, W₂ = W.comap (g.symm : maximalProLExtension k L A l →+* maximalProLExtension k L A l) := by
  have : IsGalois L (maximalProLExtension k L A l) := isGalois_proLTower k L A l Set.univ
  have : IsGalois (fixedLayer H) (maximalProLExtension k L A l) :=
    IsGalois.tower_top_of_isGalois L (fixedLayer H) (maximalProLExtension k L A l)
  have htr : ∀ a : fixedLayer H, algebraMap (fixedLayer H) (maximalProLExtension k L A l) a ∈ W ↔
      algebraMap (fixedLayer H) (maximalProLExtension k L A l) a ∈ W₂ := by
    intro a
    have h1 : a ∈ W.comap (fixedLayer H).val.toRingHom ↔ a ∈ W₂.comap (fixedLayer H).val.toRingHom := by
      rw [h]
    exact h1
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main (fixedLayer H) (maximalProLExtension k L A l) inferInstance W W₂ htr
  let g : fullTowerGaloisGroup k L A l := σ.restrictScalars L
  have hg : g ∈ (fixedLayer H).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩
  have hc : IsClosed (H : Set (fullTowerGaloisGroup k L A l)) := Subgroup.isClosed_of_isOpen H hH
  rw [show fixedLayer H = IntermediateField.fixedField H from rfl,
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩] at hg
  refine ⟨g, hg, ?_⟩
  ext x
  show x ∈ W₂ ↔ g.symm x ∈ W
  rw [← hσ]
  have : σ (g.symm x) = x := g.apply_symm_apply x
  rw [this]

theorem placeRestrictionMatched_res (H : Subgroup (fullTowerGaloisGroup k L A l)) (g : fullTowerGaloisGroup k L A l) (hg : g ∈ H)
    (W : ValuationSubring (maximalProLExtension k L A l)) :
    (W.comap (g.symm : maximalProLExtension k L A l →+* maximalProLExtension k L A l)).comap (fixedLayer H).val.toRingHom =
      W.comap (fixedLayer H).val.toRingHom := by
  ext a
  show g.symm (a : maximalProLExtension k L A l) ∈ W ↔ (a : maximalProLExtension k L A l) ∈ W
  have : g⁻¹ • (a : maximalProLExtension k L A l) = a :=
    (IntermediateField.mem_fixedField_iff H _).1 a.2 g⁻¹ (H.inv_mem hg)
  rw [show g.symm (a : maximalProLExtension k L A l) = g⁻¹ • (a : maximalProLExtension k L A l) from rfl, this]

def towerPlaceSmul₂ (g : fullTowerGaloisGroup k L A l) (W : fullTowerPlace k L A l) : fullTowerPlace k L A l :=
  ⟨W.1.comap (g.symm : maximalProLExtension k L A l →+* maximalProLExtension k L A l), by
    refine ⟨fun h => W.2.1 ?_, fun c => ?_⟩
    · ext x
      simp only [ValuationSubring.mem_top, iff_true]
      have hx : g x ∈ W.1.comap (g.symm : maximalProLExtension k L A l →+* maximalProLExtension k L A l) := by
        rw [h]; exact ValuationSubring.mem_top _
      simpa using hx
    · show g.symm (algebraMap L (maximalProLExtension k L A l) (algebraMap k L c)) ∈ W.1
      rw [AlgEquiv.commutes]
      exact W.2.2 c⟩

end One

section Two
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem placeRestrictionMatched_partOpen (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) :
    IsOpen ((partnerSubgroup₂ al H : Subgroup (fullTowerGaloisGroup k' L' A' l)) : Set (fullTowerGaloisGroup k' L' A' l)) := by
  rw [Subgroup.coe_map]
  exact al.toHomeomorph.isOpenMap _ hH

theorem placeRestrictionMatched_main (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) (hb : matchesPlacesByInertia al be)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) (W W₂ : fullTowerPlace k L A l) :
    (W.1.comap (fixedLayer H).val.toRingHom = W₂.1.comap (fixedLayer H).val.toRingHom ↔
      (be W).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom =
        (be W₂).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom) := by
  constructor
  · intro h
    obtain ⟨g, hg, he⟩ := placeRestrictionMatched_trans H hH W.1 W₂.1 h
    have h2 := hb.2 g W W₂ he
    rw [h2]
    exact (placeRestrictionMatched_res (partnerSubgroup₂ al H) (al g)
      (Subgroup.mem_map_of_mem al.toMulEquiv.toMonoidHom hg) _).symm
  · intro h
    obtain ⟨g', hg', he⟩ := placeRestrictionMatched_trans (partnerSubgroup₂ al H) (placeRestrictionMatched_partOpen al H hH) _ _ h
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hg'
    have h3 := hb.2 g W (towerPlaceSmul₂ g W) rfl
    have h4 : be (towerPlaceSmul₂ g W) = be W₂ := Subtype.ext (h3.trans he.symm)
    have h5 : towerPlaceSmul₂ g W = W₂ := be.injective h4
    rw [← h5]
    exact (placeRestrictionMatched_res H g hg W.1).symm

end Two

theorem placeRestrictionMatched_holds : PlaceRestrictionMatched := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hP hK hB H hH W W₂
  exact placeRestrictionMatched_main al be hB H hH W W₂

end G
end PadicSections

end
