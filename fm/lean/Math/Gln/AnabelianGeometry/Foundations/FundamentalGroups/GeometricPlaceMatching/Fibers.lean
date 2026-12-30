import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricPlaceMatching.Equivariance

noncomputable section

namespace PadicSections
namespace G

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem exists_galoisImage_eq_of_restrict_eq (H : Subgroup (proLGeometricGroup ka K l)) (hH : IsOpen (H : Set (proLGeometricGroup ka K l)))
    (V W : ValuationSubring (proL ka K l)) (h : valuationSubringRestrict (geometricLevelField H) V = valuationSubringRestrict (geometricLevelField H) W) :
    ∃ g ∈ H, valuationSubringGaloisImage g V = W := by
  have : IsGalois (ConstantFieldCompositum₃ ka K) (proL ka K l) := isGalois_proL ka K l
  have : IsGalois (geometricLevelField H) (proL ka K l) :=
    IsGalois.tower_top_of_isGalois (ConstantFieldCompositum₃ ka K) (geometricLevelField H) (proL ka K l)
  have htr : ∀ a : geometricLevelField H, algebraMap (geometricLevelField H) (proL ka K l) a ∈ V ↔
      algebraMap (geometricLevelField H) (proL ka K l) a ∈ W := by
    intro a
    have h1 : a ∈ valuationSubringRestrict (geometricLevelField H) V ↔ a ∈ valuationSubringRestrict (geometricLevelField H) W := by rw [h]
    exact h1
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main (geometricLevelField H) (proL ka K l) inferInstance V W htr
  let g : proLGeometricGroup ka K l := σ.restrictScalars (ConstantFieldCompositum₃ ka K)
  have hg : g ∈ (geometricLevelField H).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩
  have hc : IsClosed (H : Set (proLGeometricGroup ka K l)) := Subgroup.isClosed_of_isOpen H hH
  rw [show geometricLevelField H = IntermediateField.fixedField H from rfl,
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩] at hg
  refine ⟨g, hg, ?_⟩
  ext x
  show g.symm x ∈ V ↔ x ∈ W
  rw [← hσ]
  have : σ (g.symm x) = x := g.apply_symm_apply x
  rw [this]

end

section
variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

theorem valuationSubringRestrict_galoisImage (H : Subgroup (proLGeometricGroup ka K l)) (g : proLGeometricGroup ka K l) (hg : g ∈ H)
    (V : ValuationSubring (proL ka K l)) : valuationSubringRestrict (geometricLevelField H) (valuationSubringGaloisImage g V) = valuationSubringRestrict (geometricLevelField H) V := by
  ext a
  show g.symm (a : proL ka K l) ∈ V ↔ (a : proL ka K l) ∈ V
  have : g⁻¹ • (a : proL ka K l) = a :=
    (IntermediateField.mem_fixedField_iff H _).1 a.2 g⁻¹ (H.inv_mem hg)
  rw [show g.symm (a : proL ka K l) = g⁻¹ • (a : proL ka K l) from rfl, this]

end

section
variable {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
  [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] {l : ℕ}

theorem partner_open (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l)
    (H : Subgroup (proLGeometricGroup ka₂ K₂ l)) (hH : IsOpen (H : Set (proLGeometricGroup ka₂ K₂ l))) :
    IsOpen ((imageSubgroupUnderIso al H : Subgroup (proLGeometricGroup ka₁ K₁ l)) : Set (proLGeometricGroup ka₁ K₁ l)) := by
  rw [imageSubgroupUnderIso, Subgroup.coe_map]
  exact al.toHomeomorph.isOpenMap _ hH

theorem restrict_extendedPlaceMatching_eq (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (be : proLNontrivialPlace ka₂ K₂ l ≃ proLNontrivialPlace ka₁ K₁ l)
    (hb : IsInertiaEquivariantMatching al be) (H : Subgroup (proLGeometricGroup ka₂ K₂ l)) (hH : IsKrullOpenSubgroup H)
    (V W : ValuationSubring (proL ka₂ K₂ l)) :
    valuationSubringRestrict (geometricLevelField H) V = valuationSubringRestrict (geometricLevelField H) W ↔
      valuationSubringRestrict (geometricLevelField (imageSubgroupUnderIso al H)) (extendedPlaceMatching be V) =
        valuationSubringRestrict (geometricLevelField (imageSubgroupUnderIso al H)) (extendedPlaceMatching be W) := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := exists_galoisImage_eq_of_restrict_eq H hH V W h
    rw [extendedPlaceMatching_valuationSubringGaloisImage al be hb]
    exact (valuationSubringRestrict_galoisImage (imageSubgroupUnderIso al H) (al g) (Subgroup.mem_map_of_mem al.toMulEquiv.toMonoidHom hg) _).symm
  · intro h
    obtain ⟨g', hg', he⟩ :=
      exists_galoisImage_eq_of_restrict_eq (imageSubgroupUnderIso al H) (partner_open al H hH) _ _ h
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hg'
    have he' : extendedPlaceMatching be (valuationSubringGaloisImage g V) = extendedPlaceMatching be W := by
      rw [extendedPlaceMatching_valuationSubringGaloisImage al be hb]; exact he
    rw [← (extendedPlaceMatching be).injective he']
    exact (valuationSubringRestrict_galoisImage H g hg V).symm

end

end G
end PadicSections

end
