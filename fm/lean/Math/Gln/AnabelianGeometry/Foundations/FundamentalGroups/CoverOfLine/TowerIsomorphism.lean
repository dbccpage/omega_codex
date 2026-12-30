import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.PlaceCorrespondence
import Gln.AnabelianGeometry.Foundations.Families.TowerTransport.TowerIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

variable {k k1 : Type} [Field k] [Field k1] [IsAlgClosed k]

theorem exists_towerEquiv_coe_eq (l : ℕ) (hl : l.Prime) (hl0 : (l : k) ≠ 0) {n n1 : ℕ} (b : Fin n → Option k)
    (b1 : Fin n1 → Option k1) (th : k1 ≃+* k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z}))
    (h1 : ∀ j, ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      twOverSet k (RatFunc k) (ptS b) _ W.1 ∧ hasValueAtValuationRing l b z W.1 (Option.map th (b1 j)))
    (h2 : ∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      twOverSet k (RatFunc k) (ptS b) _ W.1 → ∃ j, hasValueAtValuationRing l b z W.1 (Option.map th (b1 j))) :
    ∃ Th : MarkedLineTower l b1 ≃+* MarkedLineTower l b, ∀ x : MarkedLineTower l b1,
      ((Th x : MarkedLineTower l b) : AlgebraicClosure (RatFunc k)) = lineCoverAlgClosureEquiv l b th z ht (x : AlgebraicClosure (RatFunc k1)) := by
  letI := layerConstantAlgebra (lineCoverFixingSubgroup l b z)
  letI := layerAmbientAlgebra (lineCoverFixingSubgroup l b z)
  obtain ⟨e, he⟩ := TowerImageFieldTransport.exists_tower_ringEquiv th (ratFuncEquivFixedField l b th z ht) (lineCoverAlgClosureEquiv l b th z ht)
    (fieldIso_hk l b th z ht) (closureIso_hA l b th z ht) l (ptS b1) (layerPlaces₂ (lineCoverFixingSubgroup l b z))
    (lineCover_hS l b b1 th z ht h1) (lineCover_hS' l b b1 th z ht h2)
  have hB : twBase k (RatFunc k) (AlgebraicClosure (RatFunc k)) l :=
    ⟨inferInstance, RatFuncLinearPrimes.isFunField, inferInstance, inferInstance, hl, hl0⟩
  have hL := twLayer k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b) hB (lineCoverFixingSubgroup l b z)
    (lineCoverFixingSubgroup_open l b z)
  have hEq : (twT k (towerLayerField (lineCoverFixingSubgroup l b z)) (AlgebraicClosure (RatFunc k)) l
      (layerPlaces₂ (lineCoverFixingSubgroup l b z))).toSubfield = (MarkedLineTower l b).toSubfield := by
    ext y; exact hL y
  exact ⟨e.trans (RingEquiv.subfieldCongr hEq), fun x => he x⟩

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
