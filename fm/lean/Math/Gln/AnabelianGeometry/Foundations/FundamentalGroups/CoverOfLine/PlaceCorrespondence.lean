import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.Values
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.RootsOfUnityResidues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

variable {k k1 : Type} [Field k] [Field k1] [IsAlgClosed k]

theorem valuationSubring_comap_comap_symm₃ {F E : Type} [Field F] [Field E] (e : F ≃+* E) (Q : ValuationSubring E) :
    (Q.comap (e : F →+* E)).comap (e.symm : E →+* F) = Q := by
  ext x
  simp [ValuationSubring.mem_comap]

variable (l : ℕ) {n n1 : ℕ} (b : Fin n → Option k) (b1 : Fin n1 → Option k1) (th : k1 ≃+* k)
    (z : MarkedLineTower l b) (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z}))

theorem ratFuncToTower_comap (W : ValuationSubring (MarkedLineTower l b)) :
    (W.comap (IntermediateField.fixedField (lineCoverFixingSubgroup l b z)).val.toRingHom).comap
      ((ratFuncEquivFixedField l b th z ht : RatFunc k1 →+* towerLayerField (lineCoverFixingSubgroup l b z))) =
      W.comap (ratFuncToTower l b th z ht) := rfl

theorem lineCover_hS
    (h1 : ∀ j, ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      twOverSet k (RatFunc k) (ptS b) _ W.1 ∧ hasValueAtValuationRing l b z W.1 (Option.map th (b1 j))) :
    letI := layerConstantAlgebra (lineCoverFixingSubgroup l b z)
    ∀ V : ValuationSubring (RatFunc k1), (∃ P ∈ ptS b1, P.1 = V) →
      ∃ P' ∈ layerPlaces₂ (lineCoverFixingSubgroup l b z),
        P'.1 = V.comap ((ratFuncEquivFixedField l b th z ht).symm : towerLayerField (lineCoverFixingSubgroup l b z) →+* RatFunc k1) := by
  letI := layerConstantAlgebra (lineCoverFixingSubgroup l b z)
  rintro V ⟨P, ⟨j, hPj⟩, rfl⟩
  obtain ⟨W, ⟨V0, hV0, hWV0⟩, hWv⟩ := h1 j
  let Q : ValuationSubring (towerLayerField (lineCoverFixingSubgroup l b z)) :=
    W.1.comap (IntermediateField.fixedField (lineCoverFixingSubgroup l b z)).val.toRingHom
  have hW : ∀ c : k, cM l b c ∈ W.1 := W.2.2
  obtain ⟨hc1, hne1⟩ := comap_place_isPlace_of_value l b th z ht W.1 hW (b1 j) hWv
  let P1 : HPlace k1 (RatFunc k1) := ⟨W.1.comap (ratFuncToTower l b th z ht), hc1, hne1⟩
  have hP1 : OverPt (b1 j) P1 := (hasValueAtValuationRing_over l b th z ht W.1 P1 rfl (b1 j)).2 hWv
  have hEq : P1 = P := place_eq_of_overPt (b1 j) P1 P hP1 hPj
  have hQ : Q.comap ((ratFuncEquivFixedField l b th z ht : RatFunc k1 →+* towerLayerField (lineCoverFixingSubgroup l b z))) = P.1 := by
    rw [← hEq]; rfl
  have hQ' : Q = P.1.comap ((ratFuncEquivFixedField l b th z ht).symm : towerLayerField (lineCoverFixingSubgroup l b z) →+* RatFunc k1) := by
    rw [← hQ, valuationSubring_comap_comap_symm₃]
  refine ⟨⟨Q, fun c => hW c, fun htop => ?_⟩, ⟨V0, hV0, ?_⟩, hQ'⟩
  · apply P.2.2
    rw [← hQ, htop]
    ext x; simp
  · rw [← hWV0]; rfl

theorem lineCover_hS'
    (h2 : ∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      twOverSet k (RatFunc k) (ptS b) _ W.1 → ∃ j, hasValueAtValuationRing l b z W.1 (Option.map th (b1 j))) :
    letI := layerConstantAlgebra (lineCoverFixingSubgroup l b z)
    ∀ V : ValuationSubring (towerLayerField (lineCoverFixingSubgroup l b z)), (∃ P ∈ layerPlaces₂ (lineCoverFixingSubgroup l b z), P.1 = V) →
      ∃ P' ∈ ptS b1, P'.1 = V.comap ((ratFuncEquivFixedField l b th z ht : RatFunc k1 →+* towerLayerField (lineCoverFixingSubgroup l b z))) := by
  letI := layerConstantAlgebra (lineCoverFixingSubgroup l b z)
  rintro V ⟨P, ⟨V0, hV0, hPV0⟩, rfl⟩
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₆ (IntermediateField.fixedField (lineCoverFixingSubgroup l b z)).val.toRingHom P.1
  have hc : ∀ c : k, cM l b c ∈ W := fun c => by
    exact (map_mem_iff_of_comap_eq _ hW (algebraMap k (towerLayerField (lineCoverFixingSubgroup l b z)) c)).2 (P.2.1 c)
  have hne : W ≠ ⊤ := fun htop => P.2.2 (by rw [← hW, htop]; ext x; simp)
  let W' : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b) := ⟨W, hne, hc⟩
  have hov : twOverSet k (RatFunc k) (ptS b) _ W'.1 := ⟨V0, hV0, by rw [← hPV0, ← hW]; rfl⟩
  obtain ⟨j, hj⟩ := h2 W' hov
  obtain ⟨hc1, hne1⟩ := comap_place_isPlace_of_value l b th z ht W hc (b1 j) hj
  let P1 : HPlace k1 (RatFunc k1) := ⟨W.comap (ratFuncToTower l b th z ht), hc1, hne1⟩
  have hP1 : OverPt (b1 j) P1 := (hasValueAtValuationRing_over l b th z ht W P1 rfl (b1 j)).2 hj
  refine ⟨P1, ⟨j, hP1⟩, ?_⟩
  show W.comap (ratFuncToTower l b th z ht) = _
  rw [← ratFuncToTower_comap, hW]

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
