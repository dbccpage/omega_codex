import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.FixedFieldStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionLayer.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2R4HeartFree_of (hR : MovesRingsOffDecompositionClosure) : FixedFieldGaloisActsFreelyOnRings := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hs S hC hG O hO hIn N hN h σ hσ u hu heq
  haveI : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  haveI : Normal N (twT k₁ L A l (Set.range S)) := Normal.tower_top_of_normal L N _
  let τ0 := σ.liftNormal (twT k₁ L A l (Set.range S))
  let τ : towerGaloisGroup₂ k₁ L A l (Set.range S) := τ0.restrictScalars L
  have hτ : ∀ x : IntermediateField.extendScalars h, τ (algebraMap (IntermediateField.extendScalars h) _ x) = algebraMap (IntermediateField.extendScalars h) _ (σ x) := fun x =>
    AlgEquiv.liftNormal_commutes σ _ x
  have hτN : τ ∈ grdOneH N := by
    rw [grdOneH, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact τ0.commutes ⟨x, hx⟩
  have hτK : τ ∉ (grdOne2R4HeartStmts_K (l := l) O N).topologicalClosure := by
    intro hmem
    have hcl : (grdOne2R4HeartStmts_K (l := l) O N).topologicalClosure ≤ IntermediateField.fixingSubgroup (IntermediateField.fixedField (grdOne2R4HeartStmts_K (l := l) O N)) := by
      apply Subgroup.topologicalClosure_minimal
      · intro k hk
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        exact (IntermediateField.mem_fixedField_iff _ _).1 hx k hk
      · exact InfiniteGalois.fixingSubgroup_isClosed _
    have hfix := hcl hmem
    rw [IntermediateField.mem_fixingSubgroup_iff] at hfix
    apply hσ
    ext x
    have hx : (algebraMap (IntermediateField.extendScalars h) (twT k₁ L A l (Set.range S)) x) ∈ IntermediateField.fixedField (grdOne2R4HeartStmts_K (l := l) O N) :=
      (IntermediateField.mem_extendScalars h).1 x.2
    have := hfix _ hx
    rw [hτ] at this
    simpa [IntermediateField.algebraMap_apply] using this
  obtain ⟨W, hW⟩ := ptAvgVal_ext (F := IntermediateField.extendScalars h) (E := twT k₁ L A l (Set.range S)) u
  have hWO : TowerValuationLiesOver O W := by
    intro c
    rw [← hu c, ← hW]
    rfl
  obtain ⟨y, hy, hne⟩ := hR hPic p l n g hp hl hpl k₁ L A hs S hC hG O hO hIn N hN _ rfl τ hτN hτK W hWO
  apply hne
  have hyE : y ∈ IntermediateField.extendScalars h := (IntermediateField.mem_extendScalars h).2 hy
  have e1 := congrArg (fun v : ValuationSubring (IntermediateField.extendScalars h) => (⟨y, hyE⟩ : IntermediateField.extendScalars h) ∈ v) heq
  rw [← hW] at e1
  have e2 : τ y = algebraMap (IntermediateField.extendScalars h) (twT k₁ L A l (Set.range S)) (σ ⟨y, hyE⟩) := hτ ⟨y, hyE⟩
  rw [e2]
  have e3 := Iff.of_eq e1
  simp only [ValuationSubring.mem_comap] at e3
  exact e3

end G
end PadicSections
