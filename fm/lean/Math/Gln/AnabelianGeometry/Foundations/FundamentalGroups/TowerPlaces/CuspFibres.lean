import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.TrivialValuation
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem ptCuspB_res_ne_top (hA : Algebra.IsAlgebraic L A) (N : Subgroup (towerGaloisGroup₂ k L A l S))
    (W : towerPlace k L A l S) : ptCuspA_res N W ≠ ⊤ := by
  haveI : Algebra.IsAlgebraic (towerLayerField N) (twT k L A l S) := by
    refine ⟨fun a => ?_⟩
    have h1 : IsAlgebraic L (a : A) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic L a := (IntermediateField.isAlgebraic_iff (x := a)).2 h1
    exact h2.tower_top (towerLayerField N)
  intro h
  apply W.2.1
  apply ptCuspDown_top (K := towerLayerField N)
  intro x
  have : x ∈ ptCuspA_res N W := by rw [h]; exact ValuationSubring.mem_top _
  exact this

def towerPlaceRestrictLayer (hA : Algebra.IsAlgebraic L A) (N : Subgroup (towerGaloisGroup₂ k L A l S))
    (W : towerPlace k L A l S) : @HPlace k (towerLayerField N) _ _ (layerConstantAlgebra N) :=
  ⟨ptCuspA_res N W, fun c => W.2.2 c, ptCuspB_res_ne_top hA N W⟩

theorem ptCuspB_surj (N : Subgroup (towerGaloisGroup₂ k L A l S)) (V : @HPlace k (towerLayerField N) _ _ (layerConstantAlgebra N)) :
    ∃ W : towerPlace k L A l S, ptCuspA_res N W = V.1 := by
  letI := layerConstantAlgebra N
  obtain ⟨U, hU⟩ := PadicSections.K.S3SpecCut.pointExtensionExists_holds (towerLayerField N) (twT k L A l S) V.1
  refine ⟨⟨U, fun h => V.2.2 ?_, fun c => ?_⟩, hU⟩
  · rw [← hU, h]
    ext x
    simp
  · have h1 : (algebraMap k (towerLayerField N) c : towerLayerField N) ∈ V.1 := V.2.1 c
    rw [← hU] at h1
    exact h1

theorem ptCuspB_fiber (hG : IsGalois L (twT k L A l S)) (N : Subgroup (towerGaloisGroup₂ k L A l S))
    (hN : IsOpen (N : Set (towerGaloisGroup₂ k L A l S))) (W W' : towerPlace k L A l S)
    (h : ptCuspA_res N W = ptCuspA_res N W') : ∃ n ∈ N, W' = ptCuspA_act n W := by
  haveI := hG
  haveI : IsGalois (towerLayerField N) (twT k L A l S) := IsGalois.tower_top_of_isGalois L (towerLayerField N) _
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main (towerLayerField N) (twT k L A l S) inferInstance W.1 W'.1
    (fun a => SetLike.ext_iff.1 h a)
  let g : towerGaloisGroup₂ k L A l S := σ.restrictScalars L
  have hg : g ∈ N := by
    have hcl : IsClosed (N : Set (towerGaloisGroup₂ k L A l S)) := N.isClosed_of_isOpen hN
    have e := InfiniteGalois.fixingSubgroup_fixedField (⟨N, hcl⟩ : ClosedSubgroup (towerGaloisGroup₂ k L A l S))
    have : g ∈ (IntermediateField.fixedField N).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact σ.commutes ⟨x, hx⟩
    rw [e] at this
    exact this
  refine ⟨g, hg, Subtype.ext ?_⟩
  ext a
  rw [ptCuspA_mem_act]
  have := hσ (σ.symm a)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this

end G
end PadicSections

end
