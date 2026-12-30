import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.CoveringPart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.CoveringPart04

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem isCoveringMap_Wc_of_fibres (W : ℍ → V → ℂ) (hA : PillowcaseCoordinate W) (hB : PillowcaseLambda W) (K : Type) [Finite K]
    (hf : ∀ x y : X K, PillowcaseConfigurationMap W hA K x = PillowcaseConfigurationMap W hA K y ↔ ∃ g s t, IsDeckRelated x y g s t)
    (hs : Function.Surjective (PillowcaseConfigurationMap W hA K)) (hc : PathConnectedSpace (X K)) :
    IsCoveringMap (PillowcaseConfigurationMap W hA K) := by
  refine isCoveringMap_of_fibres_transitive (PillowcaseConfigurationMap W hA K).continuous (isOpenMap_Wc W hA hB K) hs (fun x => ?_) fun x y h => ?_
  · obtain ⟨U, hU, h⟩ := exists_nhds_eq_of_isDeckRelated x
    refine ⟨U, hU, fun y hy z hz e => ?_⟩
    obtain ⟨g, s, t, d⟩ := (hf y z).1 e
    exact h y hy z hz g s t d
  · obtain ⟨g, s, t, d⟩ := (hf x y).1 h
    obtain ⟨φ, c, e, e'⟩ := exists_continuous_deck_of_isDeckRelated d
    exact ⟨φ, c, fun z => ((hf _ _).2 ⟨g, s, t, e z⟩).symm, e'⟩

end PadicSections.GrothendieckTeichmullerTheory.R
