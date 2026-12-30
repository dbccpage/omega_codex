import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part23

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem functionAlgebraImplication2_holds : galoisActionStatement5 := by
  intro hCn hNf hV0 I _
  refine ⟨?_, (hCn I).2.1⟩
  by_cases hI : ∃ i0 k0 : I, i0 ≠ k0
  · obtain ⟨i0, k0, hik⟩ := hI
    obtain ⟨ν, hν⟩ := hNf I i0 k0 hik
    exact hV0 (M I) {i : I // i ≠ i0 ∧ i ≠ k0} {p : I × I // p.1 ≠ p.2} (NormalFormFreeCoord i0 k0 ν)
      (NormalFormDifferencePoly i0 k0) (ModuliFunctionAlgebra I) (isEmbedding_normalFormFreeCoord i0 k0 ν hν) (range_normalFormFreeCoord i0 k0 hik ν hν)
      (moduliFunctions_eq_adjoin_generators i0 k0 hik ν hν)
  · push Not at hI
    have : Subsingleton I := ⟨hI⟩
    exact isVar_moduliFunctionAlgebra_of_subsingleton hV0 I

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
