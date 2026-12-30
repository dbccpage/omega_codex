import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.EigenspaceDimension

noncomputable section

namespace PadicSections.G.ThetaVarieties
open PadicSections.G.HeisenbergRepresentation

theorem heisenbergEigenspaceStatement_holds : HeisenbergEigenspaceStatement := by
  apply heisenbergEigenspace_of_clauses
  · intro k G V _ _ _ _ _ _ _ e T hy W hW
    exact PadicSections.G.HeisenbergEigenspaces.sup_top hy W hW
  · intro k G V _ _ _ _ _ _ _ e T hy W hW α hα
    exact PadicSections.G.HeisenbergDimension.dim hy W hW α hα
  · intro k G V _ _ _ _ _ _ _ e T hy W hW α _ b
    exact PadicSections.G.HeisenbergEigenspaces.map_simultaneousEigenspace hy W α b
  · intro k G V _ _ _ _ _ _ _ e T hy W hW α hα α' hα'
    exact PadicSections.G.HeisenbergEigenTransitivity.trans hy W α hα α' hα'
  · intro k G V _ _ _ _ _ _ _ e T hy W hW α hα U hU hUs
    exact PadicSections.G.HeisenbergEigenspaceIrreducible.irred hy W α hα U hU hUs

end PadicSections.G.ThetaVarieties
