import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.CharacterPartsFiniteGroup

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem ramanujanDecomposition_odC (h : RamanujanPartCartierDecomposition) : OdC := by
  intro p k Ω _ _ _ hp hU l _ hl C Cm hC hCm Δ G _ _
  exact h p k Ω hp hU l hl C Cm hC hCm Δ G

end PadicSections.G.Mv
