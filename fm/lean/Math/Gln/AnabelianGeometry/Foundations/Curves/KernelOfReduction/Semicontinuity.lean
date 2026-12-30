import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.LiftRiemannRochSpace

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

theorem riemannRochDimSemicontinuity_of_inclusion (hDim : K.RCore0_DimRed.{0}) (hModuleSystemIntoStatement : K.RiemannRochReductionInclusion.{0}) :
    RiemannRochDimSemicontinuity := by
  intro E _ O F _ _ Fb _ _ hC hP G hN h D hD
  have hfinL : FiniteDimensional E (LSp D) := (G.genus_F.1 D).1
  have hfinLb : FiniteDimensional (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D)) :=
    (G.isGenus_reduction.1 _).1
  have hle : K.ReductionSpan G (LSp D) ≤ LSp (G.redDiv2 h D) := by
    unfold K.ReductionSpan
    rw [Submodule.span_le]
    rintro _ ⟨f, ⟨hfL, hfA⟩, rfl⟩
    exact hModuleSystemIntoStatement E O F Fb hC hP G hN h D hD f hfL hfA
  rw [← hDim E O F Fb hC.1 G hN (LSp D) hfinL]
  exact Submodule.finrank_mono hle

end V
end G
end PadicSections
