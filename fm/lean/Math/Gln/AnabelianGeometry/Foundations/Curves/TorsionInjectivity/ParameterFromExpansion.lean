import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Ultrametric
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.UltrametricStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.FixedDivisibleClassesFinite
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.FixedClassesStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.EmbeddingValuationRing
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TorsionInjectivity.ParameterFromValues
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Parts.Part01

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V PadicSections.G.V

theorem exists_vanishing_discParameter_of_expansion (hLift : RegularFunctionLiftsToDisc) (hDisc : Api_Disc5G.{0})
    {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (hC : ClosedRk1G E O) (hk : PerfectField (IsLocalRing.ResidueField O))
    (G : GoodRed E O F Fb) (hND : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (V : HPlace E F)
    (hV : V.deg = 1) :
    ∃ t : F, t ∈ G.discRing2 (G.redPt2 h V hV) ∧
      IsUnif (G.redPt2 h V hV) (G.red t) ∧ IsValueAtPlace V t 0 := by
  refine exists_vanishing_discParameter_of_value hLift hC hk G hND h V hV fun t ht htu => ?_
  have hW1 : (G.redPt2 h V hV).deg = 1 := (h V hV).1.choose_spec.2
  have hRA : G.RedAt V (G.redPt2 h V hV) := (h V hV).1.choose_spec.1
  obtain ⟨c, hc⟩ := TowResRd_val V hV (ht.2.2 V hRA)
  obtain ⟨io, hio, -⟩ := hDisc E O F Fb hC hk G hND _ hW1 t ht htu
  obtain ⟨hcO, hc1, -⟩ := hio.2.2.2.1 V hV hRA c hc
  exact ⟨c, hcO, hc1, hc⟩

end Z
end G
end PadicSections
