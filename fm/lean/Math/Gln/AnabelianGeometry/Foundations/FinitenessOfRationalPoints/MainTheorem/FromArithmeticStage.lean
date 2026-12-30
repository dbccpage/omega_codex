import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FromStages
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.FromRankThree

namespace PadicSections
namespace B

theorem pureGroupTheorem_of_compactness_of_surfaceWords (hLim : ConjugateOfConjugateModFiltration.{0, 0}) (hMag : PadicSections.MagnusFiltration.RankThreeSurfaceWords) : ThmCPure :=
  pure_group_theorem_of_rank_three rankThreeCocycleTheorem_holds hLim (magnus_surfaceGroupWordData_of_rankThreeSurfaceWords hMag)

theorem rationalPointsFinite_of_innerNonscalar_of_arithShape (hLim : ConjugateOfConjugateModFiltration.{0, 0}) (hMag : PadicSections.MagnusFiltration.RankThreeSurfaceWords)
    (h93b : InnerNonscalarWeakOdd) (hA : ArithShape InnerModuleDataWeakOdd) : FunctionFieldFinitelyManyPoints.{0} :=
  rationalPointsFinite_of_surfaceWords_of_arithShape pure_group_theorem_of_rank_three hLim hMag h93b hA

end B
end PadicSections
