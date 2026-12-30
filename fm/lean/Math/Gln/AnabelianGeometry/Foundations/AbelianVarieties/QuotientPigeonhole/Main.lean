import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.Additivity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.Multiples
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.CommonImage
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.Automorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.AlgebraicIndependence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.PolynomialLemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedFields.TranscendentalElementMoved

noncomputable section

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem infinitelyManyLevelsIsomorphic_of (hFw : LevelImagesFinitelyManyEquations) (hEquivariantPointedMapAdditive : EquivariantPointedMapAdditive) (hHt : HeightStatement) (hXs : PlaceDivisorTenthStatement) (hS2 : S2) (hDv : Dv) (hS0a : S0a)
    (hS0c : S0c) (hPj : PolarDivisorStatement) : InfinitelyManyLevelsIsomorphic :=
  infinitelyManyLevelsIsomorphic_of_quotientBijection hS2
    (existsQuotientBijection_of_sameImage
      (infinitelyManyLevelsSameImage_of hFw (genericRatiosFree_of hXs) (freeFamiliesConjugate_of hXs) autPreservesGeneric_holds homogeneousRootsFinite_holds homogeneousScaling_holds hS2)
      hHt hS0a hS0c hPj (PadicSections.G.TranscendentalElementMoved.transcendental_element_moved_of hXs) hS2)
    (quotientBijectionAdditive_of_rigidity hEquivariantPointedMapAdditive hS2 hDv) (quotientBijectionAdjoint_of hHt)

end PadicSections.G.ZarhinThetaJacobians
