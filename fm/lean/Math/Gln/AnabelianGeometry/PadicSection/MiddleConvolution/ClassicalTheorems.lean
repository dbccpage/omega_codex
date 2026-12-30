import Gln.AnabelianGeometry.SectionConjecture.Places.Basic
import Gln.AnabelianGeometry.SectionConjecture.Places.Bertini
import Gln.AnabelianGeometry.SectionConjecture.GaussValuation.Extensions
import Gln.AnabelianGeometry.SectionConjecture.GenusInequality.SpecialisationOfPlaces
import Gln.AnabelianGeometry.SectionConjecture.Specialisation.Unramified
import Gln.AnabelianGeometry.SectionConjecture.Specialisation.OneBranchPoint
import Gln.AnabelianGeometry.SectionConjecture.Specialisation.InfiniteExtensions
import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.ExtensionOfPlaces
import Gln.AnabelianGeometry.SectionConjecture.GoodReduction.AlmostAllValuations
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.MaximalUnramified
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.HopfProperty
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.ChangeOfConstants
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.CuspsAndCentre
import Gln.AnabelianGeometry.SectionConjecture.MovingPointSpecialisation.Main
import Gln.AnabelianGeometry.SectionConjecture.Hurwitz.Main
import Gln.AnabelianGeometry.PadicSection.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

class CurveTheory : Prop where
  riemannRoch : RiemannRochStatement
  canonical : Canon
  riemannExistence : RiemannExistenceStatement

namespace CurveTheory
variable [CurveTheory]

theorem places : Basics := basics riemannRoch

theorem hurwitz : Hurwitz := hurwitz_of_canon riemannRoch places canonical

theorem genusInequality : I1 := i1 riemannRoch places i0

theorem reductionOfCovers : R3 :=
  specialisation_infinite_of_finite places (r2 riemannRoch hurwitz places (bertini riemannRoch) i0 genusInequality
    (UnramifiedSpecialisation.r1 riemannRoch hurwitz places i0 genusInequality))

theorem goodReduction : G := AlmostAllGoodReduction.good_reduction_almost_all_valuations riemannRoch places i0 genusInequality constExt

theorem changeOfConstants : B := change_of_constants_bijective riemannExistence profinite_surface_group_properties maximal_unramified_outside_properties constExt goodReduction riemannRoch

theorem surfaceGroups : M := SurfaceGroups₃.nonabelian_centreFree_cusps_of_riemannExistence riemannExistence profinite_surface_group_properties maximal_unramified_outside_properties constExt riemannRoch places

theorem specialisation : GrothendieckSpecialisation :=
  sp riemannRoch reductionOfCovers goodReduction changeOfConstants riemannExistence profinite_surface_group_properties maximal_unramified_outside_properties constExt
    genusInequality

end CurveTheory

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
