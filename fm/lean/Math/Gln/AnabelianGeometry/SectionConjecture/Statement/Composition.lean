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
import Gln.AnabelianGeometry.SectionConjecture.Completions.DecompositionAndInertia
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.ChangeOfConstants
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.CuspsAndCentre
import Gln.AnabelianGeometry.SectionConjecture.MovingPointSpecialisation.Main
import Gln.AnabelianGeometry.SectionConjecture.CuspInertia.Main
import Gln.AnabelianGeometry.SectionConjecture.ExtensionOfASection.Main
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.LocalPoints
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.SectionFixesOnePlace
import Gln.AnabelianGeometry.SectionConjecture.Hurwitz.Main
import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.Main

set_option autoImplicit false

namespace SectionsAndComplements.FunctionField₂

theorem fieldForm_of (hRR : RiemannRochStatement) (hCa : Canon) (hRE : RiemannExistenceStatement) (hH : MochizukiHomTheorem) (hP : P) (hL : LocalToGlobalReciprocityLaw) : FieldForm :=
  have hBa := basics hRR
  have hHu := hurwitz_of_canon hRR hBa hCa
  have h1 := i1 hRR hBa i0
  have hR3 := specialisation_infinite_of_finite hBa (r2 hRR hHu hBa (bertini hRR) i0 h1 (UnramifiedSpecialisation.r1 hRR hHu hBa i0 h1))
  have hG := AlmostAllGoodReduction.good_reduction_almost_all_valuations hRR hBa i0 h1 constExt
  have hB := change_of_constants_bijective hRE profinite_surface_group_properties maximal_unramified_outside_properties constExt hG hRR
  have hM := SurfaceGroups₃.nonabelian_centreFree_cusps_of_riemannExistence hRE profinite_surface_group_properties maximal_unramified_outside_properties constExt hRR hBa
  have hPt := pt_of hP hM hB maximal_unramified_outside_properties constExt completion_decomposition_inertia
  end_holds hL hH (exists_extension_of_section (sp hRR hR3 hG hB hRE profinite_surface_group_properties maximal_unramified_outside_properties constExt h1) hM hRE maximal_unramified_outside_properties constExt hRR) hPt
    (fr_of hPt (cu hR3 hG maximal_unramified_outside_properties constExt i0 h1) profinite_surface_group_properties completion_decomposition_inertia constExt) hM profinite_surface_group_properties completion_decomposition_inertia constExt maximal_unramified_outside_properties

end SectionsAndComplements.FunctionField₂

theorem SectionsAndComplements.sectionConjecture_of (hRR : FunctionField₂.RiemannRochStatement) (hCa : FunctionField₂.Canon) (hRE : FunctionField₂.RiemannExistenceStatement) (hH : FunctionField₂.MochizukiHomTheorem) (hP : FunctionField₂.P) (hL : FunctionField₂.LocalToGlobalReciprocityLaw) :
    SectionConjecture :=
  SchemesToFields.sectionConjecture_of_fieldForm (FunctionField₂.fieldForm_of hRR hCa hRE hH hP hL)
