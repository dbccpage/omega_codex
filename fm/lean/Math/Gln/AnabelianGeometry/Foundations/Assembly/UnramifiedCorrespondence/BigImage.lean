import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.HigherDimensionalDefs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CurvesAndFunctionFields.ConstantExtension
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.Moments
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.Semisimplicity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.Part02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.Part01
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.Part03
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.BigImage
namespace PadicSections.G.FunctionFieldLanglands
open LocalSystemEquidistribution in
theorem bigImage_of_higherDimensionalFacts (h : HigherDimensionalFacts) (ks : CurveSystemFacts) (du : ProductFormulaTraceTheory.DualityForAllSystems) : TestCharactersExist := by
  obtain ⟨p, pu, ar, rs, k, -, m, -, ch, n, rp, -⟩ := h
  obtain ⟨-, av, mr, xi, -, -, o, -, li, -⟩ := ks
  exact bigMonodromy_of_hypotheses equidistributionPlaceCorrespondence_holds p pu li n ar rp m ch k rs xi o av mr du equidistributionDescent_holds CompactMatrixGroups.monodromyMoments_holds CompactMatrixGroups.semisimpleOfExactInvariants_holds CompactMatrixGroups.c8_holds CompactMatrixGroups.c7u_holds CompactMatrixGroups.c9_holds CompactMatrixGroups.monodromy_big_image_holds
end PadicSections.G.FunctionFieldLanglands
