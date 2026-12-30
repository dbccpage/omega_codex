import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.TeichmullerSubring
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Axioms
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.Main
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.LevelOne
import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.Conclusion
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Statements

namespace PadicSections
namespace G
namespace Hzk

theorem TgtFacts_holds : TgtFacts := tgtFacts_of TgtAx2_holds polynomialModelLevelOne_holds polynomialModelWordCompression_holds

theorem TgtEx_holds : KummerReductionSourceData.TgtEx := tgtEx_of TgtW_holds TgtAx2_holds TgtTr_holds TgtFacts_holds

end Hzk
end G
end PadicSections
