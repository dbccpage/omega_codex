import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.TargetDigitWords
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.TargetWords
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.SourceAssembly
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.SourceTwist
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.IntegralRoots
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.NormBound
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.MatrixRoots

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

theorem fixedWordsExistence_of_srcB (h0 : IdempotentCornerMaps.S0) (hR : Hzk.R1c) (hB : SourceMatrixBound) : WittIntegralReciprocalRoots.FixedWordsExistence :=
  fixedWordsExistence_of2 targetSumsNearPowerBounded_holds (targetIdempotentWordExists_of_model h0 hR) (sourceWordBoundsWithConstant_of_matrix_twist (hSrcMat_of hMatRoots_holds hB) hSrcTw_holds)
    hNorm_holds

end WordOperatorStatements
end G
end PadicSections
