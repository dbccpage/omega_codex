import analysis.triangular.certificate.ResidualMinus00
import analysis.triangular.certificate.ResidualMinus01
import analysis.triangular.certificate.ResidualMinus02
import analysis.triangular.certificate.ResidualMinus03
import analysis.triangular.certificate.ResidualMinus04
import analysis.triangular.certificate.ResidualMinus05
import analysis.triangular.certificate.ResidualMinus06
import analysis.triangular.certificate.ResidualMinus07
import analysis.triangular.certificate.ResidualMinus08
import analysis.triangular.certificate.ResidualMinus09
import analysis.triangular.certificate.ResidualMinus10
import analysis.triangular.certificate.ResidualMinus11
import analysis.triangular.certificate.ResidualMinus12
import analysis.triangular.certificate.ResidualMinus13
import analysis.triangular.certificate.ResidualMinus14
import analysis.triangular.certificate.ResidualMinus15
import analysis.triangular.certificate.ResidualMinus16
import analysis.triangular.certificate.ResidualMinus17
import analysis.triangular.certificate.ResidualMinus18
import analysis.triangular.certificate.ResidualMinus19

namespace OAI

namespace AtomicTriangular.FiniteCertificate.AtomicMatrix
open AtomicTriangular.Interval

theorem residualMinus_bound (j : Fin 20) :
    matrixColBound (residual 1) j ≤ minusEpsilonNumerator := by
  fin_cases j
  · exact residualMinus00_bound
  · exact residualMinus01_bound
  · exact residualMinus02_bound
  · exact residualMinus03_bound
  · exact residualMinus04_bound
  · exact residualMinus05_bound
  · exact residualMinus06_bound
  · exact residualMinus07_bound
  · exact residualMinus08_bound
  · exact residualMinus09_bound
  · exact residualMinus10_bound
  · exact residualMinus11_bound
  · exact residualMinus12_bound
  · exact residualMinus13_bound
  · exact residualMinus14_bound
  · exact residualMinus15_bound
  · exact residualMinus16_bound
  · exact residualMinus17_bound
  · exact residualMinus18_bound
  · exact residualMinus19_bound

end AtomicTriangular.FiniteCertificate.AtomicMatrix

end OAI
