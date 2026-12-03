import Mathlib
import analysis.laughlin_fock.Assembly
import analysis.laughlin_fock.Certificate01
import analysis.laughlin_fock.Certificate02
import analysis.laughlin_fock.Certificate03
import analysis.laughlin_fock.Certificate04
import analysis.laughlin_fock.Certificate05
import analysis.laughlin_fock.Certificate06
import analysis.laughlin_fock.Certificate07
import analysis.laughlin_fock.Certificate08
import analysis.laughlin_fock.Certificate09
import analysis.laughlin_fock.Certificate10
import analysis.laughlin_fock.Certificate11
import analysis.laughlin_fock.Certificate12
import analysis.laughlin_fock.Certificate13
import analysis.laughlin_fock.Certificate14
import analysis.laughlin_fock.Certificate15
import analysis.laughlin_fock.Certificate16
import analysis.laughlin_fock.Certificate17
import analysis.laughlin_fock.Certificate18
import analysis.laughlin_fock.Certificate19
import analysis.laughlin_fock.Certificate20
import analysis.laughlin_fock.Certificate21
import analysis.laughlin_fock.Certificate22
import analysis.laughlin_fock.Certificate23
import analysis.laughlin_fock.IntegerCompression
import analysis.laughlin_fock.ThreeCertificate

namespace OAI

/-! Main. -/
noncomputable section
namespace LaughlinFock
open scoped BigOperators Matrix ComplexOrder

 

theorem certificate_four (D : ℕ) (hD : 1 ≤ D) (hD' : D ≤ 23) :
    (planarFourGram D * planarFourComparison certificateRows (3/10^6) D *
      planarFourGram D).PosSemidef := by
  apply planar_certificate_of_integer D
  interval_cases D
  · exact integer_certificate_1
  · exact integer_certificate_2
  · exact integer_certificate_3
  · exact integer_certificate_4
  · exact integer_certificate_5
  · exact integer_certificate_6
  · exact integer_certificate_7
  · exact integer_certificate_8
  · exact integer_certificate_9
  · exact integer_certificate_10
  · exact integer_certificate_11
  · exact integer_certificate_12
  · exact integer_certificate_13
  · exact integer_certificate_14
  · exact integer_certificate_15
  · exact integer_certificate_16
  · exact integer_certificate_17
  · exact integer_certificate_18
  · exact integer_certificate_19
  · exact integer_certificate_20
  · exact integer_certificate_21
  · exact integer_certificate_22
  · exact integer_certificate_23

 

theorem thm_fock (γ : ℝ) (_hγ : 0 < γ) (hγStar : γ < gammaStar) :
    ∃ Qγ : ℤ, 1 ≤ Qγ ∧ ∀ Q : ℤ, Qγ ≤ Q → FockInequality Q.toNat γ := by
  exact integer_threshold_of_certificates_le certificateRows certificateEta_le
    certificate_three certificate_four γ hγStar

end LaughlinFock
end

end OAI
