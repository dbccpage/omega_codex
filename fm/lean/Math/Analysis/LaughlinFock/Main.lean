import Mathlib
import Analysis.LaughlinFock.Assembly
import Analysis.LaughlinFock.Certificate01
import Analysis.LaughlinFock.Certificate02
import Analysis.LaughlinFock.Certificate03
import Analysis.LaughlinFock.Certificate04
import Analysis.LaughlinFock.Certificate05
import Analysis.LaughlinFock.Certificate06
import Analysis.LaughlinFock.Certificate07
import Analysis.LaughlinFock.Certificate08
import Analysis.LaughlinFock.Certificate09
import Analysis.LaughlinFock.Certificate10
import Analysis.LaughlinFock.Certificate11
import Analysis.LaughlinFock.Certificate12
import Analysis.LaughlinFock.Certificate13
import Analysis.LaughlinFock.Certificate14
import Analysis.LaughlinFock.Certificate15
import Analysis.LaughlinFock.Certificate16
import Analysis.LaughlinFock.Certificate17
import Analysis.LaughlinFock.Certificate18
import Analysis.LaughlinFock.Certificate19
import Analysis.LaughlinFock.Certificate20
import Analysis.LaughlinFock.Certificate21
import Analysis.LaughlinFock.Certificate22
import Analysis.LaughlinFock.Certificate23
import Analysis.LaughlinFock.IntegerCompression
import Analysis.LaughlinFock.ThreeCertificate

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
