import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalRegularity.CompactSupport
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.PointwiseReduction
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix

theorem ArtinGalois.EllipticWhittakerLocal.yReg_holds : ArtinGalois.EllipticWhittakerLocal.YReg := by
  unfold ArtinGalois.EllipticWhittakerLocal.YReg
  intro F k _ _ _ _ _ _ _
  unfold ArtinGalois.EllipticWhittakerLocal.RegYSt
  intro G m r' h2 Q ω Φ hΦ j l hj1 hj2 hjl η _ hη2 b hb
  have hrn : r' + 1 ≤ m + 1 := by omega
  have hM : IsUnit (Q.ul (m + 1) b).det := IsUnit.of_mul_eq_one (Q.ul (m + 1) b⁻¹).det (by
    rw [← det_mul, ← ArtinGaloisProofs.InertOrbitalIntegrability.jj.ul_mul_of_le Q hrn, mul_nonsing_inv _ hb, ArtinGaloisProofs.InertOrbitalIntegrability.jj.ul_one_of_le Q hrn, det_one])
  exact ArtinGaloisProofs.a5y_reg.reg_core Q (n := m + 1) (r := r' + 1) (j := j) (L := l + 1) (by omega) (by omega) h2 hj2 hj1 hΦ
    hη2 (Q.ul (m + 1) b) hM
