import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrabilityPositive.Integrability
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIdentity
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.yCoreInt1_holds : ArtinGalois.EllipticWhittakerLocal.YCoreInt1 := by
  unfold ArtinGalois.EllipticWhittakerLocal.YCoreInt1
  intro F k _ _ _ _ _
  intro G m r' hmr Q ω Φ hΦ j l hj1 hj2 hj3 g
  exact ArtinGaloisProofs.CoreIntegrabilityPositiveCase.core_l1 Q m r' j g hmr hj1 (by omega) hj2 hΦ
