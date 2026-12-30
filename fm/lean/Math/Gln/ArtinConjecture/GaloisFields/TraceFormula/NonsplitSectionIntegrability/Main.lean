import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrability.Integrability
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.yCoreInt_holds : ArtinGalois.EllipticWhittakerLocal.YCoreInt := by
  unfold ArtinGalois.EllipticWhittakerLocal.YCoreInt
  intro F k _ _ _ _ _
  intro G m r' hmr Q ω Φ hΦ j hj1 hj2 g
  exact ArtinGaloisProofs.CoreIntegrability.core_l Q m r' j g hmr hj1 hj2 hΦ
