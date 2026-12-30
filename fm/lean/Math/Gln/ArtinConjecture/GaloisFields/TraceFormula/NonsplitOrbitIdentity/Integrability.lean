import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitIdentity.JointIntegrability
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.orbitUnionIntegrableAllFields_holds : ArtinGalois.EllipticWhittakerLocal.OrbitUnionIntegrableAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.OrbitUnionIntegrableAllFields
  intro F k _ _ _ _ _ G m r' hmr Q ω Ψ hΨ j l hrj hjm hjl g
  exact ArtinGaloisProofs.IteratedOrbitIntegrability.integ Q (by omega) hmr hrj hjm (l + 1) (by omega) hjl hΨ g
