import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.BlockEntries
import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.MeasurePreserving
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QL G}

theorem theta_holds : OrbitSectionsMeasurePreserving (F := F) (k := k) := by
  intro G m r' h2r Q j l hrj hjn hL x
  have h : r' + 1 ≤ m + 1 := by omega
  obtain ⟨E, hE, hEa⟩ := thetaE Q h hrj hjn hL h2r (by omega) x
  refine ⟨E.symm, hE.symm, fun q => ?_⟩
  have hs := hEa (E.symm q)
  rw [MeasurableEquiv.apply_symm_apply] at hs
  generalize E.symm q = p at hs ⊢
  subst hs
  refine ⟨?_, ?_⟩
  · rw [point (h := h) hrj x p, ident hrj hjn hL h2r x p]
  · exact psi_rel hrj hjn hL h2r x p

end ArtinGaloisProofs.ThetaBlockAlgebra
