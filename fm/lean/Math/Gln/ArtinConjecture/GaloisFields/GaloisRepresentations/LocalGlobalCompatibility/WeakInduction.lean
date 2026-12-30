import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.HeckeStatement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.WeilFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.PrimeStep

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeWeakInduction
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem pWk_of (hAI : ArtinGalois.Fam.HeckeWeakInduction.HeckeCharWeakInduction) (hDeg : ArtinGalois.Fam.HeckeWeakInduction.CompositumDegreeEqP) : ArtinGalois.Fam.DescentLocalParameters.PWk := by
  unfold ArtinGalois.Fam.DescentLocalParameters.PWk
  intro _ hIns hS h0 hdesc hform B D A η φ hOK hS0 hη hD hE _ χ h hB hφ
  obtain ⟨hfd, hrk⟩ := hDeg B D A
  exact ArtinGalois.Fam.InductionLocalCompatibility.wkInd_holds D.K (D.K ⊔ A.M) le_sup_left B.p B.fp.out.pos χ h φ hφ hfd hrk hB.1
    (ArtinGaloisProofs.DescendedBaseChange.sph_of A hD) (hAI hIns hS h0 hdesc hform B D A η φ hOK hS0 hη hD hE inferInstance χ h hB)

end ArtinGaloisProofs.HeckeWeakInduction
