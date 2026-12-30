import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.SatakeUniqueness
import Gln.ArtinConjecture.GaloisFields.Adeles.UnitaryGroups.AdelicTopology
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace ArtinGaloisProofs.AdelicHomeomorphism

theorem symm_cont (K : Type) [Field K] [NumberField K]
    (a : AdeleRing (𝓞 K) K ≃+* AdeleRing (𝓞 K) K) (ha : Continuous a) : Continuous a.symm := by
  haveI : LocallyCompactSpace (AdeleRing (𝓞 K) K) := inferInstanceAs (LocallyCompactSpace (ArtinGalois.UGrp.A K))
  haveI : T2Space (AdeleRing (𝓞 K) K) := inferInstanceAs (T2Space (ArtinGalois.UGrp.A K))
  haveI : SecondCountableTopology (AdeleRing (𝓞 K) K) := inferInstanceAs (SecondCountableTopology (ArtinGalois.UGrp.A K))
  haveI : SigmaCompactSpace (AdeleRing (𝓞 K) K) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have ho : IsOpenMap a := a.toAddMonoidHom.isOpenMap_of_sigmaCompact a.surjective ha
  exact (a.toEquiv.toHomeomorphOfContinuousOpen ha ho).symm.continuous

end ArtinGaloisProofs.AdelicHomeomorphism

theorem ArtinGalois.HarmonicFormComparison.adHomeo_holds : ArtinGalois.HarmonicFormComparison.AdHomeo := by
  unfold ArtinGalois.HarmonicFormComparison.AdHomeo
  intro B D g gK Ah a _ h
  exact ArtinGaloisProofs.AdelicHomeomorphism.symm_cont D.K a h.2.1
