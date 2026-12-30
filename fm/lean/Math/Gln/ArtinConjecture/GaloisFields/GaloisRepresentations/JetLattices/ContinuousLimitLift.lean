import Gln.ArtinConjecture.GaloisFields.Statements.Germs.ContinuousLattice
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.LimitLift

set_option autoImplicit false
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice ArtinGalois.BNodes33

noncomputable section

namespace ArtinGalois.JetResidueLattice

theorem continuous_limit_lift_holds : ArtinGalois.JetResidueLattice.ContinuousLatticeAssembly := by
  unfold ArtinGalois.JetResidueLattice.ContinuousLatticeAssembly ArtinGalois.JetResidueLattice.ImpAt_latticec
  intro hF hR hLat hLev hP U V A _ _ _ hJ π hπ ρ hρ h2
  have hU : FieldsAt U := hF U
  obtain ⟨X, hred⟩ := hR U V hU A hJ π hπ ρ hρ
  have hρ' := ArtinGaloisProofs.LimitLiftConjugation.isRhoOf_conj U V π ρ X hρ
  have h2' := ArtinGaloisProofs.LimitLiftConjugation.inertiaProjectorFormConjugate_conj U V π ρ X h2
  obtain ⟨A₀, f, r, ρ₀, hM, hfin⟩ := hLat U V hU A hJ π hπ _ hρ' hred
  have hlim : IsContinuousLimitLift U.S U.Q ρ₀ := hLev U hU A₀ r ρ₀ hM.rep hM.read hM.resid
  obtain ⟨ρ₀', heq, hproj⟩ := hP U V hU A hJ π hπ _ hρ' h2' hred A₀ f r ρ₀ hM
  exact ⟨_, hρ', ⟨⟨A₀, f, ρ₀', hM.scal, hfin, ArtinGaloisProofs.LimitLiftConjugation.isContinuousLimitLift_congr U.S U.Q ρ₀ ρ₀' heq hlim,
    fun g hg => (hM.eq g hg).trans (congrArg _ (heq g hg).symm), hproj⟩, hred⟩⟩

end ArtinGalois.JetResidueLattice
