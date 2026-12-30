import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.InitialFamily
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
open Polynomial

section
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {V : Values B W} {K : LimitField p}
  {Λ Λ' : Type} [CommRing Λ] [CA.IsCNL Λ] [CommRing Λ'] [CA.IsCNL Λ'] (e : Λ ≃+* Λ')

theorem carry_isΘ [Fam.IsIso B] [B.Over K.toSubgroup] [PComplete p Λ] [PComplete p Λ'] {Y : Forms B W K Λ} {ν S}
    [Fact (IsLevel K.toSubgroup S)] {Θ} (h : V.IsΘ Y ν S Θ) : V.IsΘ (carry e Y) ν S fun t => Edge.spec _ e.toRingHom (Θ t) :=
  h.spec _ fun x hx => ⟨hx, .of_forall fun m => ⟨by simp [carry], by simp [carry]⟩⟩

end

end ArtinSoluble.L.Fix
