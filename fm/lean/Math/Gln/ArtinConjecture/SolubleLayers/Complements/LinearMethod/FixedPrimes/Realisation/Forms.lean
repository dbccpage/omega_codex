import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LimitForms.FamilyToLimitForms
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fix.LimitFormRealisation
open Fam (Forms Values)
open Polynomial Filter Topology

section
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {V : Values B W} {K : LimitField p}
  {Λ Λ' : Type} [CommRing Λ] [CA.IsCNL Λ] [CommRing Λ'] [CA.IsCNL Λ'] (e : Λ ≃+* Λ')

attribute [local instance] ArtinSoluble.L.Fix.LimitFormRealisation.isLocalHom_toRingHom
theorem carry_isΘ [Fam.IsIso B] [B.Over K.toSubgroup] [PComplete p Λ] [PComplete p Λ'] {Y : Forms B W K Λ} {ν S}
    [Fact (IsLevel K.toSubgroup S)] {Θ} (h : V.IsΘ Y ν S Θ) : V.IsΘ (carry e Y) ν S fun t => Edge.spec _ e.toRingHom (Θ t) :=
  h.spec _ fun x hx => ⟨hx, .of_forall fun m => ⟨by simp [carry], by simp [carry]⟩⟩

end

attribute [local instance] isLocalHom_toRingHom
variable {J : ArtinGalois.Fam.Base} {B : Base J.p} {K K' : LimitField J.p} {A A' Λ Λ' : Type} [CommRing A] [CommRing A'] [CommRing Λ] [CA.IsCNL Λ] [CommRing Λ'] [CA.IsCNL Λ']
  {X : Z.Family B.toZ K A} {X' : Z.Family B.toZ K' A'} {e : Λ ≃+* A} {e' : Λ' ≃+* A'} {Y : Forms B ⟨J.b, J.κ⟩ K Λ} {Y' : Forms B ⟨J.b, J.κ⟩ K' Λ'}

variable (e) in
theorem exists_on [Fam.IsIso B] [B.Over K.toSubgroup] [PComplete J.p Λ] {V : Values B ⟨J.b, J.κ⟩} (hV : V.Laws) (g : ∀ᶠ x in gen X, Lim X x)
    (hI : Fam.Interpolates (Basic.weights ⟨J.b, J.κ⟩) X) {S} (le : X.S₀ ⊆ S) {H : _ → Polynomial Λ} (hH : ∀ w ∉ S, (H w).map e.toRingHom = X.H w) : ∃ Y, RestrictsToLimitPoints X e Y ∧ Carries V Y H S := by
  have := isCompleteNoetherianLocal₃ X
  have : PComplete J.p A := .of_mem (IsLocalRing.maximalIdeal A) (map_natCast e.toRingHom J.p ▸ map_nonunit e.toRingHom _ (PComplete.mem_maximalIdeal J.p Λ))
  have l : Fam.HasLims B ⟨J.b, J.κ⟩ X := dense ((gen_pts X).and g)
  refine ⟨carry e.symm l.forms, fun x => ⟨(congrArg (· ∈ l.forms.pts) (comp_symm e x)).to_iff, congrArg X.π (comp_symm e x)⟩, le,
    fun T _ h => (carry_isΘ e.symm (hV.hasΘ l hI (le.trans h) .one (fun _ => one_mem _) fun _ _ _ _ => rfl)).hasΘ, fun w hw x hx => ?_⟩
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob K w
  have := l.euler .one (fun h => hw (le (X.level.pPlaces_subset h))) (fun x hx v hv => X.euler x hx v
    ((System.disjoint_prime X.level.stable fun h => hw (le h)).notMem_of_mem_right hv)) (fun _ _ => rfl) (φ := ⟨φ, hφ.1⟩) hφ (a := 1) (by simp) _ hx
  rwa [map_one, one_mul, comp_X, ← hH w hw, Polynomial.map_map, show RingHom.comp _ e.toRingHom = x from comp_symm e.symm x] at this

end ArtinSoluble.L.Fix.LimitFormRealisation
