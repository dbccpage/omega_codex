import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.ReducedUniversalCharacter
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
set_option autoImplicit false
open IsLocalRing ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.CompleteLocalRepresentation

theorem completeNoetherianLocal_field (L : Type) [Field L] : IsCompleteNoetherianLocal₆ L := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [IsLocalRing.maximalIdeal_eq_bot]
  infer_instance

theorem exists_G (hHB : HatBasic) {T : Type} [CommRing T] [IsNoetherianRing T] (P : Ideal T) [P.IsPrime]
    {L : Type} [Field L] (f : T →+* L) (hf : RingHom.ker f = P) :
    ∃ G : Hat P →+* L, (∀ t, G (toHat P t) = f t) ∧ ∀ x, G x = 0 ↔ x ∈ nonunits (Hat P) := by
  obtain ⟨G, ⟨hloc, hG⟩, -⟩ := (hHB T P).2.2.2.2.1 L (completeNoetherianLocal_field L) f
    (fun t => by rw [isUnit_iff_ne_zero, ne_eq, ← RingHom.mem_ker, hf])
  refine ⟨G, hG, fun x => ⟨fun h hu => ?_, fun h => ?_⟩⟩
  · have := hu.map G
    rw [h] at this
    exact not_isUnit_zero this
  · by_contra hne
    exact h (isUnit_of_map_unit G x (isUnit_iff_ne_zero.mpr hne))

theorem map_inj {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (MvPowerSeries.map (σ := σ) f) := by
  intro x y h
  ext n
  apply hf
  have := congrArg (MvPowerSeries.coeff n) h
  simpa [MvPowerSeries.coeff_map] using this

end ArtinGaloisProofs.CompleteLocalRepresentation
