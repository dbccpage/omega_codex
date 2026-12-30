import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.GaloisChebotarev
open scoped NumberField Pointwise
namespace ArtinSoluble
open FrobeniusInertiaGalois₂
namespace GQ
theorem chebotarev {U : Subgroup GQ} (hU : IsOpen (U : Set GQ)) (g : GQ) (n : ℕ) :
    ∃ v : QPlace, n < v.char ∧ (∀ w : QPlace, w.char = v.char → w.I ≤ U) ∧
      ∀ φ, v.IsFrob φ → φ⁻¹ * g ∈ U := by
  obtain ⟨b, hb⟩ := QPlace.exists_ram_bound hU
  obtain ⟨N, hN, rfl⟩ := exists_field hU
  obtain ⟨N', fd, le, nm⟩ := exists_normal N
  have : (Gal N').Normal := ⟨fun n hn g => nm g n hn⟩
  obtain ⟨v, hv, φ, hφ, h⟩ := ClassicalResults.chebotarev (Gal N') (isOpen_Gal N') g (n + b)
  refine ⟨v, by omega, fun w hw => hb w (by omega), fun ψ hψ => ?_⟩
  simpa [mul_assoc] using mul_mem (hb v (by omega) (hψ.isFrob_iff.1 hφ)) (Gal_anti le h)
end GQ
end ArtinSoluble
