import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.AbsoluteGaloisGroup
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.FrobeniusAndInertia
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part23
namespace ArtinSoluble.ClassicalResults

theorem chebotarev (U : Subgroup GQ) [U.Normal] (hU : IsOpen (U : Set GQ)) (g : GQ) (n : ℕ) :
    ∃ v : QPlace, n < v.char ∧ ∃ φ, v.IsFrob φ ∧ φ⁻¹ * g ∈ U := open ComplementsTheory in by
  have hn := ‹U.Normal›
  obtain ⟨N, hN, rfl⟩ := GQ.exists_field hU
  obtain ⟨P, hP, hB, -, φ, hφ, hg⟩ := WeilGroupLocal.chebotarev IdelicClassFields.chebotarev_holds₂ ⊥ N hN
    ⟨bot_le, fun a _ h hh => hn.conj_mem h hh a⟩ g⁻¹ (FrobeniusInertiaGalois₂.Gal_bot _)
    ((Finset.range (n + 1)).filter Nat.Prime) (by simp)
  let v : QPlace := ⟨P, hP⟩
  refine ⟨v, not_le.1 fun h => hB v.char (by simp [v.char_prime, h]) v.char_mem, φ⁻¹,
    QPlace.isFrob_iff_isFrob_ideal_inv.2 (by rw [inv_inv]; exact hφ), hn.mem_comm ?_⟩
  simpa using (FrobeniusInertiaGalois₂.Gal N).inv_mem hg

end ArtinSoluble.ClassicalResults
