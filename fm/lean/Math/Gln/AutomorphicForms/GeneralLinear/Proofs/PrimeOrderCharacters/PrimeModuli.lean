import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimeOrderCharacters.PrimesCongruentToOne
import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimeOrderCharacters.ElementaryCharacterGroup

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimeOrderPrimeModuli

theorem main : GeneralLinearForms.PrimeOrderCharacters.St_modp := by
  intro p hp
  obtain ⟨C, hC⟩ := exists_primes_one_mod_log_prod_le p hp
  refine ⟨C, 3, fun n => ?_⟩
  obtain ⟨P, hcard, hP, hlog⟩ := hC n
  obtain ⟨G, hG, h3⟩ := chp p hp P hP
  exact ⟨∏ ℓ ∈ P, ℓ, G, Finset.prod_pos fun ℓ hℓ => (hP ℓ hℓ).1.pos, hlog, by rw [hG, hcard], h3⟩

end GeneralLinearForms.Proofs₂.PrimeOrderPrimeModuli
