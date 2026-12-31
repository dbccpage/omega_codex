import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.ConnectConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PotentialDiagonalizability.LatticeApproximation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.IndependenceOfChoices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
set_option autoImplicit false
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.ConnectionConjugatePrime
variable {p n : ℕ} [Fact p.Prime]

theorem isRep_move {H H' : Subgroup G} {s : G} (hs : ∀ g ∈ H', s⁻¹ * g * s ∈ H) {σ : Rep n (Ol p)}
    (r : IsRep H σ) : IsRep H' (fun g => σ (s⁻¹ * g * s)) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · have e := r.1 _ (hs a ha) _ (hs b hb)
    have : s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) := by group
    simp only [this, e]
  · have hc : Continuous fun g : G => s⁻¹ * g * s := by continuity
    exact r.2.comp hc.continuousOn fun g hg => hs g hg

theorem mem_smul {P : Ideal Zb} (s : G) (hp : (p : Zb) ∈ P) : (p : Zb) ∈ s • P := by
  have h := Ideal.smul_mem_pointwise_smul s (p : Zb) P hp
  rwa [show s • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb s) p] at h

end ArtinGaloisProofs.ConnectionConjugatePrime
