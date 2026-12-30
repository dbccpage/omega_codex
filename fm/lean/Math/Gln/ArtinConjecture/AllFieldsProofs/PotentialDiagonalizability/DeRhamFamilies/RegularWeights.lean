import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClosedDeRhamCriterion
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem regular {k : CharactersWithLocalConditions.Fld} [FiniteDimensional ℚ k] {P : Ideal CharactersWithLocalConditions.Zb} {j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p}
    (hj : PadicHodge.Ind j P) (ρ : PadicHodge.LRep p n) (σ : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p))
    (hσ : ∀ s ∈ PadicHodge.localGaloisComap j k P, PadicHodge.localPullbackRep j σ s = ρ s) (hD : PadicHodge.DeR (PadicHodge.localGaloisComap j k P) ρ)
    (hreg : ∀ γ M, PadicHodge.HasHT (PadicHodge.localGaloisComap j k P) ρ γ M → M.Nodup) :
    ∀ w : LocalLiftingRing.HodgeTateWeightFamily p, PadicHodge.D.dR n p k P σ w → LocalLiftingRing.Regular n P w := by
  intro w hw j' hj'
  have hw' : PadicHodge.deRhamWithHodgeTateWeights n p k P σ w := hw
  have hj'' : PadicHodge.Ind j' P := hj'
  obtain ⟨γ, e⟩ := LarsenPink.exists_gal (PadicHodge.Ind.max hj) hj hj''
  have hγ : (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = j' := RingHom.ext e
  have ht := PadicHodge.deRhamWithHodgeTateWeights.ht hw' hj γ
  rw [hγ] at ht
  have hHT : PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j k P) ρ := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham n _ ρ hD
  have r := PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) (H := PadicHodge.localGaloisComap j k P) (H' := PadicHodge.localGaloisComap j k P) (ρ := ρ) (ρ' := PadicHodge.localPullbackRep j σ)
    (LarsenPink.isOpen_localGaloisSubgroup hj k) le_rfl (X := 1) fun g hg => by rw [hσ g hg]; simp
  have hρ : PadicHodge.HasHT (PadicHodge.localGaloisComap j k P) ρ γ (w j') := ((r.2.2.2.1 hHT).2 γ (w j')).2 ht
  exact ⟨hreg γ _ hρ, PadicHodge.HasHT.card hρ hHT⟩

end ArtinAllFieldsProofs.ClosedDeRhamCriterion
