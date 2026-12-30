import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EmbeddingConjugation
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev cj (γ : PadicHodge.Γ p) (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p) : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p :=
  (γ.toRingEquiv : PadicAlgCl p →+* PadicAlgCl p).comp j

theorem conjEmbedding_apply (γ : PadicHodge.Γ p) (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p) (x : CharactersWithLocalConditions.Qb) : cj γ j x = γ (j x) := rfl

theorem res_conjEmbedding₂ (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p) (γ g : PadicHodge.Γ p) :
    PadicHodge.res (cj γ j) g = PadicHodge.res j (γ⁻¹ * g * γ) := by
  apply AlgEquiv.ext
  intro x
  apply (cj γ j).injective
  rw [PadicHodge.res_spec, conjEmbedding_apply, conjEmbedding_apply, PadicHodge.res_spec]
  simp [AlgEquiv.mul_apply]

theorem ind_conjEmbedding {j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p} {P : Ideal CharactersWithLocalConditions.Zb} (hj : PadicHodge.Ind j P) (γ : PadicHodge.Γ p) :
    PadicHodge.Ind (cj γ j) P := by
  intro x
  rw [hj x, conjEmbedding_apply, PadicHodge.norm_gal]

theorem hodgeTateSpace_congr₅ {H : Subgroup (PadicHodge.Γ p)} {ρ ρ' : PadicHodge.LRep p n} (e : ∀ g ∈ H, ρ g = ρ' g) (γ : PadicHodge.Γ p) (i : ℤ) :
    PadicHodge.HodgeTateSpace H ρ γ i = PadicHodge.HodgeTateSpace H ρ' γ i := by
  ext x
  refine and_congr_left' (forall₂_congr fun g hg => ?_)
  rw [e g hg]

theorem conj_mem_localSubgroup_of_conjEmbedding {j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p} {k : CharactersWithLocalConditions.Fld} {P : Ideal CharactersWithLocalConditions.Zb} (γ g : PadicHodge.Γ p)
    (hg : g ∈ PadicHodge.localGaloisComap (cj γ j) k P) : γ⁻¹ * g * γ ∈ PadicHodge.localGaloisComap j k P := by
  have hg' : PadicHodge.res (cj γ j) g ∈ AutomorphyLiftingStatement.loc k P := hg
  rw [res_conjEmbedding₂] at hg'
  exact hg'

theorem pullback_conjEmbedding (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p) (σ : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (γ g : PadicHodge.Γ p) :
    PadicHodge.localPullbackRep (cj γ j) σ g = PadicHodge.localPullbackRep j σ (γ⁻¹ * g * γ) := by
  show AutomorphyLiftingStatement.gen σ (PadicHodge.res (cj γ j) g) = AutomorphyLiftingStatement.gen σ (PadicHodge.res j (γ⁻¹ * g * γ))
  rw [res_conjEmbedding₂]

theorem ht_at {k : CharactersWithLocalConditions.Fld} {P : Ideal CharactersWithLocalConditions.Zb} {j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p} (hj : PadicHodge.Ind j P)
    (σ : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (h : LocalLiftingRing.HodgeTateWeightFamily p) (hdR : PadicHodge.deRhamWithHodgeTateWeights n p k P σ h) (hcr : PadicHodge.cris n p k P σ) (γ : PadicHodge.Γ p) :
    PadicHodge.HasHT (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ) γ (h (cj γ j)) := by
  have hj' := ind_conjEmbedding hj γ
  have c : PadicHodge.Crys (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ) := hcr.2 j hj
  have c' : PadicHodge.Crys (PadicHodge.localGaloisComap (cj γ j) k P) (PadicHodge.localPullbackRep (cj γ j) σ) := hcr.2 (cj γ j) hj'
  have d' : PadicHodge.HasHT (PadicHodge.localGaloisComap (cj γ j) k P) (PadicHodge.localPullbackRep (cj γ j) σ) 1 (h (cj γ j)) := (hdR.2 (cj γ j) hj').2
  have L := PadicHodge.local_admissibility_laws p
  have hHT : PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ) := L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ c)
  have R := L.res n (PadicHodge.localGaloisComap j k P) (PadicHodge.localGaloisComap (cj γ j) k P) (PadicHodge.localPullbackRep j σ) (PadicHodge.localPullbackRep (cj γ j) σ) 1 γ c'.1.1
    (fun g hg => conj_mem_localSubgroup_of_conjEmbedding γ g hg) (fun g _ => by rw [pullback_conjEmbedding]; simp)
  have := ((R.2.2.2.1 hHT).2 1 (h (cj γ j))).2 d'
  rwa [one_mul] at this

end ArtinAllFieldsProofs.EmbeddingConjugation
