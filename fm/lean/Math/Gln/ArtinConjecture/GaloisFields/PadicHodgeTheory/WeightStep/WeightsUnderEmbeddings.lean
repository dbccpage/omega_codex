import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.HodgeTateFromReciprocity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.PlacesAbove
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
open scoped NumberField
open NumberField DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.StepHodgeTateTransfer

variable {p : ℕ} [Fact p.Prime]

theorem resSpec (j : Qb →+* Ql p) (γ : Γ p) (x : Qb) : j (res j γ x) = γ (j x) :=
  letI := j.toAlgebra
  AlgEquiv.restrictNormal_commutes (γ.restrictScalars ℚ) Qb x

def cj (γ : Γ p) (j : Qb →+* Ql p) : Qb →+* Ql p := γ.toRingEquiv.toRingHom.comp j

theorem conjEmbedding_apply₂ (γ : Γ p) (j : Qb →+* Ql p) (x : Qb) : cj γ j x = γ (j x) := rfl

theorem ind_conjEmbedding₂ (γ : Γ p) {j : Qb →+* Ql p} {P : Ideal Zb} (h : Ind j P) : Ind (cj γ j) P := by
  intro x
  have e : ‖γ (j (x : Qb))‖ = ‖j (x : Qb)‖ := (spectralNorm_eq_of_equiv γ (j x)).symm
  rw [h x, conjEmbedding_apply₂, e]

theorem res_conjEmbedding₃ (γ : Γ p) (j : Qb →+* Ql p) (g : Γ p) : res (cj γ j) (γ * g * γ⁻¹) = res j g := by
  ext y
  apply (cj γ j).injective
  rw [resSpec, conjEmbedding_apply₂, conjEmbedding_apply₂, resSpec]
  simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

theorem ht_all {n : ℕ} {F : Fld} {ρ : Rep p n} {P : Ideal Zb} {M : Multiset ℤ}
    (h : ∀ j : Qb →+* Ql p, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) 1 M)
    {j : Qb →+* Ql p} (hj : Ind j P) (γ : Γ p) : HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) γ M := by
  have h1 := h (cj γ j) (ind_conjEmbedding₂ γ hj)
  have hop : IsOpen ((localGaloisSubgroup j F P : Subgroup (Γ p)) : Set (Γ p)) := (h j hj).1.1.1
  have hmem : ∀ g ∈ localGaloisSubgroup j F P, γ⁻¹⁻¹ * g * γ⁻¹ ∈ localGaloisSubgroup (cj γ j) F P := by
    intro g hg
    rw [inv_inv]
    show res (cj γ j) (γ * g * γ⁻¹) ∈ DecompositionGroupAt P ⊓ Gal F
    rw [res_conjEmbedding₃]
    exact hg
  have hconj : ∀ g ∈ localGaloisSubgroup j F P,
      pullbackToLocalGalois j ρ g = (1 : GL (Fin n) (Ql p)) * pullbackToLocalGalois (cj γ j) ρ (γ⁻¹⁻¹ * g * γ⁻¹) * 1⁻¹ := by
    intro g _
    rw [inv_inv, inv_one, one_mul, mul_one]
    show ρ (res j g) = ρ (res (cj γ j) (γ * g * γ⁻¹))
    rw [res_conjEmbedding₃]
  have R := ((PadicHodge.local_admissibility_laws p).res n (localGaloisSubgroup (cj γ j) F P) (localGaloisSubgroup j F P) (pullbackToLocalGalois (cj γ j) ρ) (pullbackToLocalGalois j ρ) 1 γ⁻¹
    hop hmem hconj).2.2.2.1 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham n _ _ h1.1)
  exact (R.2 γ M).1 (by rw [mul_inv_cancel]; exact h1.2)

theorem stepWeights_map_neg₂ (b κ : ℕ) : (stepWeights b κ).map (fun m : ℤ => -m) = stepWeights b κ := by
  unfold stepWeights
  rw [Multiset.map_map]
  have e : (Finset.Icc (-(b : ℤ)) b).val.map (fun j : ℤ => -j) = (Finset.Icc (-(b : ℤ)) b).val := by
    refine (Multiset.Nodup.ext ((Finset.Icc (-(b : ℤ)) b).nodup.map neg_injective)
      (Finset.Icc (-(b : ℤ)) b).nodup).2 fun a => ?_
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      omega
    · intro h
      exact ⟨-a, ⟨by omega, by omega⟩, neg_neg a⟩
  conv_rhs => rw [← e]
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  simp only [Function.comp]
  ring

theorem wt_eq {μ : Multiset ℤ} {b κ : ℕ}
    (h : μ.map (fun m : ℤ => -(m : ℂ)) = (stepWeights b κ).map (fun a : ℤ => (a : ℂ))) : μ = stepWeights b κ := by
  have inj : Function.Injective (fun m : ℤ => -(m : ℂ)) := fun x y hxy => by
    have : (x : ℂ) = y := neg_injective hxy
    exact_mod_cast this
  apply Multiset.map_injective inj
  rw [h]
  conv_lhs => rw [← stepWeights_map_neg₂ b κ]
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  simp

end ArtinGaloisProofs.StepHodgeTateTransfer
