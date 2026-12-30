import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.DiagonalCharacters
set_option autoImplicit false
open scoped Matrix Classical Pointwise Kronecker
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section gen
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_localGaloisSubgroup₂ {j : Qb →+* Ql p} {Q : Ideal Zb} (hj : Ind j Q) {K : Fld} (fd : FiniteDimensional ℚ K) :
    IsOpen (localGaloisSubgroup j K Q : Set (Γ p)) := by
  have hc := (PadicHodge.res_homeo hj).1.continuous
  have hrange := (PadicHodge.res_homeo hj).2
  have e : (localGaloisSubgroup j K Q : Set (Γ p)) = (PadicHodge.res j) ⁻¹' (Gal K : Set AbsGaloisRat) := by
    ext γ
    simp only [SetLike.mem_coe, Set.mem_preimage]
    rw [RegularReciprocity.PadicHodgeComparison.mem_locR]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h1 : PadicHodge.res j γ ∈ (PadicHodge.res j).range := ⟨γ, rfl⟩
    rw [hrange] at h1
    exact h1
  rw [e]
  exact (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_open fd).preimage hc

theorem ht_eq {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} {M M' : Γ p → Multiset ℤ}
    (h : ArtinGaloisProofs.InducedHodgeTateWeightStep.IsDeRhamWithHodgeTateWeights H ρ M) (h' : ArtinGaloisProofs.InducedHodgeTateWeightStep.IsDeRhamWithHodgeTateWeights H ρ' M') (o : IsOpen (H : Set (Γ p)))
    (e : ∀ g ∈ H, ρ' g = ρ g) : M 1 = M' 1 := by
  have h2 := ArtinGaloisProofs.InducedHodgeTateWeightStep.IsDeRhamWithHodgeTateWeights.move h o le_rfl e
  exact Multiset.ext.2 fun i => (h2.2 1 i).trans (h'.2 1 i).symm

theorem ht_mul {H : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p 1} {M M' : Γ p → Multiset ℤ}
    (h : ArtinGaloisProofs.InducedHodgeTateWeightStep.IsDeRhamWithHodgeTateWeights H ρ M) (h' : ArtinGaloisProofs.InducedHodgeTateWeightStep.IsDeRhamWithHodgeTateWeights H ρ' M') :
    ArtinGaloisProofs.InducedHodgeTateWeightStep.IsDeRhamWithHodgeTateWeights H (fun γ => ρ γ * ρ' γ) (fun γ => (M γ).bind fun a => (M' γ).map (a + ·)) := by
  have C := RegularReciprocity.PadicHodgeComparison.ctx p
  obtain ⟨-, hd, ht⟩ := C.law.tens 1 1 H ρ ρ' (fun γ => ρ γ * ρ' γ) (fun g _ => by
    ext i j
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hi hj
    have e1 : (finProdFinEquiv.symm (0 : Fin (1 * 1))).1 = (0 : Fin 1) := Subsingleton.elim _ _
    have e2 : (finProdFinEquiv.symm (0 : Fin (1 * 1))).2 = (0 : Fin 1) := Subsingleton.elim _ _
    simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, e1, e2])
  exact ⟨hd h.1 h'.1, fun γ => (ht (C.law.hodgeTateOfDeRham _ _ _ h.1) (C.law.hodgeTateOfDeRham _ _ _ h'.1)).2 γ _ _ (h.2 γ) (h'.2 γ)⟩

end gen

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

def conjugateCharacterRep₂ (d8 : I8 d7) (x : Fin p) : Rep p 1 := fun h => d8.ψ ((d8.s x)⁻¹ * h * d8.s x)

variable (d9 : I9 d8)

theorem inv_mul_mul_cosetRep_mem_gal {g : AbsGaloisRat} (hg : g ∈ H0 d9) (x : Fin p) : (d8.s x)⁻¹ * g * d8.s x ∈ Gal d7.frakKCompositumM := by
  obtain ⟨hgF, hgM⟩ := gal_sup_iff.1 hg
  have hgk : g ∈ Gal d7.kk := CharactersWithLocalConditions.Gal_anti (frakK_le_compositum d9) hgF
  obtain ⟨hgp, hc, hω⟩ := (d6.hMt g).1 hgM
  have hx := cosetRep_mem_gal_realSubfield (d8 := d8) x
  show (d8.s x)⁻¹ * g * d8.s x ∈ Gal (d7.kk ⊔ d6.M)
  refine gal_sup_iff.2 ⟨mul_mem (mul_mem (inv_mem (d8.cos.1 x)) hgk) (d8.cos.1 x), ?_⟩
  rw [mul_assoc, mem_gal_iff_cocycle_eq_zero d6 (mul_mem (inv_mem hx) (mul_mem hgp hx)), c_inv_mul d6 hx (mul_mem hgp hx),
    d6.cocyc g hgp _ hx, hc, hω, Int.cast_one, one_mul, zero_add, sub_self, mul_zero]

theorem fd_H0 : FiniteDimensional ℚ (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F ⊔ d6.Mt : Fld) := by
  have := (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2
  have := ArtinGaloisProofs.PolarizedExtensionReduction.finiteDimensional_Mt₂ (d6 := d6)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ArtinGalois.Data.sq (-(d2.q1 : ℚ))}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) _)
  unfold kF
  infer_instance

theorem ht_v {σ : Qb →+* Ql p} {Q : Ideal Zb} (hσ : Ind σ Q) (hE : ∀ z ∈ d2.E, σ z = d3.j z) (x : Fin p) :
    ArtinGaloisProofs.InducedHodgeTateWeightStep.IsDeRhamWithHodgeTateWeights (localGaloisSubgroup σ (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F ⊔ d6.Mt) Q) (pullbackToLocalGalois σ (conjugateCharacterRep₂ d8 x))
      fun γ => {-(d8.w ((γ : Ql p →+* Ql p).comp (σ.comp (d8.s x : Qb →+* Qb))))} := by
  have hEk : d2.E ≤ d7.kk := (le_sup_left.trans le_sup_left : d2.E ≤ d2.k).trans le_sup_left
  have h0 := ArtinGaloisProofs.InducedHodgeTateWeightStep.ht_pos d8 (DworkFamily.CyclotomicCyclicStep.ind_comp hσ (d8.s x)) (fun z hz => by
    show σ (d8.s x z) = _
    rw [CharactersWithLocalConditions.mem_Gal.1 (CharactersWithLocalConditions.Gal_anti hEk (d8.cos.1 x)) z hz]
    exact hE z hz)
  refine ArtinGaloisProofs.InducedHodgeTateWeightStep.IsDeRhamWithHodgeTateWeights.move h0 (isOpen_localGaloisSubgroup₂ hσ (fd_H0 d9)) (fun γ hγ => ?_) (fun γ _ => ?_)
  · have hr : res (σ.comp (d8.s x : Qb →+* Qb)) γ = (d8.s x)⁻¹ * res σ γ * d8.s x :=
      DworkFamily.CyclotomicCyclicStep.res_comp σ (d8.s x) γ
    rw [RegularReciprocity.PadicHodgeComparison.mem_locR] at hγ ⊢
    rw [hr]
    refine ⟨?_, inv_mul_mul_cosetRep_mem_gal d9 hγ.2 x⟩
    have hd : res σ γ • Q = Q := hγ.1
    show ((d8.s x)⁻¹ * res σ γ * d8.s x) • ((d8.s x)⁻¹ • Q) = (d8.s x)⁻¹ • Q
    rw [mul_smul, smul_inv_smul, mul_smul, hd]
  · have hr : res (σ.comp (d8.s x : Qb →+* Qb)) γ = (d8.s x)⁻¹ * res σ γ * d8.s x :=
      DworkFamily.CyclotomicCyclicStep.res_comp σ (d8.s x) γ
    show d8.ψ ((d8.s x)⁻¹ * res σ γ * d8.s x) = d8.ψ (res (σ.comp (d8.s x : Qb →+* Qb)) γ)
    rw [hr]

end data
end ArtinGaloisProofs.B3pre1
