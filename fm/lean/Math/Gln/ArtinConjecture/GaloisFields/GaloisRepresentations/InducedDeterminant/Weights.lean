import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.DeRhamProducts
set_option autoImplicit false
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InducedDetHeckeCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Rep LocalGaloisMatrixFunction Γ Ind localGaloisSubgroup pullbackToLocalGalois res IsDeRhamLocalRep HasHodgeTateWeightMultiset)
open ArtinGalois.Fam
open ArtinGalois.Fam.InducedDetHeckeCharacter (rd PWt)
open ArtinGaloisProofs.InducedHodgeTateWeightStep (IsDeRhamWithHodgeTateWeights)

section
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

def chi (j : Qb →+* Ql B.p) (a : Fin B.p) : LocalGaloisMatrixFunction B.p 1 := pullbackToLocalGalois (j.comp (A.t a : Qb →+* Qb)) (A.psiEta η)

theorem dec_G0 {P : Ideal Zb} (hP : ArtinGalois.Data.Over B.p P) {g : AbsGaloisRat} (h1 : g ∈ DecompositionGroupAt P) (h2 : g ∈ Gal D.kF) :
    g ∈ ArtinGaloisProofs.F8E_8a.G0 A D.kF :=
  mem_G0_of A (A.spl P hP ⟨h1, ArtinGaloisProofs.DescentsExistUnique.mem_gal_F_of_mem_gal_kF h2⟩)

theorem loc_le {P : Ideal Zb} (hP : ArtinGalois.Data.Over B.p P) (j : Qb →+* Ql B.p) (a : Fin B.p) :
    localGaloisSubgroup j D.kF P ≤ localGaloisSubgroup (j.comp (A.t a : Qb →+* Qb)) (D.kF ⊔ A.M) ((A.t a)⁻¹ • P) := by
  intro γ hγ
  obtain ⟨h1, h2⟩ := RegularReciprocity.PadicHodgeComparison.mem_locR.1 hγ
  refine RegularReciprocity.PadicHodgeComparison.mem_locR.2 ⟨?_, ?_⟩
  · rw [RegularReciprocity.PadicHodgeComparison.res_comp']; exact RegularReciprocity.PadicHodgeComparison.dec_conj _ h1
  · rw [RegularReciprocity.PadicHodgeComparison.res_comp']; exact conj_L A (dec_G0 A hP h1 h2) a

theorem pullR_rd_eq_prodL_chi {P : Ideal Zb} (hP : ArtinGalois.Data.Over B.p P) (j : Qb →+* Ql B.p) {γ : Γ B.p}
    (hγ : γ ∈ localGaloisSubgroup j D.kF P) : pullbackToLocalGalois j (rd A η) γ = prodL (chi A η j) Finset.univ γ := by
  obtain ⟨h1, h2⟩ := RegularReciprocity.PadicHodgeComparison.mem_locR.1 hγ
  ext i k
  have hi : i = 0 := Subsingleton.elim _ _
  have hk : k = 0 := Subsingleton.elim _ _
  subst hi hk
  rw [prodL_val]
  show (rd A η (res j γ)).val 0 0 = _
  rw [rd_val_eq_det_indRep, det_G0 A η (dec_G0 A hP h1 h2)]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [chi, pullbackToLocalGalois, RegularReciprocity.PadicHodgeComparison.res_comp']

end

theorem det_induced_deRham_weights : PWt := by
  intro hWt B D A η hη
  obtain ⟨k, hk1, hk2, -, -⟩ := hWt B D A η hη
  refine ⟨fun σ => ∑ a, k (σ.comp (A.t a : Qb →+* Qb)), fun P hP j hj => ?_, fun σ c hc hσ => ?_⟩
  · have C := RegularReciprocity.PadicHodgeComparison.ctx B.p
    have fd : FiniteDimensional ℚ D.kF := (numberField_kF D).to_finiteDimensional
    have o := RegularReciprocity.PadicHodgeComparison.open_loc C D.kF hj fd
    have hχ : ∀ a, IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j D.kF P) (chi A η j a)
        fun γ => {-(k ((γ : Ql B.p →+* Ql B.p).comp (j.comp (A.t a : Qb →+* Qb))))} := by
      intro a
      have := hP.1
      have hm : ((A.t a)⁻¹ • P).IsMaximal :=
        Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb (A.t a)⁻¹)
      have hp : (B.p : Zb) ∈ (A.t a)⁻¹ • P := by
        rw [Ideal.mem_inv_pointwise_smul_iff, RegularReciprocity.PadicHodgeComparison.nat_smul]; exact hP.2
      have h := hk1 _ ⟨hm, hp⟩ _ (RegularReciprocity.PadicHodgeComparison.ind_comp hj (A.t a))
      exact ArtinGaloisProofs.InducedHodgeTateWeightStep.IsDeRhamWithHodgeTateWeights.move h o (loc_le A hP j a) fun g _ => rfl
    have hprod := ht_prod o (chi A η j) _ hχ Finset.univ
    have hrd := ArtinGaloisProofs.InducedHodgeTateWeightStep.IsDeRhamWithHodgeTateWeights.move hprod o le_rfl fun γ hγ => pullR_rd_eq_prodL_chi A η hP j hγ
    refine ⟨hrd.1, fun γ => ?_⟩
    have e : (∑ a, -(k ((γ : Ql B.p →+* Ql B.p).comp (j.comp (A.t a : Qb →+* Qb))))) =
        -(∑ a, k (((γ : Ql B.p →+* Ql B.p).comp j).comp (A.t a : Qb →+* Qb))) := by
      rw [← Finset.sum_neg_distrib]; rfl
    have := hrd.2 γ
    simp only at this
    rw [e] at this
    exact this
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hc' : RegularReciprocity.St.IsComplexConjugationElement ((A.t a)⁻¹ * c * A.t a) := by
      obtain ⟨e, he⟩ := hc
      exact ⟨e.comp (A.t a : Qb →+* Qb), fun x => by simpa [AlgEquiv.mul_apply] using he (A.t a x)⟩
    have h := hk2 (σ.comp (A.t a : Qb →+* Qb)) ((A.t a)⁻¹ * c * A.t a) hc' (fun z => by
      simpa [AlgEquiv.mul_apply] using hσ (A.t a z))
    have e : (σ.comp (A.t a : Qb →+* Qb)).comp ((((A.t a)⁻¹ * c * A.t a : AbsGaloisRat)) : Qb →+* Qb) =
        (σ.comp (c : Qb →+* Qb)).comp (A.t a : Qb →+* Qb) := by
      ext x; simp [AlgEquiv.mul_apply]
    rw [e] at h
    exact h

end ArtinGaloisProofs.InducedDetHeckeCharacter
