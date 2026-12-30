import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.Value
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.SeparatingElement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.FrobeniusTraces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InducedDetHeckeCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine DecompositionGroupAt IsFrob Rep)
open ArtinGalois.Fam
open ArtinGalois.Fam.InducedDetHeckeCharacter (rd InducedDetContinuousUnramified)

section
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

theorem rd_eq_one_of_det_indRep_eq_one {g : AbsGaloisRat} (h : (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val.det = 1) : rd A η g = 1 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  rw [rd_val_eq_det_indRep, h]
  simp

theorem rd_mul_of_indRep_mul {a b : AbsGaloisRat}
    (h : ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) (a * b) =
      ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) a * ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) b) :
    rd A η (a * b) = rd A η a * rd A η b := by
  simp only [ArtinGalois.Fam.InducedDetHeckeCharacter.rd, h, map_mul]

theorem mem_G0_of {g : AbsGaloisRat} (hg : g ∈ Gal (D.K ⊔ A.Mt)) : g ∈ ArtinGaloisProofs.F8E_8a.G0 A D.kF := by
  have le : D.kF ⊔ A.Mt ≤ D.K ⊔ A.Mt := sup_le_sup_right (sup_le D.hEK D.hFK) _
  exact gal_anti' le hg

theorem det_G0 {g : AbsGaloisRat} (hg : g ∈ ArtinGaloisProofs.F8E_8a.G0 A D.kF) :
    (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val.det =
      ∏ a, (A.psiEta η ((A.t a)⁻¹ * g * A.t a)).val 0 0 := by
  rw [ArtinGaloisProofs.F8E_8a.ind_val A η le_rfl hg, Matrix.det_diagonal]
  rfl

theorem conj_L {g : AbsGaloisRat} (hg : g ∈ ArtinGaloisProofs.F8E_8a.G0 A D.kF) (a : Fin B.p) :
    (A.t a)⁻¹ * g * A.t a ∈ Gal (D.kF ⊔ A.M) :=
  (ArtinGaloisProofs.F8E_8a.G0_entry A le_rfl hg a a).2 rfl

end

theorem induced_det_continuous_unramified_holds : InducedDetContinuousUnramified := by
  intro B D A η hη
  have hψ := ArtinGaloisProofs.DescentRationality.psiEta_rep A η hη.1
  have hnf := ArtinGaloisProofs.DescentRationality.L_nf A
  have hfd : FiniteDimensional ℚ ↥(D.kF ⊔ A.M) := hnf.to_finiteDimensional
  have hI := ArtinGaloisProofs.InducedHodgeTateWeightStep.isRep_indRep hfd hψ (ArtinGaloisProofs.DescentsExistUnique.cosets_kF_sup A)
  refine ⟨⟨fun a ha b hb => rd_mul_of_indRep_mul A η (hI.1 a ha b hb), ?_⟩, ?_⟩
  · have hc : ContinuousOn (fun g => (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val.det) (Gal D.kF) :=
      (continuous_id.matrix_det).comp_continuousOn hI.2
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    exact hc.congr fun g _ => rd_val_eq_det_indRep A η g
  · intro P hP hp g hg
    apply rd_eq_one_of_det_indRep_eq_one
    have hF : g ∈ Gal D.F := ArtinGaloisProofs.DescentsExistUnique.mem_gal_F_of_mem_gal_kF hg.2
    have h0 : g ∈ ArtinGaloisProofs.F8E_8a.G0 A D.kF := mem_G0_of A (A.unr P hP ⟨hg.1, hF⟩)
    rw [det_G0 A η h0]
    refine Finset.prod_eq_one fun a _ => ?_
    have hm : ((A.t a)⁻¹ • P).IsMaximal :=
      Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb (A.t a)⁻¹)
    have hp' : (B.p : Zb) ∉ (A.t a)⁻¹ • P := by
      rw [Ideal.mem_inv_pointwise_smul_iff, RegularReciprocity.PadicHodgeComparison.nat_smul]; exact hp
    exact ArtinGaloisProofs.DescentRationality.psiEta_inertia A η hm hp' ⟨RegularReciprocity.PadicHodgeComparison.conj_mem_inertia_smul₇ (A.t a) hg.1, conj_L A h0 a⟩

end ArtinGaloisProofs.InducedDetHeckeCharacter
