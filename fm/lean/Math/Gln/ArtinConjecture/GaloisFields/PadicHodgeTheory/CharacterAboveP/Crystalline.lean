import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterAboveP.CrystallineUnramified
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.WeightZero
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CharacterUnramifiedAtP
open DworkFamily.St
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace Over IsAbelianProPQuotient₂)
open ArtinGalois.Fam.CharacterHodgeTateWeights (eX)
open ArtinGaloisProofs.CharacterHodgeTateWeights (eX_rep eX_one isRepL_of mem_locR_iff)

section data
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

theorem eX_crys (hA : A.Ari η) {P : Ideal Zb} (hP : Over B.p P) (h1 : ¬ LieOverSamePlace A.Gv P A.Pv)
    (h2 : ¬ LieOverSamePlace A.Gv P (A.c0 • A.Pv)) {j : Qb →+* Ql B.p} (hj : Ind j P) :
    IsCrystallineRep (localGaloisSubgroup j (D.kF ⊔ A.M) P) (pullbackToLocalGalois j (eX A η)) := by
  have r := isRepL_of (ArtinGaloisProofs.InertiaFiniteIndex.fd_G A) hj (eX_rep A η hA)
  exact ((PadicHodge.local_admissibility_laws B.p).unr 1 _ _ r fun g hg hd => by
    have hi : res j g ∈ Ine P := ((PadicHodge.trans B.p).ine P j g hj).2 hd
    exact eX_one A η (A.isW.ram P hP.1 h1 h2 (res j g) ⟨hi, (mem_locR_iff.1 hg).2⟩)).1

theorem psiEta_crys (hA : A.Ari η) {P : Ideal Zb} (hP : Over B.p P) (h1 : ¬ LieOverSamePlace A.Gv P A.Pv)
    (h2 : ¬ LieOverSamePlace A.Gv P (A.c0 • A.Pv)) {j : Qb →+* Ql B.p} (hj : Ind j P) :
    IsCrystallineRep (localGaloisSubgroup j (D.kF ⊔ A.M) P) (pullbackToLocalGalois j (A.psiEta η)) := by
  refine ((PadicHodge.local_admissibility_laws B.p).tens 1 1 _ (pullbackToLocalGalois j A.ψ) (pullbackToLocalGalois j (eX A η)) (pullbackToLocalGalois j (A.psiEta η)) fun g _ => ?_).1
    (A.crys P hP j hj) (eX_crys A η hA hP h1 h2 hj)
  ext a b
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) a 0
  obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) b 0
  simp [pullbackToLocalGalois, F0.psiEta, eX, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.reindex_apply]
  congr <;> exact Subsingleton.elim _ _

theorem psiEta_one : A.psiEta 1 = A.ψ := by
  funext g
  simp [F0.psiEta]

end data
end ArtinGaloisProofs.CharacterUnramifiedAtP
