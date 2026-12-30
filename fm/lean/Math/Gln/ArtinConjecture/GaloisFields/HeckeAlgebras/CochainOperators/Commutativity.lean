import Gln.ArtinConjecture.GaloisFields.Families.GeneralizedEigenclasses.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CochainOperators.NullHomotopy
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix CategoryTheory ArtinSoluble ArtinSoluble.Z ArtinGalois.Z
open scoped Classical
noncomputable section

theorem ArtinGalois.GeneralizedEigenclassMatrices.heckeComm_holds : ArtinGalois.GeneralizedEigenclassMatrices.HeckeComm := by
  unfold ArtinGalois.GeneralizedEigenclassMatrices.HeckeComm
  intro p _ B star Mx G D w w' j j' hw hw' hj hj' i A _ y u hu
  obtain ⟨ι, r, ⟨hir⟩, h⟩ := D.summ
  obtain ⟨t1, t1', ht1, hT1, ⟨H1⟩⟩ := h w hw j hj
  obtain ⟨t2, t2', ht2, hT2, ⟨H2⟩⟩ := h w' hw' j' hj'
  have hcomm : t1 ≫ t2 = t2 ≫ t1 := ArtinGaloisProofs.SphericalSumsCommute.comm_t ht1 ht2 (ArtinGaloisProofs.SphericalSumsCommute.cochain_right_invariant_maximalCompact D hw)
  have P2 : Homotopy ((t2' ≫ t1') ≫ ι) (ι ≫ t2 ≫ t1) :=
    (Homotopy.ofEq (Category.assoc _ _ _)).trans ((H1.compLeft t2').trans
      ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((H2.compRight t1).trans
        (Homotopy.ofEq (Category.assoc _ _ _)))))
  have P1 : Homotopy ((t1' ≫ t2') ≫ ι) (ι ≫ t1 ≫ t2) :=
    (Homotopy.ofEq (Category.assoc _ _ _)).trans ((H2.compLeft t1').trans
      ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((H1.compRight t2).trans
        (Homotopy.ofEq (Category.assoc _ _ _)))))
  have Q : Homotopy ((t2' ≫ t1') ≫ ι) ((t1' ≫ t2') ≫ ι) :=
    P2.trans ((Homotopy.ofEq (by rw [hcomm])).trans P1.symm)
  have Z1 : Homotopy ((t2' ≫ t1' - t1' ≫ t2') ≫ ι) 0 := by
    rw [Preadditive.sub_comp]; exact Homotopy.equivSubZero Q
  have Z : Homotopy (t2' ≫ t1' - t1' ≫ t2') 0 :=
    (Homotopy.ofEq (Category.comp_id _).symm).trans ((hir.compLeft _).symm.trans
      ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((Z1.compRight r).trans
        (Homotopy.ofEq Limits.zero_comp))))
  refine ArtinGaloisProofs.SphericalSumsCommute.coord D.C _ Z (fun k => D.Tm w j k * D.Tm w' j' k - D.Tm w' j' k * D.Tm w j k)
    (fun k x => ?_) i A y u hu
  simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f, ModuleCat.hom_sub, ModuleCat.hom_comp,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  show (t1'.f k).hom ((t2'.f k).hom x) - (t2'.f k).hom ((t1'.f k).hom x) = _
  rw [hT2 k x, hT1 k x, hT1 k (D.Tm w' j' k *ᵥ x), hT2 k (D.Tm w j k *ᵥ x)]
  rfl
