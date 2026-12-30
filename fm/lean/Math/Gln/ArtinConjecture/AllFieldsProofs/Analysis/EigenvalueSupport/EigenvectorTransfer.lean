import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.EigenvalueLocus
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.Ultrapower
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.PatchedComplexBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.PerfectComplexModel
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.BoundedComplex
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.FamilyClosed
open CategoryTheory

theorem eig_transfer {R : Type} [CommRing R] {C D : ArtinAllFields.OperatorCalculus.Cx R} (Φ : C ⟶ D) (Ψ : D ⟶ C)
    (hΦΨ : Homotopy (Φ ≫ Ψ) (𝟙 C)) (hΨΦ : Homotopy (Ψ ≫ Φ) (𝟙 D))
    {ι : Type} (U : ι → (C ⟶ C)) (U' : ι → (D ⟶ D)) (hU : ∀ a, Homotopy (U a ≫ Φ) (Φ ≫ U' a)) (t : ι → R) :
    (∃ (n : ℤ) (h : C.homology n), h ≠ 0 ∧ ∀ a, (HomologicalComplex.homologyMap (U a) n).hom h = t a • h) ↔
      (∃ (n : ℤ) (h : D.homology n), h ≠ 0 ∧ ∀ a, (HomologicalComplex.homologyMap (U' a) n).hom h = t a • h) := by
  have e1 : ∀ n (m : C.homology n),
      (HomologicalComplex.homologyMap Ψ n).hom ((HomologicalComplex.homologyMap Φ n).hom m) = m := fun n m => by
    have := congrArg (fun φ => φ.hom m)
      (show HomologicalComplex.homologyMap Φ n ≫ HomologicalComplex.homologyMap Ψ n = 𝟙 _ by
        rw [← HomologicalComplex.homologyMap_comp, hΦΨ.homologyMap_eq, HomologicalComplex.homologyMap_id])
    simpa using this
  have e2 : ∀ n (m : D.homology n),
      (HomologicalComplex.homologyMap Φ n).hom ((HomologicalComplex.homologyMap Ψ n).hom m) = m := fun n m => by
    have := congrArg (fun φ => φ.hom m)
      (show HomologicalComplex.homologyMap Ψ n ≫ HomologicalComplex.homologyMap Φ n = 𝟙 _ by
        rw [← HomologicalComplex.homologyMap_comp, hΨΦ.homologyMap_eq, HomologicalComplex.homologyMap_id])
    simpa using this
  have e3 : ∀ a n (m : C.homology n),
      (HomologicalComplex.homologyMap Φ n).hom ((HomologicalComplex.homologyMap (U a) n).hom m) =
        (HomologicalComplex.homologyMap (U' a) n).hom ((HomologicalComplex.homologyMap Φ n).hom m) := fun a n m => by
    have := congrArg (fun φ => φ.hom m)
      (show HomologicalComplex.homologyMap (U a) n ≫ HomologicalComplex.homologyMap Φ n =
          HomologicalComplex.homologyMap Φ n ≫ HomologicalComplex.homologyMap (U' a) n by
        rw [← HomologicalComplex.homologyMap_comp, (hU a).homologyMap_eq, HomologicalComplex.homologyMap_comp])
    simpa using this
  constructor
  · rintro ⟨n, h, hne, hh⟩
    refine ⟨n, (HomologicalComplex.homologyMap Φ n).hom h, fun h0 => hne ?_, fun a => ?_⟩
    · rw [← e1 n h, h0, map_zero]
    · rw [← e3, hh a, map_smul]
  · rintro ⟨n, h, hne, hh⟩
    refine ⟨n, (HomologicalComplex.homologyMap Ψ n).hom h, fun h0 => hne ?_, fun a => ?_⟩
    · rw [← e2 n h, h0, map_zero]
    · apply_fun (HomologicalComplex.homologyMap Φ n).hom using
        (fun m m' hm => by rw [← e1 n m, hm, e1 n m'])
      rw [e3, e2, hh a, map_smul, e2]

theorem model_comm {A L : Type} [CommRing A] [CommRing L] (ι0 : A →+* L) {Y : ArtinAllFields.OperatorCalculus.Cx A} {Q : ArtinAllFields.OperatorCalculus.Cx L}
    (g0 : (ArtinAllFields.OperatorCalculus.tens ι0).cx.obj Y ⟶ Q) (h0 : Q ⟶ (ArtinAllFields.OperatorCalculus.tens ι0).cx.obj Y) (hgh : Homotopy (g0 ≫ h0) (𝟙 _))
    {ι : Type} (F : ι → (Y ⟶ Y)) (comm : ∀ a a', ArtinAllFields.OperatorCalculus.Htpy (F a ≫ F a') (F a' ≫ F a)) (a a' : ι) :
    ArtinAllFields.OperatorCalculus.Htpy ((h0 ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (F a) ≫ g0) ≫ (h0 ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (F a') ≫ g0))
      ((h0 ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (F a') ≫ g0) ≫ (h0 ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (F a) ≫ g0)) := by
  have side : ∀ a a', Homotopy ((h0 ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (F a) ≫ g0) ≫ (h0 ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (F a') ≫ g0))
      (h0 ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (F a ≫ F a') ≫ g0) := fun a a' =>
    (Homotopy.ofEq (by simp only [Category.assoc])).trans
      ((((hgh.compRight ((ArtinAllFields.OperatorCalculus.tens ι0).cx.map (F a') ≫ g0)).compLeft (h0 ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (F a)))).trans
        (Homotopy.ofEq (by simp only [Category.id_comp, Category.assoc, Functor.map_comp])))
  obtain ⟨H⟩ := comm a a'
  exact ⟨(side a a').trans (((((ArtinAllFields.OperatorCalculus.tens ι0).F.mapHomotopy H).compRight g0).compLeft h0).trans (side a' a).symm)⟩

theorem exists_eigenvector_baseChange_iff {A L K : Type} [CommRing A] [CommRing L] [CommRing K] (ι0 : A →+* L) (g : L →+* K)
    {Y : ArtinAllFields.OperatorCalculus.Cx A} {Yl Q : ArtinAllFields.OperatorCalculus.Cx L} {C : ArtinAllFields.OperatorCalculus.Cx K}
    (e1 : Yl ≅ (ArtinAllFields.OperatorCalculus.tens ι0).cx.obj Y) (e2 : C ≅ (ArtinAllFields.OperatorCalculus.tens g).cx.obj Yl)
    (g0 : (ArtinAllFields.OperatorCalculus.tens ι0).cx.obj Y ⟶ Q) (h0 : Q ⟶ (ArtinAllFields.OperatorCalculus.tens ι0).cx.obj Y)
    (hgh : Homotopy (g0 ≫ h0) (𝟙 _)) (hhg : Homotopy (h0 ≫ g0) (𝟙 _))
    {ι : Type} (opY : ι → (Y ⟶ Y)) (opYl : ι → (Yl ⟶ Yl)) (opC : ι → (C ⟶ C))
    (he1 : ∀ a, opYl a ≫ e1.hom = e1.hom ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (opY a))
    (he2 : ∀ a, opC a ≫ e2.hom = e2.hom ≫ (ArtinAllFields.OperatorCalculus.tens g).cx.map (opYl a)) (lam : ι → K) :
    (∃ (n : ℤ) (h : C.homology n), h ≠ 0 ∧ ∀ a, (HomologicalComplex.homologyMap (opC a) n).hom h = lam a • h) ↔
      (∃ (n : ℤ) (h : ((ArtinAllFields.OperatorCalculus.tens g).cx.obj Q).homology n), h ≠ 0 ∧ ∀ a,
        (HomologicalComplex.homologyMap ((ArtinAllFields.OperatorCalculus.tens g).cx.map (h0 ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (opY a) ≫ g0)) n).hom h =
          lam a • h) := by
  refine eig_transfer (e2.hom ≫ (ArtinAllFields.OperatorCalculus.tens g).cx.map (e1.hom ≫ g0))
    ((ArtinAllFields.OperatorCalculus.tens g).cx.map (h0 ≫ e1.inv) ≫ e2.inv) ?_ ?_ _ _ (fun a => ?_) lam
  · refine (Homotopy.ofEq ?_).trans
      (((((ArtinAllFields.OperatorCalculus.tens g).F.mapHomotopy ((hgh.compRight e1.inv).compLeft e1.hom)).compRight e2.inv).compLeft e2.hom).trans
        (Homotopy.ofEq ?_))
    · simp only [Category.assoc, Functor.map_comp]
    · simp
  · refine (Homotopy.ofEq ?_).trans (((ArtinAllFields.OperatorCalculus.tens g).F.mapHomotopy hhg).trans (Homotopy.ofEq ?_))
    · simp only [Category.assoc, Functor.map_comp]; simp
    · simp
  · have eqA : opC a ≫ e2.hom ≫ (ArtinAllFields.OperatorCalculus.tens g).cx.map (e1.hom ≫ g0) =
        e2.hom ≫ (ArtinAllFields.OperatorCalculus.tens g).cx.map (e1.hom ≫ 𝟙 _ ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (opY a) ≫ g0) := by
      rw [← Category.assoc, he2 a, Category.assoc, ← Functor.map_comp, ← Category.assoc, he1 a]
      simp only [Category.assoc, Category.id_comp]
    have eqB : e2.hom ≫ (ArtinAllFields.OperatorCalculus.tens g).cx.map (e1.hom ≫ (g0 ≫ h0) ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (opY a) ≫ g0) =
        (e2.hom ≫ (ArtinAllFields.OperatorCalculus.tens g).cx.map (e1.hom ≫ g0)) ≫
          (ArtinAllFields.OperatorCalculus.tens g).cx.map (h0 ≫ (ArtinAllFields.OperatorCalculus.tens ι0).cx.map (opY a) ≫ g0) := by
      simp only [Category.assoc, Functor.map_comp]
    exact (Homotopy.ofEq eqA).trans
      ((((ArtinAllFields.OperatorCalculus.tens g).F.mapHomotopy
        ((hgh.compRight ((ArtinAllFields.OperatorCalculus.tens ι0).cx.map (opY a) ≫ g0)).compLeft e1.hom)).compLeft e2.hom).symm.trans
        (Homotopy.ofEq eqB))

end ArtinAllFieldsProofs.InducedTowerSupport.FamilyClosed
