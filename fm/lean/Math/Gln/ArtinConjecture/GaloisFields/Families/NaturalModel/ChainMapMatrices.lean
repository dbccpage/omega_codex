import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.NaturalityAndBaseChange
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelOperatorsCoeffChange
open ArtinGalois.Fam.FiniteModelHeckeGalois (pw)
open ArtinGalois.Fam

section mat
variable {A : Type} [CommRing A] {rkZ : ℕ → ℕ} {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A}
  {hdd : ∀ i, dZ (i + 1) * dZ i = 0}

def matOf {i j : ℕ} (g : (BaseChangedMatrixComplex dZ hdd (RingHom.id A)).X i ⟶ (BaseChangedMatrixComplex dZ hdd (RingHom.id A)).X j) :
    Matrix (Fin (rkZ j)) (Fin (rkZ i)) A :=
  LinearMap.toMatrix' (g.hom : (Fin (rkZ i) → A) →ₗ[A] (Fin (rkZ j) → A))

def mat (X : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (i : ℕ) : Matrix (Fin (rkZ i)) (Fin (rkZ i)) A :=
  matOf (X.f i)

theorem matOf_mulVec {i j : ℕ} (g : (BaseChangedMatrixComplex dZ hdd (RingHom.id A)).X i ⟶ (BaseChangedMatrixComplex dZ hdd (RingHom.id A)).X j)
    (v : Fin (rkZ i) → A) : matOf g *ᵥ v = g.hom v := LinearMap.toMatrix'_mulVec _ _

theorem mat_mulVec (X : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (i : ℕ) (v : Fin (rkZ i) → A) :
    mat X i *ᵥ v = (X.f i).hom v := matOf_mulVec _ _

theorem matOf_comp {i j l : ℕ} (g : (BaseChangedMatrixComplex dZ hdd (RingHom.id A)).X i ⟶ (BaseChangedMatrixComplex dZ hdd (RingHom.id A)).X j)
    (g' : (BaseChangedMatrixComplex dZ hdd (RingHom.id A)).X j ⟶ (BaseChangedMatrixComplex dZ hdd (RingHom.id A)).X l) :
    matOf (g ≫ g') = matOf g' * matOf g := LinearMap.toMatrix'_comp _ _

theorem matOf_add {i j : ℕ} (g g' : (BaseChangedMatrixComplex dZ hdd (RingHom.id A)).X i ⟶ (BaseChangedMatrixComplex dZ hdd (RingHom.id A)).X j) :
    matOf (g + g') = matOf g + matOf g' := map_add LinearMap.toMatrix' _ _

theorem matOf_d (i : ℕ) : matOf ((BaseChangedMatrixComplex dZ hdd (RingHom.id A)).d i (i + 1)) = dZ i := by
  apply Matrix.ext_of_mulVec_single
  intro k
  refine (matOf_mulVec _ _).trans ?_
  simp [BaseChangedMatrixComplex, toCC]
  exact (Matrix.mulVecLin_apply (dZ i) _).trans (Matrix.mulVec_single_one (dZ i) k)

theorem mat_cm (X : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) : IsCM dZ dZ (mat X) := by
  intro i
  have e := congrArg matOf (X.comm i (i + 1))
  rwa [matOf_comp, matOf_comp, matOf_d] at e

theorem mat_id (i : ℕ) : mat (𝟙 (BaseChangedMatrixComplex dZ hdd (RingHom.id A))) i = 1 := LinearMap.toMatrix'_id

theorem mat_comp (X Y : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (i : ℕ) :
    mat (X ≫ Y) i = mat Y i * mat X i := matOf_comp _ _

theorem mat_smul (a : A) (X : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (i : ℕ) :
    mat (a • X) i = a • mat X i := map_smul LinearMap.toMatrix' a _

theorem mat_compPow (X : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (k i : ℕ) :
    mat (pw X k) i = mat X i ^ k := by
  induction k with
  | zero => rw [pow_zero]; exact mat_id i
  | succ k ih => rw [pow_succ', ← ih]; exact mat_comp _ _ _

theorem chainHomotopic_mat_of_homotopy {X Y : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)} (h : Homotopy X Y) :
    ChainHomotopic dZ (mat X) (mat Y) := by
  refine ⟨fun i => matOf (h.hom (i + 1) i), ?_, ?_⟩
  · have e := congrArg matOf (h.comm 0)
    rw [dNext_eq h.hom (show (ComplexShape.up ℕ).Rel 0 1 from rfl), prevD_eq_zero] at e
    · rw [add_zero, matOf_add, matOf_comp, matOf_d] at e
      change matOf (X.f 0) - matOf (Y.f 0) = _
      rw [e]; exact add_sub_cancel_right _ _
    · simp
  · intro i
    have e := congrArg matOf (h.comm (i + 1))
    rw [dNext_eq h.hom (show (ComplexShape.up ℕ).Rel (i + 1) (i + 1 + 1) from rfl),
      prevD_eq h.hom (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl), matOf_add, matOf_add, matOf_comp,
      matOf_comp, matOf_d, matOf_d] at e
    change matOf (X.f (i + 1)) - matOf (Y.f (i + 1)) = _
    rw [e, add_sub_cancel_right]
    exact add_comm _ _

theorem eq_baseChangedChainMap {R : Type} [CommRing R] (φ : A →+* R) (X : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A))
    (XR : BaseChangedMatrixComplex dZ hdd φ ⟶ BaseChangedMatrixComplex dZ hdd φ)
    (h : ∀ (q : ℕ) (v : Fin (rkZ q) → A), (XR.f q).hom (fun k => φ (v k)) = fun k => φ ((X.f q).hom v k)) :
    XR = BaseChangedMatrixComplexHom dZ hdd φ (mat X) (mat_cm X) := by
  refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have e : ((BaseChangedMatrixComplexHom dZ hdd φ (mat X) (mat_cm X)).f q).hom x = (mat X q).map φ *ᵥ x := by
    simp [BaseChangedMatrixComplexHom, toCCHom]
    rfl
  rw [e]
  have hx : (XR.f q).hom = ((mat X q).map φ).mulVecLin := by
    refine LinearMap.pi_ext fun k a => ?_
    have ha : (Pi.single k a : Fin (rkZ q) → R) = a • (fun l => φ ((Pi.single k (1 : A) : Fin (rkZ q) → A) l)) := by
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [Pi.single_eq_of_ne hl]
    rw [ha]
    refine (LinearMap.map_smul (XR.f q).hom a _).trans ((congrArg (a • ·) (h q (Pi.single k 1))).trans ?_)
    refine Eq.trans ?_ (LinearMap.map_smul ((mat X q).map φ).mulVecLin a _).symm
    congr 1
    funext l
    rw [Matrix.mulVecLin_apply, ← mat_mulVec, RingHom.map_mulVec]
    rfl
  exact LinearMap.congr_fun hx x

end mat

section htp
variable {K : Type} [CommRing K] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) K}

theorem chainHomotopic_congr {t t' u u' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) K} (h : ChainHomotopic d t u)
    (ht : ∀ i, t i = t' i) (hu : ∀ i, u i = u' i) : ChainHomotopic d t' u' :=
  funext ht ▸ funext hu ▸ h

end htp

section cat
variable {C : Type*} [Category C] [Preadditive C] {ι : Type*} {c : ComplexShape ι} {P Q : HomologicalComplex C c}

theorem homotopy_conj_compPow (a : Q ⟶ P) (b : P ⟶ Q) (h1 : Homotopy (a ≫ b) (𝟙 Q)) (h2 : Homotopy (b ≫ a) (𝟙 P)) (X : P ⟶ P)
    (k : ℕ) : Nonempty (Homotopy (a ≫ pw X k ≫ b) (pw (a ≫ X ≫ b) k)) := by
  induction k with
  | zero => exact ⟨(Homotopy.ofEq (by simp [pw])).trans h1⟩
  | succ k ih =>
    obtain ⟨ih⟩ := ih
    refine ⟨(Homotopy.ofEq ?_).trans ((((h2.compLeft (a ≫ pw X k)).symm.compRight (X ≫ b))).trans
      ((Homotopy.ofEq ?_).trans (ih.compRight (a ≫ X ≫ b))))⟩
    · simp [pw]
    · simp

theorem comp_conj (a : Q ⟶ P) (b : P ⟶ Q) (h2 : Homotopy (b ≫ a) (𝟙 P)) (X Y : P ⟶ P) :
    Nonempty (Homotopy (a ≫ (X ≫ Y) ≫ b) ((a ≫ X ≫ b) ≫ (a ≫ Y ≫ b))) :=
  ⟨(Homotopy.ofEq (by simp)).trans (((h2.compLeft (a ≫ X)).symm.compRight (Y ≫ b)).trans
    (Homotopy.ofEq (by simp)))⟩

theorem to_conj (a : Q ⟶ P) (b : P ⟶ Q) (h2 : Homotopy (b ≫ a) (𝟙 P)) (X : P ⟶ P) :
    Nonempty (Homotopy (X ≫ b) (b ≫ a ≫ X ≫ b)) :=
  ⟨(Homotopy.ofEq (by simp)).trans ((h2.symm.compRight (X ≫ b)).trans (Homotopy.ofEq (by simp)))⟩

end cat
end ArtinGaloisProofs.ModelOperatorsCoeffChange
