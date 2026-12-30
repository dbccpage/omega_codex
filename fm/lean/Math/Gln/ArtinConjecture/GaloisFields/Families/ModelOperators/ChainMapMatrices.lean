import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.CoefficientChange
set_option autoImplicit false
open CategoryTheory Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelChainMapMatrices
section mat
variable {A R : Type} [CommRing A] [CommRing R] {rkZ : ℕ → ℕ}
  {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A} {hdd : ∀ i, dZ (i + 1) * dZ i = 0}

def lin {φ : A →+* R} {i j : ℕ} (g : (BaseChangedMatrixComplex dZ hdd φ).X i ⟶ (BaseChangedMatrixComplex dZ hdd φ).X j) :
    (Fin (rkZ i) → R) →ₗ[R] (Fin (rkZ j) → R) := g.hom

theorem lin_comp {φ : A →+* R} {i j k : ℕ} (g : (BaseChangedMatrixComplex dZ hdd φ).X i ⟶ (BaseChangedMatrixComplex dZ hdd φ).X j)
    (g' : (BaseChangedMatrixComplex dZ hdd φ).X j ⟶ (BaseChangedMatrixComplex dZ hdd φ).X k) : lin (g ≫ g') = lin g' ∘ₗ lin g := rfl

theorem lin_add {φ : A →+* R} {i j : ℕ} (g g' : (BaseChangedMatrixComplex dZ hdd φ).X i ⟶ (BaseChangedMatrixComplex dZ hdd φ).X j) :
    lin (g + g') = lin g + lin g' := rfl

theorem lin_d (φ : A →+* R) (i : ℕ) : lin ((BaseChangedMatrixComplex dZ hdd φ).d i (i + 1)) = ((dZ i).map φ).mulVecLin := by
  unfold lin; simp [BaseChangedMatrixComplex, toCC, CochainComplex.of_d]

theorem lin_ZH_f (φ : A →+* R) (t : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (ht : IsCM dZ dZ t) (i : ℕ) :
    lin ((BaseChangedMatrixComplexHom dZ hdd φ t ht).f i) = ((t i).map φ).mulVecLin := by
  unfold lin; simp [BaseChangedMatrixComplexHom, toCCHom]; rfl

def mOf (g : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (i : ℕ) : Matrix (Fin (rkZ i)) (Fin (rkZ i)) A :=
  LinearMap.toMatrix' (lin (g.f i))

theorem eq_of_mulVecLin_eq {m k : ℕ} {M N : Matrix (Fin m) (Fin k) A} (h : M.mulVecLin = N.mulVecLin) : M = N :=
  Matrix.toLin'.injective h

theorem mul_lin {m k l : ℕ} (M : Matrix (Fin m) (Fin k) A) (N : Matrix (Fin k) (Fin l) A) :
    (M * N).mulVecLin = M.mulVecLin ∘ₗ N.mulVecLin := Matrix.mulVecLin_mul M N

theorem mulVecLin_sub_eq {m k : ℕ} (M N : Matrix (Fin m) (Fin k) A) :
    (M - N).mulVecLin = M.mulVecLin - N.mulVecLin := LinearMap.ext fun v => Matrix.sub_mulVec M N v

theorem mulVecLin_add_eq {m k : ℕ} (M N : Matrix (Fin m) (Fin k) A) :
    (M + N).mulVecLin = M.mulVecLin + N.mulVecLin := LinearMap.ext fun v => Matrix.add_mulVec M N v

theorem mulVecLin_toMatrix_eq {m k : ℕ} (f : (Fin k → A) →ₗ[A] (Fin m → A)) : (LinearMap.toMatrix' f).mulVecLin = f :=
  Matrix.toLin'_toMatrix' f

theorem mOf_lin (g : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (i : ℕ) :
    (mOf g i).mulVecLin = lin (g.f i) := by
  unfold mOf; exact Matrix.toLin'_toMatrix' _

theorem lin_d_id (i : ℕ) : lin ((BaseChangedMatrixComplex dZ hdd (RingHom.id A)).d i (i + 1)) = (dZ i).mulVecLin := by
  rw [lin_d]; simp

theorem mOf_comp (g g' : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (i : ℕ) :
    mOf (g ≫ g') i = mOf g' i * mOf g i := by
  refine eq_of_mulVecLin_eq ?_
  rw [mul_lin, mOf_lin, mOf_lin, mOf_lin, HomologicalComplex.comp_f, lin_comp]

theorem isCM_mOf_hom (g : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) : IsCM dZ dZ (mOf g) := by
  intro i
  refine eq_of_mulVecLin_eq ?_
  rw [mul_lin, mul_lin, mOf_lin, mOf_lin, ← lin_d_id, ← lin_comp, ← lin_comp, g.comm]

theorem mOf_nat (φ : A →+* R) (gA : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A))
    (gR : BaseChangedMatrixComplex dZ hdd φ ⟶ BaseChangedMatrixComplex dZ hdd φ)
    (h : ∀ i (v : Fin (rkZ i) → A), lin (gR.f i) (fun k => φ (v k)) = fun k => φ (lin (gA.f i) v k)) :
    gR = BaseChangedMatrixComplexHom dZ hdd φ (mOf gA) (isCM_mOf_hom gA) := by
  ext i : 1
  apply ModuleCat.hom_ext
  change lin (gR.f i) = lin ((BaseChangedMatrixComplexHom dZ hdd φ (mOf gA) (isCM_mOf_hom gA)).f i)
  rw [lin_ZH_f]
  refine LinearMap.pi_ext fun s x => ?_
  have hs : (Pi.single s x : Fin (rkZ i) → R) = x • fun k => φ ((Pi.single s (1 : A) : Fin (rkZ i) → A) k) := by
    ext k; by_cases hk : k = s
    · subst hk; simp
    · simp [Pi.single_apply, hk]
  rw [hs, map_smul, map_smul, h]
  congr 1
  ext k
  show φ _ = (_ *ᵥ (⇑φ ∘ (Pi.single s (1 : A) : Fin (rkZ i) → A))) k
  rw [← RingHom.map_mulVec, ← Matrix.mulVecLin_apply, mOf_lin]

theorem chainHomotopic_mOf_of_homotopy (g g' : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (H : Homotopy g g') :
    ChainHomotopic dZ (mOf g) (mOf g') := by
  refine ⟨fun i => LinearMap.toMatrix' (lin (H.hom (i + 1) i)), ?_, ?_⟩
  · refine eq_of_mulVecLin_eq ?_
    have h := congrArg lin (H.comm 0)
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, add_zero, lin_add, lin_comp,
      lin_d_id] at h
    dsimp only
    rw [mulVecLin_sub_eq, mul_lin, mOf_lin, mOf_lin, mulVecLin_toMatrix_eq, h]
    abel
  · intro i
    refine eq_of_mulVecLin_eq ?_
    have h := congrArg lin (H.comm (i + 1))
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex, lin_add, lin_add, lin_comp, lin_comp,
      lin_d_id, lin_d_id] at h
    dsimp only
    rw [mulVecLin_sub_eq, mulVecLin_add_eq, mul_lin, mul_lin, mOf_lin, mOf_lin, mulVecLin_toMatrix_eq, mulVecLin_toMatrix_eq, h]
    abel
end mat
end ArtinGaloisProofs.ModelChainMapMatrices
