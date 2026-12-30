import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroModel.NaturalCoefficients
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.CoefficientChange
set_option autoImplicit false
open CategoryTheory Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices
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

theorem lin_ZH_f_eq_mulVecLin (φ : A →+* R) (t : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (ht : IsCM dZ dZ t) (i : ℕ) :
    lin ((BaseChangedMatrixComplexHom dZ hdd φ t ht).f i) = ((t i).map φ).mulVecLin := by
  unfold lin; simp [BaseChangedMatrixComplexHom, toCCHom]; rfl

def mOf (g : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (i : ℕ) : Matrix (Fin (rkZ i)) (Fin (rkZ i)) A :=
  LinearMap.toMatrix' (lin (g.f i))

theorem matrix_ext_mulVecLin {m k : ℕ} {M N : Matrix (Fin m) (Fin k) A} (h : M.mulVecLin = N.mulVecLin) : M = N :=
  Matrix.toLin'.injective h

theorem mul_lin {m k l : ℕ} (M : Matrix (Fin m) (Fin k) A) (N : Matrix (Fin k) (Fin l) A) :
    (M * N).mulVecLin = M.mulVecLin ∘ₗ N.mulVecLin := Matrix.mulVecLin_mul M N

theorem matrix_mulVecLin_sub {m k : ℕ} (M N : Matrix (Fin m) (Fin k) A) :
    (M - N).mulVecLin = M.mulVecLin - N.mulVecLin := LinearMap.ext fun v => Matrix.sub_mulVec M N v

theorem matrix_mulVecLin_add {m k : ℕ} (M N : Matrix (Fin m) (Fin k) A) :
    (M + N).mulVecLin = M.mulVecLin + N.mulVecLin := LinearMap.ext fun v => Matrix.add_mulVec M N v

theorem mulVecLin_toMatrix {m k : ℕ} (f : (Fin k → A) →ₗ[A] (Fin m → A)) : (LinearMap.toMatrix' f).mulVecLin = f :=
  Matrix.toLin'_toMatrix' f

theorem mOf_lin (g : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (i : ℕ) :
    (mOf g i).mulVecLin = lin (g.f i) := by
  unfold mOf; exact Matrix.toLin'_toMatrix' _

theorem lin_d_id (i : ℕ) : lin ((BaseChangedMatrixComplex dZ hdd (RingHom.id A)).d i (i + 1)) = (dZ i).mulVecLin := by
  rw [lin_d]; simp

theorem mOf_comp (g g' : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (i : ℕ) :
    mOf (g ≫ g') i = mOf g' i * mOf g i := by
  refine matrix_ext_mulVecLin ?_
  rw [mul_lin, mOf_lin, mOf_lin, mOf_lin, HomologicalComplex.comp_f, lin_comp]

theorem isCM_mOf (g : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) : IsCM dZ dZ (mOf g) := by
  intro i
  refine matrix_ext_mulVecLin ?_
  rw [mul_lin, mul_lin, mOf_lin, mOf_lin, ← lin_d_id, ← lin_comp, ← lin_comp, g.comm]

theorem mOf_nat (φ : A →+* R) (gA : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A))
    (gR : BaseChangedMatrixComplex dZ hdd φ ⟶ BaseChangedMatrixComplex dZ hdd φ)
    (h : ∀ i (v : Fin (rkZ i) → A), lin (gR.f i) (fun k => φ (v k)) = fun k => φ (lin (gA.f i) v k)) :
    gR = BaseChangedMatrixComplexHom dZ hdd φ (mOf gA) (isCM_mOf gA) := by
  ext i : 1
  apply ModuleCat.hom_ext
  change lin (gR.f i) = lin ((BaseChangedMatrixComplexHom dZ hdd φ (mOf gA) (isCM_mOf gA)).f i)
  rw [lin_ZH_f_eq_mulVecLin]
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

theorem chainHomotopic_mOf (g g' : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A)) (H : Homotopy g g') :
    ChainHomotopic dZ (mOf g) (mOf g') := by
  refine ⟨fun i => LinearMap.toMatrix' (lin (H.hom (i + 1) i)), ?_, ?_⟩
  · refine matrix_ext_mulVecLin ?_
    have h := congrArg lin (H.comm 0)
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, add_zero, lin_add, lin_comp,
      lin_d_id] at h
    dsimp only
    rw [matrix_mulVecLin_sub, mul_lin, mOf_lin, mOf_lin, mulVecLin_toMatrix, h]
    abel
  · intro i
    refine matrix_ext_mulVecLin ?_
    have h := congrArg lin (H.comm (i + 1))
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex, lin_add, lin_add, lin_comp, lin_comp,
      lin_d_id, lin_d_id] at h
    dsimp only
    rw [matrix_mulVecLin_sub, matrix_mulVecLin_add, mul_lin, mul_lin, mOf_lin, mOf_lin, mulVecLin_toMatrix, mulVecLin_toMatrix, h]
    abel
end mat
end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices


set_option autoImplicit false
open CategoryTheory Matrix NumberField ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices
open DworkFamily.St (Ql)
section cd
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : LevelWeightDiamondAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {R : Type} [CommRing R] [Algebra c.O R] {φR : f.range →+* R}
  {hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o} {ε : FiniteAdelicGL₁₁ D → Rˣ}


theorem coeffChangeModule_map_add (m m' : @MaW B D c _ _ (DescendedBasicLattice c W0) f.range _ (algG f)) :
    coeffChangeModule W0 f φR hφ (m + m') = coeffChangeModule W0 f φR hφ m + coeffChangeModule W0 f φR hφ m' := by
  letI := algG f
  exact map_add (LinearMap.rTensor (DescendedBasicLattice c W0) (coeffRingLinearMap f φR hφ)) m m'

theorem coeffChangeModule_map_smul (a : f.range) (m : @MaW B D c _ _ (DescendedBasicLattice c W0) f.range _ (algG f)) :
    letI := algG f
    coeffChangeModule W0 f φR hφ (a • m) = φR a • coeffChangeModule W0 f φR hφ m := by
  letI := algG f
  induction m using TensorProduct.induction_on with
  | zero => simp [coeffChangeModule]
  | tmul x v =>
    rw [TensorProduct.smul_tmul']
    simp only [coeffChangeModule, LinearMap.rTensor_tmul]
    rw [TensorProduct.smul_tmul']
    congr 1
    exact map_mul φR a x
  | add x y hx hy =>
    rw [smul_add, coeffChangeModule_map_add, coeffChangeModule_map_add, hx, hy, smul_add]

end cd

section cd2
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : LevelWeightDiamondAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {R : Type} [CommRing R] [Algebra c.O R] {φR : f.range →+* R}
  {hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o} {ε : FiniteAdelicGL₁₁ D → Rˣ}

theorem coeffChangeModule_sub (m m' : @MaW B D c _ _ (DescendedBasicLattice c W0) f.range _ (algG f)) :
    coeffChangeModule W0 f φR hφ (m - m') = coeffChangeModule W0 f φR hφ m - coeffChangeModule W0 f φR hφ m' := by
  letI := algG f
  exact map_sub (LinearMap.rTensor (DescendedBasicLattice c W0) (coeffRingLinearMap f φR hφ)) m m'

theorem rel_cochainMap (ψR : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)
    (ψA : (letI := algG f; TwistedWeightCochains (R := f.range) c W0 n cc (nebentypusUnitOverRange f) ⟶ TwistedWeightCochains (R := f.range) c W0 n cc (nebentypusUnitOverRange f)))
    (h : ∀ y' y, IsCoefficientChangeOf W0 f cc φR hφ ε y' y → IsCoefficientChangeOf W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D ψR y') (ArtinGalois.Fam.Rep.fn D ψA y))
    (q : ℕ) (y' y) (hy : IsCochainCoeffChange W0 f cc φR hφ ε q y' y) :
    IsCochainCoeffChange W0 f cc φR hφ ε q (((cochainMapOfHom D ψR).f q).hom y') (((letI := algG f; cochainMapOfHom D ψA).f q).hom y) :=
  fun σ => h _ _ (hy σ)

theorem rel_lin (FR GR : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
    (FA GA : (letI := algG f; LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f))))
    (sA tA : f.range) (s t : R) (hs : φR sA = s) (ht : φR tA = t)
    (hF : ∀ q y' y, IsCochainCoeffChange W0 f cc φR hφ ε q y' y → IsCochainCoeffChange W0 f cc φR hφ ε q ((FR.f q).hom y') ((FA.f q).hom y))
    (hG : ∀ q y' y, IsCochainCoeffChange W0 f cc φR hφ ε q y' y → IsCochainCoeffChange W0 f cc φR hφ ε q ((GR.f q).hom y') ((GA.f q).hom y))
    (q : ℕ) (y' y) (hy : IsCochainCoeffChange W0 f cc φR hφ ε q y' y) :
    IsCochainCoeffChange W0 f cc φR hφ ε q (((s • FR - t • GR).f q).hom y') (((letI := algG f; sA • FA - tA • GA).f q).hom y) := by
  letI := algG f
  intro σ g
  have e1 := hF q y' y hy σ g
  have e2 := hG q y' y hy σ g
  change (s • ((FR.f q).hom y' σ).1 g - t • ((GR.f q).hom y' σ).1 g) =
    coeffChangeModule W0 f φR hφ (sA • ((FA.f q).hom y σ).1 g - tA • ((GA.f q).hom y σ).1 g)
  rw [coeffChangeModule_sub, coeffChangeModule_map_smul, coeffChangeModule_map_smul, hs, ht, ← e1, ← e2]

theorem map_qz₂ {A : Type} [CommRing A] (φ : A →+* R) (x : A) (hx : IsUnit x) (e : ℤ) : φ (ringZPow x e) = ringZPow (φ x) e := by
  unfold ringZPow
  split_ifs
  · exact map_pow _ _ _
  · rw [map_pow]
    congr 1
    obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit]
    have : φ (u : A) = ((Units.map φ.toMonoidHom u : Rˣ) : R) := rfl
    rw [this, Ring.inverse_unit]
    rfl
end cd2
end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices


set_option autoImplicit false
open CategoryTheory Matrix NumberField ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices
open DworkFamily.St (Ql)

section htp
variable {V : Type*} [Category V] [Preadditive V] {ι : Type*} {cs : ComplexShape ι} {X Y : HomologicalComplex V cs}

def homotopyConj (a : Y ⟶ X) (b : X ⟶ Y) (h : Homotopy (b ≫ a) (𝟙 X)) (P : X ⟶ X) :
    Homotopy (P ≫ b) (b ≫ (a ≫ P ≫ b)) :=
  (Homotopy.ofEq (by simp)).trans ((h.compRight (P ≫ b)).symm.trans (Homotopy.ofEq (by simp [Category.assoc])))

def kH (a : Y ⟶ X) (b : X ⟶ Y) (h : Homotopy (b ≫ a) (𝟙 X)) (P Q : X ⟶ X) :
    Homotopy ((a ≫ P ≫ b) ≫ (a ≫ Q ≫ b)) (a ≫ (P ≫ Q) ≫ b) :=
  (Homotopy.ofEq (by simp [Category.assoc])).trans (((h.compLeft (a ≫ P)).compRight (Q ≫ b)).trans
    (Homotopy.ofEq (by simp [Category.assoc])))
end htp

section bij
variable {R : Type} [CommRing R] {X Y : CochainComplex (ModuleCat R) ℕ}

theorem bij_of (a : Y ⟶ X) (b : X ⟶ Y) (h1 : Homotopy (a ≫ b) (𝟙 Y)) (h2 : Homotopy (b ≫ a) (𝟙 X)) (i : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap b i).hom := by
  have e1 := h1.homologyMap_eq i
  have e2 := h2.homologyMap_eq i
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at e1 e2
  have k1 : ∀ u, (HomologicalComplex.homologyMap b i).hom ((HomologicalComplex.homologyMap a i).hom u) = u :=
    fun u => by simpa using congrArg (fun m => ModuleCat.Hom.hom m u) e1
  have k2 : ∀ u, (HomologicalComplex.homologyMap a i).hom ((HomologicalComplex.homologyMap b i).hom u) = u :=
    fun u => by simpa using congrArg (fun m => ModuleCat.Hom.hom m u) e2
  exact Function.bijective_iff_has_inverse.mpr ⟨_, k2, k1⟩
end bij

section ops
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {R : Type} [CommRing R] [Algebra c.O R] {W0 : BasicWeightData D}
  {cc : ℕ} {ε : FiniteAdelicGL₁₁ D → Rˣ}

theorem cochainMap_comp₂ (ψ ψ' : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε) : cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ' = cochainMapOfHom D (ψ ≫ ψ') :=
  ((groupCohomology.cochainsFunctor R (GL (Fin D.N) D.K)).map_comp ψ ψ').symm

theorem cochainMap_id₂ : cochainMapOfHom D (𝟙 (TwistedWeightCochains c W0 n cc ε)) = 𝟙 _ :=
  (groupCohomology.cochainsFunctor R (GL (Fin D.N) D.K)).map_id _

set_option maxHeartbeats 1600000 in
theorem comb_comm (a b a' b' : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε) (h1 : a ≫ a' = a' ≫ a) (h2 : a ≫ b' = b' ≫ a)
    (h3 : b ≫ a' = a' ≫ b) (h4 : b ≫ b' = b' ≫ b) (s t s' t' : R) :
    (s • cochainMapOfHom D a - t • cochainMapOfHom D b) ≫ (s' • cochainMapOfHom D a' - t' • cochainMapOfHom D b') =
      (s' • cochainMapOfHom D a' - t' • cochainMapOfHom D b') ≫ (s • cochainMapOfHom D a - t • cochainMapOfHom D b) := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, cochainMap_comp₂, h1, h2, h3,
    h4, smul_sub, smul_smul]
  rw [mul_comm s' s, mul_comm s' t, mul_comm t' s, mul_comm t' t]
  abel

variable (D) in
def pOf (op : FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)) (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ) :
    TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε :=
  if h : i < B.b + 2 then op (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, h⟩))) ) else 𝟙 _

variable (D) in
def mOfOp (op : FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)) (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ) :
    TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε :=
  if h : i < B.b + 1 then op (Sum.inr (Sum.inr (Sum.inr (w, ⟨i, h⟩)))) else 𝟙 _

def PsiOf (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)) :
    (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N) →
      (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)) :=
  Sum.elim (Sum.elim (UOperatorOverRing ψU ψP) (NOperatorOverRing ψP ψM)) (fun t => cochainMapOfHom D (ψT t.1 t.2))

set_option maxHeartbeats 800000 in
theorem psi_form (op : FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)) (x : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N)) :
    ∃ (s t : R) (a b : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε), (a = 𝟙 _ ∨ ∃ z, a = op z) ∧ (b = 𝟙 _ ∨ ∃ z, b = op z) ∧
      PsiOf (fun w j => op (Sum.inl (w, j))) (fun w => op (Sum.inr (Sum.inl w))) (pOf D op) (mOfOp D op) x =
        s • cochainMapOfHom D a - t • cochainMapOfHom D b := by
  have hb1 : B.b + 1 < B.b + 2 := Nat.lt_succ_self _
  rcases x with ((w | w) | (⟨w, i⟩ | ⟨w, i⟩)) | t
  · exact ⟨1, 0, op (Sum.inr (Sum.inl w)), 𝟙 _, Or.inr ⟨_, rfl⟩, Or.inl rfl, by simp [PsiOf, UOperatorOverRing]⟩
  · exact ⟨1, 0, op (Sum.inr (Sum.inr (Sum.inl (w, ⟨B.b + 1, hb1⟩)))), 𝟙 _, Or.inr ⟨_, rfl⟩, Or.inl rfl,
      by simp [PsiOf, UOperatorOverRing, pOf, hb1]⟩
  · refine ⟨(-1 : R) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : R)
        (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ)),
      (-1 : R) ^ i.val * (Nat.choose (B.b + 1) i.val : R),
      op (Sum.inr (Sum.inr (Sum.inl (w, i)))), 𝟙 _, Or.inr ⟨_, rfl⟩, Or.inl rfl, ?_⟩
    simp only [PsiOf, Sum.elim_inl, Sum.elim_inr, NOperatorOverRing, pOf, dif_pos i.isLt, cochainMap_id₂]
  · refine ⟨(-1 : R) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : R) ((i.val * (i.val + 1) / 2 : ℕ) : ℤ),
      (Nat.choose B.b i.val : R),
      op (Sum.inr (Sum.inr (Sum.inr (w, i)))), op (Sum.inr (Sum.inr (Sum.inl (w, ⟨B.b + 1, hb1⟩)))),
      Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, ?_⟩
    simp only [PsiOf, Sum.elim_inl, Sum.elim_inr, NOperatorOverRing, pOf, mOfOp, dif_pos i.isLt, dif_pos hb1]
  · exact ⟨1, 0, op (Sum.inl t), 𝟙 _, Or.inr ⟨_, rfl⟩, Or.inl rfl, by simp [PsiOf]⟩

set_option maxHeartbeats 800000 in
theorem psi_comm (op : FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)) (hc : ∀ x y, op x ≫ op y = op y ≫ op x)
    (x y : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N)) :
    PsiOf (fun w j => op (Sum.inl (w, j))) (fun w => op (Sum.inr (Sum.inl w))) (pOf D op) (mOfOp D op) x ≫
      PsiOf (fun w j => op (Sum.inl (w, j))) (fun w => op (Sum.inr (Sum.inl w))) (pOf D op) (mOfOp D op) y =
    PsiOf (fun w j => op (Sum.inl (w, j))) (fun w => op (Sum.inr (Sum.inl w))) (pOf D op) (mOfOp D op) y ≫
      PsiOf (fun w j => op (Sum.inl (w, j))) (fun w => op (Sum.inr (Sum.inl w))) (pOf D op) (mOfOp D op) x := by
  have key : ∀ a a' : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε, (a = 𝟙 _ ∨ ∃ z, a = op z) → (a' = 𝟙 _ ∨ ∃ z, a' = op z) →
      a ≫ a' = a' ≫ a := by
    rintro a a' (rfl | ⟨z, rfl⟩) (rfl | ⟨z', rfl⟩) <;> simp [hc]
  obtain ⟨s, t, a, b, ha, hb, ex⟩ := psi_form op x
  obtain ⟨s', t', a', b', ha', hb', ey⟩ := psi_form op y
  rw [ex, ey]
  exact comb_comm a b a' b' (key _ _ ha ha') (key _ _ ha hb') (key _ _ hb ha') (key _ _ hb hb') s t s' t'
end ops
end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices

