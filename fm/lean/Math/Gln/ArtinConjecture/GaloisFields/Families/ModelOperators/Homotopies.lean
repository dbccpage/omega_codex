import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.CochainCoefficientChange
set_option autoImplicit false
open CategoryTheory Matrix NumberField ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelChainMapMatrices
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

theorem modelCochainMap_comp (ψ ψ' : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε) : cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ' = cochainMapOfHom D (ψ ≫ ψ') :=
  ((groupCohomology.cochainsFunctor R (GL (Fin D.N) D.K)).map_comp ψ ψ').symm

theorem modelCochainMap_id : cochainMapOfHom D (𝟙 (TwistedWeightCochains c W0 n cc ε)) = 𝟙 _ :=
  (groupCohomology.cochainsFunctor R (GL (Fin D.N) D.K)).map_id _

set_option maxHeartbeats 1600000 in
theorem comb_comm (a b a' b' : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε) (h1 : a ≫ a' = a' ≫ a) (h2 : a ≫ b' = b' ≫ a)
    (h3 : b ≫ a' = a' ≫ b) (h4 : b ≫ b' = b' ≫ b) (s t s' t' : R) :
    (s • cochainMapOfHom D a - t • cochainMapOfHom D b) ≫ (s' • cochainMapOfHom D a' - t' • cochainMapOfHom D b') =
      (s' • cochainMapOfHom D a' - t' • cochainMapOfHom D b') ≫ (s • cochainMapOfHom D a - t • cochainMapOfHom D b) := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, modelCochainMap_comp, h1, h2, h3,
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
    simp only [PsiOf, Sum.elim_inl, Sum.elim_inr, NOperatorOverRing, pOf, dif_pos i.isLt, modelCochainMap_id]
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
end ArtinGaloisProofs.ModelChainMapMatrices
