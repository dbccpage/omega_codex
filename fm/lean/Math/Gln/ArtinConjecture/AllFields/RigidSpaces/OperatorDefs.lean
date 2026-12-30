import Mathlib
noncomputable section
namespace ArtinAllFields.OperatorCalculus
open CategoryTheory Polynomial IsLocalRing

abbrev Cx (A : Type) [CommRing A] := CochainComplex (ModuleCat.{0} A) ℤ

variable {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R]

section
variable (x : A →+* R) {Y Y' : Cx A}

def Htpy (f g : Y ⟶ Y') : Prop := Nonempty (Homotopy f g)

def RankAt (f : Y ⟶ Y') (i : ℤ) (r : ℕ) : Prop :=
  ∃ h : A, IsUnit (x h) ∧ ∃ (a : Y.X i ⟶ Y'.X (i - 1)) (b : Y.X (i + 1) ⟶ Y'.X i) (s : Y.X i ⟶ .of A (Fin r → A))
    (t : ModuleCat.of A (Fin r → A) ⟶ Y'.X i),
    h • f.f i - a ≫ Y'.d _ _ - Y.d _ _ ≫ b - s ≫ t ∈ RingHom.ker x • (⊤ : Submodule A (Y.X i ⟶ Y'.X i))

def Null (f : Y ⟶ Y') : Prop := ∀ i, RankAt x f i 0

def SplitAt (z : End Y) (i : ℤ) (n : ℕ) : Prop :=
  (∃ r, RankAt x (z ^ n : End Y) i r) ∧ ∃ Q : A[X], IsUnit (x (Q.coeff 0)) ∧ RankAt x (z ^ n * aeval z Q : End Y) i 0

def Riesz (z : End Y) : Prop := ∀ i, ∃ n, SplitAt x z i n

def Nil (z : End Y) : Prop := ∀ i, ∃ n : ℕ, RankAt x (z ^ n : End Y) i 0

def Sharp (z : End Y) : Prop := ∀ i, SplitAt x z i 1

structure Cuts (z : End Y) (j : ℤ) : Prop where
  riesz : Riesz x z
  above : ∀ i > j, ∃ n : ℕ, RankAt x (z ^ n : End Y) i 0
  one : ∃ n : ℕ, RankAt x (z ^ n : End Y) j 1

def Val (z : End Y) (j : ℤ) (f : End Y) (r : R) : Prop :=
  letI := x.toAlgebra
  ∃ n : ℕ, ∀ y, (Y.d j (j + 1)).hom.baseChange R y = 0 →
    ((z ^ n * f * z ^ n : End Y).f j).hom.baseChange R y - r • ((z ^ n * z ^ n : End Y).f j).hom.baseChange R y ∈
      LinearMap.range ((Y.d (j - 1) j).hom.baseChange R)

def ideal (z : End Y) (j : ℤ) : Ideal R := Ideal.span {r | Val x z j 0 r}

def Defines (J : Ideal R) (z : End Y) (j : ℤ) (I : Ideal R) (v : End Y → R) : Prop :=
  ∀ (S : Type) [CommRing S] (g : R →+* S), IsNilpotent (J.map g) →
    Cuts (g.comp x) z j ∧ ideal (g.comp x) z j = I.map g ∧ ∀ f, Val (g.comp x) z j f (g (v f))

end

structure Coeff (φ : A →+* A') where
  F : ModuleCat.{0} A ⥤ ModuleCat.{0} A'
  [additive : F.Additive]
  smul : ∀ {M N : ModuleCat A} (a : A) (f : M ⟶ N), F.map (a • f) = φ a • F.map f
  unit : Nonempty (F.obj (.of A A) ≅ .of A' A')

attribute [instance] Coeff.additive

abbrev Coeff.cx {φ : A →+* A'} (C : Coeff φ) : Cx A ⥤ Cx A' := C.F.mapHomologicalComplex _

structure Lift (φ : A →+* A') (Y : Cx A) (Y' : Cx A') where
  C : Coeff φ
  e : C.cx.obj Y ≅ Y'

def Lift.map {φ : A →+* A'} {Y : Cx A} {Y' : Cx A'} (L : Lift φ Y Y') : End Y →+* End Y' where
  toFun f := L.e.inv ≫ L.C.cx.map f ≫ L.e.hom
  map_one' := by simp [End.one_def]
  map_mul' f g := by simp [End.mul_def]
  map_zero' := by
    change L.e.inv ≫ L.C.cx.map (0 : Y ⟶ Y) ≫ L.e.hom = (0 : Y' ⟶ Y')
    simp
  map_add' (f g : Y ⟶ Y) := by
    change L.e.inv ≫ L.C.cx.map (f + g) ≫ L.e.hom = L.e.inv ≫ L.C.cx.map f ≫ L.e.hom + L.e.inv ≫ L.C.cx.map g ≫ L.e.hom
    simp

def tens (x : A →+* R) : Coeff x :=
  letI := x.toAlgebra
  { F := { obj M := .of R (TensorProduct A R M)
           map f := ModuleCat.ofHom (f.hom.baseChange R)
           map_id _ := ModuleCat.hom_ext LinearMap.baseChange_id
           map_comp _ _ := ModuleCat.hom_ext (LinearMap.baseChange_comp _ _) }
    additive := ⟨ModuleCat.hom_ext (LinearMap.baseChange_add _ _)⟩
    smul a f := ModuleCat.hom_ext ((LinearMap.baseChange_smul a f.hom).trans (algebraMap_smul R a _).symm)
    unit := ⟨(TensorProduct.AlgebraTensorModule.rid A R R).toModuleIso⟩ }

def compl (J : Ideal R) [IsAdicComplete J R] : Coeff (RingHom.id R) where
  F := { obj M := .of R (AdicCompletion J M)
         map f := ModuleCat.ofHom ((AdicCompletion.map J f.hom).restrictScalars R)
         map_id M := ModuleCat.hom_ext (congrArg (LinearMap.restrictScalars R) (AdicCompletion.map_id J M))
         map_comp f g := ModuleCat.hom_ext (congrArg (LinearMap.restrictScalars R) (AdicCompletion.map_comp J f.hom g.hom).symm) }
  additive := ⟨fun {M _ _ _} => ModuleCat.hom_ext (LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective J M y
    rfl)⟩
  smul {M _} _ _ := ModuleCat.hom_ext (LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective J M y
    rfl)
  unit := ⟨(AdicCompletion.ofLinearEquiv J R).symm.toModuleIso⟩

def Coeff.comp {φ : A →+* A'} {ψ : A' →+* R} (C : Coeff φ) (D : Coeff ψ) : Coeff (ψ.comp φ) where
  F := C.F ⋙ D.F
  smul a f := (congrArg D.F.map (C.smul a f)).trans (D.smul _ _)
  unit := ⟨D.F.mapIso C.unit.some ≪≫ D.unit.some⟩

def hat [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (x : A →+* R) : Coeff x := (tens x).comp (compl (maximalIdeal R))

structure Model (J : Ideal R) {Z : Cx R} (z : Z ⟶ Z) where
  P : Cx R
  [free : ∀ i, Module.Free R (P.X i)]
  [finite : ∀ i, Module.Finite R (P.X i)]
  ι : P ⟶ Z
  π : Z ⟶ P
  ι_π : ι ≫ π = 𝟙 P
  comm : Htpy (z ≫ π ≫ ι) (π ≫ ι ≫ z)
  inv : HomologicalComplex.homotopyEquivalences _ _ (ι ≫ z ≫ π)
  nil : Nil (Ideal.Quotient.mk J) (End.of (z - z ≫ π ≫ ι))

attribute [instance] Model.free Model.finite

abbrev Summand [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (x : A →+* R) {Y : Cx A} (z : End Y) :=
  Model (maximalIdeal R) ((hat x).cx.map z)

def Minimal [IsLocalRing R] (P : Cx R) : Prop := ∀ i j, LinearMap.range (P.d i j).hom ≤ maximalIdeal R • ⊤

structure OneModule [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (x : A →+* R) {Y : Cx A} (z : End Y) (j : ℤ) : Prop where
  cuts : Cuts ((residue R).comp x) z j
  exact : ∀ m : Summand x z, ∀ i ≠ j, m.P.ExactAt i

section
variable {I : Type} {A : I → Type} [∀ i, CommRing (A i)]

def piMod : (∀ i, ModuleCat.{0} (A i)) ⥤ ModuleCat.{0} (∀ i, A i) where
  obj M := .of _ (∀ i, M i)
  map f := ModuleCat.ofHom
    { toFun y i := (f i).hom (y i)
      map_add' _ _ := funext fun i => (f i).hom.map_add _ _
      map_smul' _ _ := funext fun i => (f i).hom.map_smul _ _ }

def pi (Y : ∀ i, Cx (A i)) : Cx (∀ i, A i) where
  X n := piMod.obj fun i => (Y i).X n
  d n m := piMod.map fun i => (Y i).d n m
  shape n m h := ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => congr($((Y i).shape n m h).hom (y i)))
  d_comp_d' n m k _ _ := ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => congr($((Y i).d_comp_d n m k).hom (y i)))

def piMap {Y Y' : ∀ i, Cx (A i)} (f : ∀ i, Y i ⟶ Y' i) : pi Y ⟶ pi Y' where
  f n := piMod.map fun i => (f i).f n
  comm' n m _ := ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => congr($((f i).comm n m).hom (y i)))

def piEnd (Y : ∀ i, Cx (A i)) : (∀ i, End (Y i)) →+* End (pi Y) where
  toFun := piMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end

abbrev seq {Y : Cx A} (f : ℕ → End Y) : End (pi fun _ : ℕ => Y) := piEnd (fun _ => Y) f

structure IsMove (P : Ideal A) (y : (ℕ → A) →+* R) : Prop where
  unit : ∀ h : ℕ → A, (∀ n, h n ∉ P) → IsUnit (y h)
  zero : ∀ g : ℕ → A, (∀ k : ℕ, ∀ᶠ n in Filter.atTop, g n ∈ P ^ k) → y g = 0

end ArtinAllFields.OperatorCalculus
