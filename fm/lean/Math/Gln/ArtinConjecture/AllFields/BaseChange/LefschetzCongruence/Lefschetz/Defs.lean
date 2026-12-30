import Mathlib
noncomputable section
namespace ArtinAllFields.Tr
open CategoryTheory Limits Opposite

section Lefschetz
variable (R : Type) [CommRing R]

def cochains : (ChainComplex (ModuleCat.{0} R) ℕ)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  HomologicalComplex.opFunctor _ _ ⋙ ((linearYoneda R (ModuleCat.{0} R)).obj (ModuleCat.of R R)).mapHomologicalComplex _

def coh (i : ℕ) : (ChainComplex (ModuleCat.{0} R) ℕ)ᵒᵖ ⥤ ModuleCat.{0} R :=
  cochains R ⋙ HomologicalComplex.homologyFunctor _ _ i

variable {R}

structure FiniteCoh (C : ChainComplex (ModuleCat.{0} R) ℕ) : Prop where
  finite : ∀ i, Module.Finite R ((coh R i).obj (op C))
  bounded : ∃ d, ∀ i, d ≤ i → Subsingleton ((coh R i).obj (op C))

def tr {M : Type} [AddCommGroup M] [Module R M] (f : M →ₗ[R] M) : R := LinearMap.trace R _ f.dualMap

def lefschetzNumber {C : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ C) : R := ∑ᶠ i : ℕ, (-1) ^ i * tr ((coh R i).map f.op).hom

end Lefschetz

abbrev Space (A : Type) [CommGroup A] := Action SSet.{0} A

variable {A R : Type} [CommGroup A] [CommRing R] (χ : A →* R) {X Y : Space A} {m n : SimplexCategoryᵒᵖ}

instance instMulActionObjOppositeSimplexCategoryVSSet : MulAction A (X.V.obj n) where
  smul a x := (X.ρ a).app n x
  one_smul x := by show (X.ρ 1).app n x = x; rw [map_one]; rfl
  mul_smul a b x := by show (X.ρ (a * b)).app n x = _; rw [map_mul]; rfl

theorem face_smul (φ : m ⟶ n) (a : A) (x : X.V.obj m) : X.V.map φ (a • x) = a • (X.V.map φ x : X.V.obj n) :=
  (NatTrans.naturality_apply (X.ρ a) φ x).symm

theorem hom_smul (f : X ⟶ Y) (a : A) (x : X.V.obj n) : f.hom.app n (a • x) = a • (f.hom.app n x : Y.V.obj n) :=
  congrArg (fun u : X.V ⟶ Y.V => u.app n x) (f.comm a)

def FinDim (X : Space A) : Prop := ∃ d, X.V.HasDimensionLT d

section Twisted
variable (S : Type) {T : Type} [MulAction A S] [MulAction A T]

def twRel : Submodule R (S →₀ R) :=
  Submodule.span R (Set.range fun x : A × S => Finsupp.single (x.1 • x.2) 1 - Finsupp.single x.2 (χ x.1))

abbrev TwistedCoefficientModule := (S →₀ R) ⧸ twRel χ S

variable {S}

def TwistedCoefficientModule.of (s : S) : TwistedCoefficientModule χ S := Submodule.Quotient.mk (Finsupp.single s 1)

theorem TwistedCoefficientModule.of_smul (a : A) (s : S) : TwistedCoefficientModule.of χ (a • s) = χ a • TwistedCoefficientModule.of χ s := by
  rw [TwistedCoefficientModule.of, TwistedCoefficientModule.of, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Finsupp.smul_single_one]
  exact Submodule.subset_span ⟨(a, s), rfl⟩

variable {M : Type} [AddCommGroup M] [Module R M]

def TwistedCoefficientModule.lift (f : S → M) (hf : ∀ (a : A) s, f (a • s) = χ a • f s) : TwistedCoefficientModule χ S →ₗ[R] M :=
  (twRel χ S).liftQ (Finsupp.linearCombination R f) (Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; simp [hf]))

@[simp] theorem TwistedCoefficientModule.lift_of (f : S → M) (hf) (s : S) : TwistedCoefficientModule.lift χ f hf (TwistedCoefficientModule.of χ s) = f s :=
  (Finsupp.linearCombination_single R 1 s).trans (one_smul _ _)

theorem TwistedCoefficientModule.hom_ext {f g : TwistedCoefficientModule χ S →ₗ[R] M} (h : ∀ s, f (TwistedCoefficientModule.of χ s) = g (TwistedCoefficientModule.of χ s)) : f = g := by
  ext s; exact h s

def TwistedCoefficientModule.map (f : S → T) (hf : ∀ (a : A) s, f (a • s) = a • f s) : TwistedCoefficientModule χ S →ₗ[R] TwistedCoefficientModule χ T :=
  TwistedCoefficientModule.lift χ (fun s => TwistedCoefficientModule.of χ (f s)) fun a s => by rw [hf, TwistedCoefficientModule.of_smul]

@[simp] theorem TwistedCoefficientModule.map_of (f : S → T) (hf) (s : S) : TwistedCoefficientModule.map χ f hf (TwistedCoefficientModule.of χ s) = TwistedCoefficientModule.of χ (f s) := TwistedCoefficientModule.lift_of ..

end Twisted

def linearize : Space A ⥤ SimplicialObject (ModuleCat.{0} R) where
  obj X :=
    { obj n := ModuleCat.of R (TwistedCoefficientModule χ (X.V.obj n))
      map φ := ModuleCat.ofHom (TwistedCoefficientModule.map χ (fun x => X.V.map φ x) (face_smul φ))
      map_id n := ModuleCat.hom_ext (TwistedCoefficientModule.hom_ext χ fun s => by simp)
      map_comp φ ψ := ModuleCat.hom_ext (TwistedCoefficientModule.hom_ext χ fun s => by simp) }
  map f :=
    { app n := ModuleCat.ofHom (TwistedCoefficientModule.map χ (fun x => f.hom.app n x) (hom_smul f))
      naturality m n φ := ModuleCat.hom_ext (TwistedCoefficientModule.hom_ext χ fun s => by simp) }
  map_id X := NatTrans.ext (funext fun n => ModuleCat.hom_ext (TwistedCoefficientModule.hom_ext χ fun s => by simp))
  map_comp f g := NatTrans.ext (funext fun n => ModuleCat.hom_ext (TwistedCoefficientModule.hom_ext χ fun s => by simp))

def chains : Space A ⥤ ChainComplex (ModuleCat.{0} R) ℕ := linearize χ ⋙ AlgebraicTopology.alternatingFaceMapComplex _

def fixSub (g : Aut X) : X.V.Subcomplex where
  obj n := {x | g.hom.hom.app n x = x}
  map φ x hx := by
    have hx : g.hom.hom.app _ x = x := hx
    show g.hom.hom.app _ (X.V.map φ x) = X.V.map φ x
    rw [NatTrans.naturality_apply, hx]

def fix (g : Aut X) : Space A where
  V := fixSub g
  ρ :=
    { toFun a :=
        { app n := ↾fun x => ⟨a • x.1, (hom_smul g.hom a x.1).trans (congrArg (fun y : X.V.obj n => a • y) x.2)⟩
          naturality m n φ := by ext x; exact Subtype.ext (face_smul φ a x.1).symm }
      map_one' := NatTrans.ext (by ext n x; exact Subtype.ext (one_smul A x.1))
      map_mul' a b := NatTrans.ext (by ext n x; exact Subtype.ext (mul_smul a b x.1)) }

def fixι (g : Aut X) : fix g ⟶ X := { hom := (fixSub g).ι, comm _ := rfl }

def fixLift (g : Aut X) (f : Y ⟶ X) (h : f ≫ g.hom = f) : Y ⟶ fix g where
  hom :=
    { app n := ↾fun y => ⟨f.hom.app n y, congrArg (fun u : Y ⟶ X => u.hom.app n y) h⟩
      naturality m n φ := by ext y; have := NatTrans.naturality_apply f.hom φ y; exact Subtype.ext this }
  comm a := by ext n y; exact Subtype.ext (hom_smul f a y)

theorem fixι_comp (g : Aut X) : fixι g ≫ g.hom = fixι g := by ext n x; exact x.2

def fixMap {g f : Aut X} (h : Commute g f) : fix g ⟶ fix g :=
  fixLift g (fixι g ≫ f.hom) (by
    rw [Category.assoc, show f.hom ≫ g.hom = g.hom ≫ f.hom from congrArg Iso.hom h.eq, ← Category.assoc, fixι_comp])

open Classical in
def lefschetzOnFixed (g f : Aut X) : R := if h : Commute g f then lefschetzNumber ((chains χ).map (fixMap h)) else 0

def teich (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] : κˣ →* WittVector p κ := (WittVector.teichmuller p).comp (Units.coeHom κ)

end ArtinAllFields.Tr
