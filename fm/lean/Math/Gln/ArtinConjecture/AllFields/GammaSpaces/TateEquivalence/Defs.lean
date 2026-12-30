import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

section
variable {A R : Type} [CommGroup A] [CommRing R] (χ : A →* R) (I : Type) [SmallCategory I]

def coinvRel (V : SingleObj A ⥤ ModuleCat.{0} R) : Submodule R (V.obj (.star A)) :=
  .span R (Set.range fun x : A × V.obj (.star A) => V.map (X := .star A) (Y := .star A) x.1 x.2 - χ x.1 • x.2)

lemma coinvRel_le {V V' : SingleObj A ⥤ ModuleCat.{0} R} (f : V ⟶ V') : coinvRel χ V ≤ (coinvRel χ V').comap (f.app _).hom := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, rfl⟩
  refine Submodule.subset_span ⟨(x.1, f.app _ x.2), ?_⟩
  simp only [map_sub, map_smul]
  exact congrArg (· - _) (NatTrans.naturality_apply f (X := .star A) (Y := .star A) x.1 x.2).symm

def coinv : (SingleObj A ⥤ ModuleCat.{0} R) ⥤ ModuleCat.{0} R where
  obj V := .of R (V.obj (.star A) ⧸ coinvRel χ V)
  map f := ModuleCat.ofHom (Submodule.mapQ _ _ _ (coinvRel_le χ f))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

instance : (coinv χ).Additive := ⟨ModuleCat.hom_ext (LinearMap.ext (by rintro ⟨x⟩; rfl))⟩

def tch : (SingleObj A ⥤ GSp) ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  each _ (ch R) ⋙ pack R _ _ ⋙ (coinv χ).mapHomologicalComplex _

def diagramTwistedChains : (I × SingleObj A ⥤ GSp) ⥤ I ⥤ ChainComplex (ModuleCat.{0} R) ℕ := Functor.curry ⋙ each I (tch χ)

def spaces : (I × SingleObj A ⥤ SSet.{0}) ⥤ I ⥤ Tr.Space A :=
  Functor.curry ⋙ each I Action.FunctorCategoryEquivalence.inverse

def twistedChainsDiagram : (I × SingleObj A ⥤ SSet.{0}) ⥤ I ⥤ ChainComplex (ModuleCat.{0} R) ℕ := spaces I ⋙ each I (Tr.chains χ)

variable {I}

abbrev homologyDiagram (C : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) : I ⥤ ModuleCat.{0} R := C ⋙ HomologicalComplex.homologyFunctor _ _ i

def Shifted {C : Type*} [Category* C] (N : ℕ) (E E' : ℕ → C) : Prop := (∀ i < N, IsZero (E' i)) ∧ ∀ i, Nonempty (E' (i + N) ≅ E i)

def ConeFiniteProjDim {P Q : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ} (f : P ⟶ Q) : Prop := ∃ d : ℤ, ∀ j ≤ d, ∀ M,
  Function.Bijective fun g : (complexToDerived R I).obj Q ⟶ (DerivedCategory.singleFunctor _ j).obj M => (complexToDerived R I).map f ≫ g
end

variable (p : ℕ) (κ : Type) [Field κ] {I J : Type} [SmallCategory I] [SmallCategory J] {Γ : Type} [Group Γ]

abbrev KSp (I : Type) [SmallCategory I] := I × SingleObj κˣ ⥤ GSp
abbrev UnitsActionSSetDiagram (I : Type) [SmallCategory I] := I × SingleObj κˣ ⥤ SSet.{0}

abbrev scalarDiagramRestriction {C : Type*} [Category* C] (u : J ⥤ I) : (I × SingleObj κˣ ⥤ C) ⥤ J × SingleObj κˣ ⥤ C :=
  (Functor.whiskeringLeft _ _ _).obj (u.prod (𝟭 _))

variable {κ}

def scal (X : KSp κ I) (i : I) (a : κˣ) : X.obj (i, .star _) ⟶ X.obj (i, .star _) :=
  (Prod.sectR i (SingleObj κˣ) ⋙ X).map (X := .star _) (Y := .star _) a

structure IsMod (X : KSp κ I) : Prop where
  add (i : I) (n : ℕ) (a b c : κˣ) : (a + b : κ) = c →
    (H (ZMod p) n).map (scal X i a) + (H (ZMod p) n).map (scal X i b) = (H (ZMod p) n).map (scal X i c)
  bounded : ∃ d, ∀ n, d < n → ∀ i, IsZero ((H (ZMod p) n).obj (X.obj i))

def TateEqv (u : J ⥤ I) {X Y : KSp κ I} (f : X ⟶ Y) : Prop :=
  ConeFiniteProjDim ((each J (ch (ZMod p))).map (Functor.whiskerLeft (u ⋙ Prod.sectL I (SingleObj.star κˣ)) f))

def Linked {α : Type} (u : α → J ⥤ I) : KSp κ I → KSp κ I → Prop :=
  Relation.EqvGen fun X Y => IsMod p X ∧ IsMod p Y ∧ ∃ f : X ⟶ Y, ∀ a, TateEqv p (u a) f

abbrev cyc (c : Γ) : SingleObj (Subgroup.zpowers c) ⥤ SingleObj Γ := (Subgroup.zpowers c).subtype.toFunctor

def IsTeich [Fact p.Prime] {R : Type} [CommRing R] (χ : κˣ →* R) : Prop :=
  IsNilpotent (p : R) ∧ ∃ φ : WittVector p κ →+* R, ∀ a, χ a = φ (Tr.teich p κ a)

end ArtinAllFields.GammaSpaceModel
