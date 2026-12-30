import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.Defs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {Γ Λ R : Type} [Group Γ] [CommGroup Λ] [CommRing R]

section
variable {C : Type*} [Category* C]
def apply (Φ : I ⥤ C ⥤ C) : (I ⥤ C) ⥤ I ⥤ C where
  obj X :=
    { obj i := (Φ.obj i).obj (X.obj i)
      map {i j} f := (Φ.obj i).map (X.map f) ≫ (Φ.map f).app (X.obj j) }
  map f :=
    { app i := (Φ.obj i).map (f.app i)
      naturality i j g := by simp [← Functor.map_comp] }

def andThen (Φ Ψ : I ⥤ C ⥤ C) : I ⥤ C ⥤ C where
  obj i := Φ.obj i ⋙ Ψ.obj i
  map f := Φ.map f ◫ Ψ.map f
end

abbrev kap (Φ : I ⥤ GSp ⥤ GSp) : KSp κ I ⥤ KSp κ I := apply (CategoryTheory.Prod.fst I (SingleObj κˣ) ⋙ Φ)

structure IsShift (N : ℕ) (Φ : K ⥤ GSp ⥤ GSp) : Prop where
  eqv (k : K) {X Y : GSp} (f : X ⟶ Y) : IsEqv (ZMod p) f → IsEqv (ZMod p) ((Φ.obj k).map f)
  linked {Γ : Type} [Group Γ] (q : SingleObj Γ ⥤ K) (c : Γ) (X Y : KSp κ (SingleObj Γ)) : orderOf c = p →
    Linked p (fun _ : Unit => cyc c) X Y → Linked p (fun _ : Unit => cyc c) ((kap κ (q ⋙ Φ)).obj X) ((kap κ (q ⋙ Φ)).obj Y)
  hmg {I R : Type} [SmallCategory I] [CommRing R] (q : I ⥤ K) (X : KSp κ I) (χ : κˣ →* R) : IsTeich p χ →
    Shifted N (homologyDiagram ((diagramTwistedChains χ I).obj X)) (homologyDiagram ((diagramTwistedChains χ I).obj ((kap κ (q ⋙ Φ)).obj X)))

variable {κ}

abbrev space (Y : UnitsActionSSetDiagram κ (SingleObj Γ)) : Tr.Space κˣ := ((spaces _).obj Y).obj (.star Γ)

def autOf {C : Type*} [Category* C] (F : SingleObj Γ ⥤ C) : Γ →* Aut (F.obj (.star Γ)) where
  toFun g := @asIso _ _ _ _ (F.map (X := .star Γ) (Y := .star Γ) g) (F.map_isIso (X := .star Γ) (Y := .star Γ) g)
  map_one' := Iso.ext (F.map_id _)
  map_mul' g h := Iso.ext (F.map_comp (X := .star Γ) (Y := .star Γ) (Z := .star Γ) h g)

abbrev act (Y : UnitsActionSSetDiagram κ (SingleObj Γ)) : Γ →* Aut (space Y) := autOf ((spaces _).obj Y)

open scoped Classical in
def fixDiag {X : Tr.Space κˣ} (g : Aut X) (ρ : Λ →* Aut X) : SingleObj Λ ⥤ Tr.Space κˣ :=
  SingleObj.functor (X := Tr.fix g) (if h : ∀ t, Commute g (ρ t) then Tr.fixAct ρ h else 1)

def fixedLocusHomology (χ : κˣ →* R) (Y : UnitsActionSSetDiagram κ (SingleObj Γ)) (g : Γ) (ρ : Λ →* Γ) (i : ℕ) : SingleObj Λ ⥤ ModuleCat.{0} R :=
  fixDiag (act Y g) ((act Y).comp ρ) ⋙ Tr.Hmg χ i

def Models (Y : UnitsActionSSetDiagram κ I) (X : KSp κ I) : Prop := ∃ (Z : KSp κ I) (f : Y ⋙ free ⟶ Z) (s : X ⟶ Z),
  stableHomologyEquivalences p _ s ∧ ∀ i, QuasiIso (((diagramTwistedChains (Units.coeHom κ) I).map f).app i)

def Approx (u : J ⥤ I) (Y : UnitsActionSSetDiagram κ I) (X : KSp κ I) : Prop := ∃ (Z : KSp κ I) (f : Y ⋙ free ⟶ Z) (s : X ⟶ Z),
  stableHomologyEquivalences p _ s ∧ ConeFiniteProjDim (Functor.whiskerLeft u ((diagramTwistedChains (Units.coeHom κ) I).map f))

end ArtinAllFields.GammaSpaceModel
