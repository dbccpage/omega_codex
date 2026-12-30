import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Defs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable {R R' : Type} [CommRing R] [CommRing R'] (σ : R →+* R')

def linCoef (X : GammaSet₂) : (lin R).obj X →ₛₗ[σ] (lin R').obj X :=
  Submodule.mapQ (linRel R X) (linRel R' X) (Finsupp.mapRange.linearMap σ.toSemilinearMap) <| Submodule.span_le.2 <| by
    rintro _ ⟨x, rfl⟩
    refine Submodule.subset_span ⟨x, ?_⟩
    simp only [map_sub]
    simp

@[simp] lemma linCoef_linMk {X : GammaSet₂} (x : X.obj .one) : linCoef σ X (linMk R x) = linMk R' x :=
  congrArg (Submodule.Quotient.mk (p := linRel R' X)) ((Finsupp.mapRange_single (hf := σ.map_zero)).trans (congrArg _ σ.map_one))

lemma linCoef_map {X Y : GammaSet₂} (f : X ⟶ Y) (x : (lin R).obj X) :
    linCoef σ Y ((lin R).map f x) = (lin R').map f (linCoef σ X x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (linRel R X) x
  exact congrArg (Submodule.Quotient.mk (p := linRel R' Y)) (Finsupp.mapDomain_mapRange _ x σ σ.map_zero σ.map_add).symm

lemma linCoef_d (X : GSp) (i j : ℕ) (x : ((ch R).obj X).X i) :
    linCoef σ ((flatResolution.obj X) _⦋j⦌) (((ch R).obj X).d i j x) = ((ch R').obj X).d i j (linCoef σ ((flatResolution.obj X) _⦋i⦌) x) := by
  have key (Y : GSp) (x : (lin R).obj (Y _⦋j + 1⦌)) :
      linCoef σ _ ((∑ k : Fin (j + 2), (-1 : ℤ) ^ (k : ℕ) • (lin R).map (Y.δ k)) x) =
        (∑ k : Fin (j + 2), (-1 : ℤ) ^ (k : ℕ) • (lin R').map (Y.δ k)) (linCoef σ _ x) := by
    simp [linCoef_map]
  by_cases h : j + 1 = i
  · subst h
    have e (R : Type) [CommRing R] : ((ch R).obj X).d (j + 1) j = _ := AlternatingFaceMapComplex.obj_d_eq ((stableSimplicialChains R).obj X) j
    rw [e R, e R']
    exact key (flatResolution.obj X) x
  · rw [((ch R).obj X).shape i j h, ((ch R').obj X).shape i j h]
    exact (linCoef σ _).map_zero

def chainCoefficientChange : ch R ⋙ (forget₂ _ Ab).mapHomologicalComplex _ ⟶ ch R' ⋙ (forget₂ _ Ab).mapHomologicalComplex _ where
  app X :=
    { f i := AddCommGrpCat.ofHom (linCoef σ ((flatResolution.obj X) _⦋i⦌)).toAddMonoidHom
      comm' i j _ := AddCommGrpCat.ext fun x => (linCoef_d σ X i j x).symm }
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun _ => AddCommGrpCat.ext (linCoef_map σ ((flatResolution.map f).app _))

variable (R) in
def forgetH (i : ℕ) :
    (ch R ⋙ (forget₂ _ Ab).mapHomologicalComplex _) ⋙ HomologicalComplex.homologyFunctor _ _ i ≅ H R i ⋙ forget₂ _ Ab :=
  Functor.isoWhiskerLeft (ch R ⋙ HomologicalComplex.shortComplexFunctor _ _ i)
    (ShortComplex.homologyFunctorIso (forget₂ (ModuleCat.{0} R) Ab))

def HomologyCoefficientNatTrans (i : ℕ) : H R i ⋙ forget₂ _ Ab ⟶ H R' i ⋙ forget₂ _ Ab :=
  (forgetH R i).inv ≫ Functor.whiskerRight (chainCoefficientChange σ) _ ≫ (forgetH R' i).hom

def addApp {F : GSp ⥤ ModuleCat.{0} R} {G : GSp ⥤ ModuleCat.{0} R'} (τ : F ⋙ forget₂ _ Ab ⟶ G ⋙ forget₂ _ Ab) (X : GSp) :
    F.obj X →+ G.obj X := (τ.app X).hom

lemma addApp_map {F : GSp ⥤ ModuleCat.{0} R} {G : GSp ⥤ ModuleCat.{0} R'} (τ : F ⋙ forget₂ _ Ab ⟶ G ⋙ forget₂ _ Ab) {X Y : GSp}
    (f : X ⟶ Y) (x : F.obj X) : addApp τ Y (F.map f x) = G.map f (addApp τ X x) := ConcreteCategory.congr_hom (τ.naturality f) x

def HomologyCoefficientChange (i : ℕ) (X : GSp) : (H R i).obj X →+ (H R' i).obj X := addApp (HomologyCoefficientNatTrans σ i) X

lemma HomologyCoefficientChange_map (i : ℕ) {X Y : GSp} (f : X ⟶ Y) (x : (H R i).obj X) :
    HomologyCoefficientChange σ i Y ((H R i).map f x) = (H R' i).map f (HomologyCoefficientChange σ i X x) := addApp_map _ f x

abbrev HomologyReduction (p a i : ℕ) (X : GSp) : (H (ZMod (p ^ (a + 1))) i).obj X →+ (H (ZMod (p ^ a)) i).obj X :=
  HomologyCoefficientChange (ZMod.castHom (pow_dvd_pow p a.le_succ) _) i X

end ArtinAllFields.GammaSpaceModel
