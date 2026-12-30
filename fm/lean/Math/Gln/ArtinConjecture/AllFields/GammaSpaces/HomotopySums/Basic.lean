import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory CartesianMonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceDiagramSums
open ArtinAllFields.GammaSpaceModel

theorem isEqv_iff (R : Type) [CommRing R] {X Y : GSp} (f : X ⟶ Y) :
    IsEqv R f ↔ ∀ n, IsIso ((H R n).map f) := by
  unfold IsEqv
  rw [quasiIso_iff]
  exact forall_congr' fun n => quasiIsoAt_iff_isIso_homologyMap _ _

variable {p : ℕ} {I : Type} [SmallCategory I]

theorem stableHomologyEquivalences_iff_isIso_homology {X Y : I ⥤ GSp} (f : X ⟶ Y) :
    stableHomologyEquivalences p I f ↔ ∀ i n, IsIso ((H (ZMod p) n).map (f.app i)) :=
  forall_congr' fun i => isEqv_iff _ _

theorem stableHomologyEquivalences_id (X : I ⥤ GSp) : stableHomologyEquivalences p I (𝟙 X) := (stableHomologyEquivalences_iff_isIso_homology _).2 fun i n => by
  simp only [NatTrans.id_app, CategoryTheory.Functor.map_id]; infer_instance

theorem stableHomologyEquivalences_comp {X Y Z : I ⥤ GSp} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : stableHomologyEquivalences p I f) (hg : stableHomologyEquivalences p I g) :
    stableHomologyEquivalences p I (f ≫ g) := (stableHomologyEquivalences_iff_isIso_homology _).2 fun i n => by
  have := (stableHomologyEquivalences_iff_isIso_homology f).1 hf i n
  have := (stableHomologyEquivalences_iff_isIso_homology g).1 hg i n
  simp only [NatTrans.comp_app, Functor.map_comp]; infer_instance

theorem stableHomologyEquivalences_colimMap {J : Type} {F G : Discrete J ⥤ I ⥤ GSp} (t : F ⟶ G) (h : ∀ j, stableHomologyEquivalences p I (t.app j)) :
    stableHomologyEquivalences p I (colimMap t) := (stableHomologyEquivalences_iff_isIso_homology _).2 fun i n => by
  let E : (I ⥤ GSp) ⥤ ModuleCat.{0} (ZMod p) := (evaluation I GSp).obj i ⋙ H (ZMod p) n
  have : ∀ j, IsIso ((Functor.whiskerRight t E).app j) := fun j => (stableHomologyEquivalences_iff_isIso_homology _).1 (h j) i n
  have : IsIso (Functor.whiskerRight t E) := NatIso.isIso_of_isIso_app _
  let hF := isColimitOfPreserves E (colimit.isColimit F)
  let hG := isColimitOfPreserves E (colimit.isColimit G)
  let e := IsColimit.coconePointsIsoOfNatIso hF hG (asIso (Functor.whiskerRight t E))
  have he : E.map (colimMap t) = e.hom := by
    refine hF.hom_ext fun j => ?_
    erw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    change E.map (colimit.ι F j) ≫ E.map (colimMap t) = E.map (t.app j) ≫ E.map (colimit.ι G j)
    rw [← E.map_comp, ← E.map_comp, ι_colimMap]
  change IsIso (E.map (colimMap t))
  rw [he]; infer_instance

theorem stableHomologyEquivalences_sigmaMap {J : Type} {A B : J → I ⥤ GSp} (f : ∀ j, A j ⟶ B j) (h : ∀ j, stableHomologyEquivalences p I (f j)) :
    stableHomologyEquivalences p I (Limits.Sigma.map f) := stableHomologyEquivalences_colimMap _ fun j => h j.as

theorem stableHomologyEquivalences_coprodMap {A A' B B' : I ⥤ GSp} {f : A ⟶ A'} {g : B ⟶ B'} (hf : stableHomologyEquivalences p I f) (hg : stableHomologyEquivalences p I g) :
    stableHomologyEquivalences p I (coprod.map f g) := stableHomologyEquivalences_colimMap _ fun j => by
  rcases j with ⟨_ | _⟩
  · exact hf
  · exact hg

theorem acyclic_unit (R : Type) [CommRing R] : Acyclic R (𝟙_ GSp) := acyclic_cst R (𝟙_ SSet.{0})

theorem acyclic_of_isInitial (R : Type) [CommRing R] {X : GSp} (h : IsInitial X) : Acyclic R X := fun n => by
  have := IsInitial.isInitialObj (H R n) X h
  exact this.isZero

theorem stableHomologyEquivalences_of_acyclic {X Y : I ⥤ GSp} (f : X ⟶ Y) (hX : ∀ i, Acyclic (ZMod p) (X.obj i))
    (hY : ∀ i, Acyclic (ZMod p) (Y.obj i)) : stableHomologyEquivalences p I f :=
  (stableHomologyEquivalences_iff_isIso_homology _).2 fun i n => (hX i n).isIso (hY i n) _

theorem acyclic_of_stableHomologyEquivalences {X Y : I ⥤ GSp} {f : X ⟶ Y} (h : stableHomologyEquivalences p I f)
    (hY : ∀ i, Acyclic (ZMod p) (Y.obj i)) (i : I) : Acyclic (ZMod p) (X.obj i) := fun n =>
  have := (stableHomologyEquivalences_iff_isIso_homology f).1 h i n
  (hY i n).of_iso (asIso ((H (ZMod p) n).map (f.app i)))

def point {X : GSp} (h : Reduced X) : 𝟙_ GSp ⟶ X where
  app n := { app K := ↾fun _ => (X.obj n).map (FinPt.null .nil K) (Classical.choice (h n)).default
             naturality K L f := ConcreteCategory.hom_ext _ _ fun _ => by
               have e : FinPt.null .nil L = FinPt.null .nil K ≫ f := FinPt.hom_ext fun k => k.elim
               exact (X.obj n).map_comp_apply (FinPt.null .nil K) f _ }
  naturality n m θ := GammaSet₂.hom_ext fun K _ => by
    haveI := Classical.choice (h m)
    refine (congrArg ((X.obj m).map _) (Subsingleton.elim _ ((X.map θ).app .nil (Classical.choice (h n)).default))).trans ?_
    exact (ConcreteCategory.congr_hom ((X.map θ).naturality _) _).symm

theorem point_unique {X : GSp} (h : Reduced X) (x y : 𝟙_ GSp ⟶ X) : x = y := GSp.hom_ext fun n K a => by
  haveI := Classical.choice (h n)
  have hx := ConcreteCategory.congr_hom ((x.app n).naturality (FinPt.null .nil K)) PUnit.unit
  have hy := ConcreteCategory.congr_hom ((y.app n).naturality (FinPt.null .nil K)) PUnit.unit
  refine hx.trans (Eq.trans ?_ hy.symm)
  exact congrArg ((X.obj n).map _) (Subsingleton.elim _ _)

theorem exists_reduced : ∃ (F : GSp ⥤ GSp) (η : 𝟭 GSp ⟶ F) (e : ∀ X, 𝟙_ GSp ⟶ F.obj X),
    (∀ X Y (f : X ⟶ Y), e X ≫ F.map f = e Y) ∧ (∀ X, Reduced (F.obj X)) ∧
    ∀ (R : Type) [CommRing R] (X), IsEqv R (η.app X) := by
  obtain ⟨F, η, h⟩ := exists_reduction
  exact ⟨F, η, fun X => point (h X).1, fun X Y f => point_unique (h Y).1 _ _, fun X => (h X).1,
    fun R _ X => IsEqv.of_algebra ℤ R (h X).2⟩

end ArtinAllFields.GammaSpaceDiagramSums
