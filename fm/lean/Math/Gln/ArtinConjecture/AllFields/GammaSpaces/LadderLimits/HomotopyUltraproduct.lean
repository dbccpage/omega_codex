import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Basic
import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.SpecialGroups
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim

attribute [local irreducible] H IsTateEquivalence IsEqv

def fib : GSp ⥤ SimplicialGammaGroup := exists_fibrant.choose
def toFib : 𝟭 GSp ⟶ fib ⋙ ofGrp := exists_fibrant.choose_spec.choose
lemma special_fib (X : GSp) : Special (ofGrp.obj (fib.obj X)) := (exists_fibrant.choose_spec.choose_spec X).1
lemma eqv_toFib (R : Type) [CommRing R] (X : GSp) : IsEqv R (toFib.app X) := (exists_fibrant.choose_spec.choose_spec X).2.of_algebra ℤ R
attribute [irreducible] toFib fib

lemma eqv_iff_bij {R : Type} [CommRing R] {X Y : GSp} {f : X ⟶ Y} : IsEqv R f ↔ ∀ i, Function.Bijective ((H R i).map f) :=
  Lim.isEqv_iff_isIso.trans (forall_congr' fun _ => ConcreteCategory.isIso_iff_bijective _)

lemma H_tri {R : Type} [CommRing R] {i : ℕ} {A B E : GSp} {f : A ⟶ B} {u : B ⟶ E} {v : A ⟶ E} (w : f ≫ u = v) (x) :
    (H R i).map u ((H R i).map f x) = (H R i).map v x := by rw [← w, Functor.map_comp]; rfl

lemma H_sq {R : Type} [CommRing R] {i : ℕ} {A B C E : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} (w : f ≫ u = g ≫ v) (x) :
    (H R i).map u ((H R i).map f x) = (H R i).map v ((H R i).map g x) := (H_tri w x).trans (H_tri rfl x).symm

variable {ι : Type} (U : Filter ι)

variable (ι) in
abbrev fibrantFamily : (ι → GSp) ⥤ (ι → GSp) := Functor.pi fun _ => fib ⋙ ofGrp
def uprod : (ι → GSp) ⥤ GSp := fibrantFamily ι ⋙ rprod U

lemma reducedProduct_map_congr {X Y : ι → GSp} {f g : X ⟶ Y} (h : ∀ᶠ m in U, f m = g m) : (rprod U).map f = (rprod U).map g := by
  refine GSp.hom_ext ?_
  rintro n K ⟨x⟩
  exact Quot.sound (h.mono fun m e => congrArg (fun f : X m ⟶ Y m => (f.app n).app K (x m)) e)

lemma uprod_congr {X Y : ι → GSp} {f g : X ⟶ Y} (h : ∀ᶠ m in U, f m = g m) : (uprod U).map f = (uprod U).map g :=
  reducedProduct_map_congr U (h.mono fun _ e => congrArg (fib ⋙ ofGrp).map e)

theorem H_uprod (p : ℕ) [Fact p.Prime] {q j : ℕ} (hq : p ^ j = q) (i : ℕ) :
    ∃ u : ∀ X : ι → GSp, (∀ m, (H (ZMod q) i).obj (X m)) →+ (H (ZMod q) i).obj ((uprod U).obj X),
      (∀ X, Function.Surjective (u X)) ∧ (∀ X x, u X x = 0 ↔ ∀ᶠ m in U, x m = 0) ∧
      ∀ X Y (f : X ⟶ Y) x, (H _ i).map ((uprod U).map f) (u X x) = u Y fun m => (H _ i).map (f m) (x m) := by
  subst hq
  have P (X : ι → GSp) := bijective_H_pi p j (fun m => fib.obj (X m)) (fun _ => special_fib _) i
  have Q (X : ι → GSp) := homology_reducedProduct p j U (fun m => fib.obj (X m)) (fun _ => special_fib _) i
  have B (X : GSp) := eqv_iff_bij.1 (eqv_toFib (ZMod (p ^ j)) X) i
  have (X : ι → GSp) : ∃ e : (∀ m, (H (ZMod (p ^ j)) i).obj (X m)) ≃+ (H (ZMod (p ^ j)) i).obj ((pi ι).obj ((fibrantFamily ι).obj X)),
      ∀ x m, (H _ i).map (piProj _ m) (e x) = (H _ i).map (toFib.app (X m)) (x m) := by
    let a := AddEquiv.ofBijective (LinearMap.pi fun m => ((H (ZMod (p ^ j)) i).map (piProj ((fibrantFamily ι).obj X) m)).hom) (P X)
    exact ⟨(AddEquiv.piCongrRight fun m => .ofBijective _ (B (X m))).trans a.symm, fun x => congrFun (a.apply_symm_apply _)⟩
  choose e he using this
  refine ⟨fun X => ((H _ i).map ((toReducedProduct U).app ((fibrantFamily ι).obj X))).hom.toAddMonoidHom.comp (e X).toAddMonoidHom,
    fun X => (Q X).1.comp (e X).surjective, fun X x => ((Q X).2 _).trans (Filter.eventually_congr (.of_forall fun m => ?_)), fun X Y f x => ?_⟩
  · exact (he X x m).congr_left.trans (map_eq_zero_iff _ (B _).1)
  · refine (H_sq ((toReducedProduct U).naturality ((fibrantFamily ι).map f)) (e X x)).symm.trans
      (congrArg ((H _ i).map ((toReducedProduct U).app ((fibrantFamily ι).obj Y))) ((P Y).1 (funext fun m => ?_)))
    refine (H_sq (f := (pi ι).map ((fibrantFamily ι).map f)) (u := piProj _ m) (g := piProj _ m) (v := (fibrantFamily ι).map f m) rfl _).trans (Eq.trans ?_ (he Y _ m).symm)
    rw [he]
    exact (H_sq (toFib.naturality (f m)) _).symm

end ArtinAllFields.GammaSpaceModel.Lim
