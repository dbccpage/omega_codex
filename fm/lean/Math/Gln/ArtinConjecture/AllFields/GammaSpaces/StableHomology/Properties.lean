import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Basic
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Steenrod
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (R : Type) [CommRing R]

theorem quasiIso_diagonal {X Y : SimplicialObject (SimplicialObject (ModuleCat.{0} R))} (f : X ⟶ Y)
    (h : ∀ n, QuasiIso ((alternatingFaceMapComplex _).map (f.app n))) :
    QuasiIso ((diagonal _ ⋙ alternatingFaceMapComplex _).map f) :=
  ConnMap.quasiIso fun c => connMap_diagonal f c fun _ => .of_quasiIso (h _)

theorem exists_linAdj : ∃ adj : lin R ⊣ em R, ∀ (X : GammaSet₂) (K : FinPt) (x : X.obj K) (k : K),
    (show K →₀ (lin R).obj X from (adj.unit.app X).app K x) k = linMk R (X.map (FinPt.ind {k}) x) :=
  ⟨linAdj R, fun _ _ _ _ => rfl⟩

theorem flat_flatResolution (X : GSp) : GSp.Flat (flatResolution.obj X) :=
  Formal.flat_flatResolution X
theorem flat_sphere : GSp.Flat sphere :=
  Formal.flat_sphere
theorem flat_cst (B : SSet.{0}) : GSp.Flat (cst.obj B) :=
  Formal.flat_cst B
theorem GSp.Flat.prod {X Y : GSp} (hX : GSp.Flat X) (hY : GSp.Flat Y) : GSp.Flat (X ⊗ Y) :=
  fun n => Formal.flat_prod (hX n) (hY n)

theorem quasiIso_resolvedToUnderivedChains {X : GSp} (h : GSp.Flat X) : QuasiIso ((alternatingFaceMapComplex _).map ((resolvedToUnderivedChains R).app X)) :=
  Cross.quasiIso_resolvedToUnderivedChains R h

theorem isEqv_flatResolutionEval (X : GSp) : IsEqv R (flatResolutionEval.app X) :=
  Formal.isEqv_flatResolutionEval R X

theorem isEqv_of_level {X Y : GSp} (f : X ⟶ Y)
    (h : ∀ K, QuasiIso ((level K ⋙ each _ (ModuleCat.free R) ⋙ alternatingFaceMapComplex _).map f)) : IsEqv R f :=
  Formal.isEqv_of_level R f h

theorem IsEqv.of_algebra (S : Type) [CommRing S] [Algebra R S] {X Y : GSp} {f : X ⟶ Y} (h : IsEqv R f) : IsEqv S f :=
  Formal.isEqv_ringHom R (algebraMap R S) h

theorem IsEqv.of_nilpotent {p : ℕ} [Fact p.Prime] (hp : IsNilpotent (p : R)) {X Y : GSp} {f : X ⟶ Y} (h : IsEqv (ZMod p) f) :
    IsEqv R f :=
  Formal.isEqv_nilpotent R (NeZero.ne p) hp h

theorem isEqv_diagonal {X Y : SimplicialObject GSp} (f : X ⟶ Y) (h : ∀ n, IsEqv R (f.app n)) :
    IsEqv R ((diagonal _).map f) :=
  Formal.isEqv_diagonal R f h

theorem isEqv_of_terms {X Y : GSp} (f : X ⟶ Y) (h : ∀ n, IsEqv R (disc.map (f.app n))) : IsEqv R f :=
  Formal.isEqv_of_terms R f h

theorem acyclic_cst (B : SSet.{0}) : Acyclic R (cst.obj B) :=
  acyclic_const R B

theorem IsEqv.cst_tensor (B : SSet.{0}) {X Y : GSp} {f : X ⟶ Y} (h : IsEqv R f) : IsEqv R (cst.obj B ◁ f) :=
  ConnMap.quasiIso fun _ => connMap_cst_tensor R B (.of_quasiIso h)

theorem isEqv_cst_map {A B : SSet.{0}} (f : A ⟶ B) (X : GSp)
    (h : QuasiIso ((each _ (ModuleCat.free R) ⋙ alternatingFaceMapComplex _).map f)) : IsEqv R (cst.map f ▷ X) :=
  ConnMap.quasiIso fun _ => connMap_cst_map R f X (.of_quasiIso h)

theorem isEqv_simplex (n : ℕ) (X : GSp) : IsEqv R (CartesianMonoidalCategory.snd (cst.obj Δ[n]) X) :=
  Formal.isEqv_simplex R n X

theorem isEqv_pushout {A B C E : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} [Mono f] (s : IsPushout f g u v) :
    (IsEqv R f ↔ IsEqv R v) ∧ (IsEqv R g ↔ IsEqv R u) :=
  Formal.isEqv_pushout R s

theorem isEqv_of_bifunctor {X Y : FinPt × FinPt ⥤ Type} (f : X ⟶ Y) (hl : ∀ K, IsIso (f.app (K, .nil)))
    (hr : ∀ K, IsIso (f.app (.nil, K))) : IsEqv R (disc.map (Functor.whiskerLeft (Functor.diag FinPt) f)) :=
  Cross.isEqv_of_bifunctor R f hl hr

open CartesianMonoidalCategory in
theorem isEqv_sum_prod {X Y : GSp} (hX : Reduced X) (hY : Reduced Y) (x : 𝟙_ GSp ⟶ X) (y : 𝟙_ GSp ⟶ Y) :
    IsEqv R (coprod.desc (lift (𝟙 X) (toUnit X ≫ y)) (lift (toUnit Y ≫ x) (𝟙 Y))) :=
  Cross.isEqv_sum_prod R hX hY x y

theorem exists_reduction : ∃ (F : GSp ⥤ GSp) (η : 𝟭 GSp ⟶ F), ∀ X, Reduced (F.obj X) ∧ IsEqv ℤ (η.app X) :=
  Formal.exists_reduction

theorem exists_steenrod (p : ℕ) [Fact p.Prime] (i : ℕ) : ∃ a : ℕ, (i = 0 → a = 1) ∧
    Nonempty (em (ZMod p) ⋙ disc ⋙ H (ZMod p) i ≅ ∐ fun _ : Fin a => 𝟭 (ModuleCat.{0} (ZMod p))) :=
  Cross.exists_steenrod p i

end ArtinAllFields.GammaSpaceModel
