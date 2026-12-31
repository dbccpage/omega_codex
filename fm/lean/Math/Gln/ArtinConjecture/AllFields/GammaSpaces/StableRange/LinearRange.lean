import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.Additivity
import Gln.ArtinConjecture.AllFields.GammaSpaces.Delooping.SphereDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.GammaTor.CrossTerms
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.LongExactSequence
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableRange

open HomologicalComplex
variable (R : Type) [CommRing R] {G G' : GammaSet₂} {K : FinPt} {W : ModuleCat.{0} R}

def reducedLinearMk (x : G.obj .one) : (redLin R).obj G := Submodule.Quotient.mk (Finsupp.single x 1)

@[simp] lemma rMk_null (x : G.obj K) : reducedLinearMk R (G.map (FinPt.null K .one) x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨G.map (FinPt.null _ _) x, by simp only [gammaSet_map_map, null_comp]⟩)

@[simp] lemma map_rMk (f : G ⟶ G') (x) : (redLin R).map f (reducedLinearMk R x) = reducedLinearMk R (f.app _ x) :=
  congrArg Submodule.Quotient.mk Finsupp.mapDomain_single

def rDesc (g : G.obj .one → W) : (redLin R).obj G ⟶ W :=
  ModuleCat.ofHom ((redLinRel R G).liftQ (Finsupp.linearCombination R fun x => g x - g (G.map (FinPt.null _ _) x))
    (Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; gsimp [gammaSet_map_map])))

@[simp] lemma rDesc_mk (g : G.obj .one → W) (x) : rDesc R g (reducedLinearMk R x) = g x - g (G.map (FinPt.null _ _) x) :=
  (Finsupp.linearCombination_single R 1 x).trans (one_smul _ _)

lemma r_ext {f g : (redLin R).obj G ⟶ W} (h : ∀ x, f (reducedLinearMk R x) = g (reducedLinearMk R x)) : f = g :=
  ModuleCat.hom_ext (Submodule.linearMap_qext _ (Finsupp.basisSingleOne.ext h))

def singletonIsoOne : Gam.ι.obj Cross.g1 ≅ .one :=
  ⟨⟨fun _ => some ()⟩, ⟨fun _ => some default⟩, FinPt.hom_ext fun _ => congrArg some (Subsingleton.elim _ _), rfl⟩

def barChains₂ : GammaSet₂ ⥤ SimplicialObject (ModuleCat.{0} R) := bar ⋙ underivedChains R

def cGen (n) (x : G.obj .one) : ((barChains₂ R).obj G).obj n := linMk R (X := barObj G n) ((BarH.sec G singletonIsoOne).app n x)

@[simp] lemma face_cGen {n m} (θ : n ⟶ m) (x : G.obj .one) : ((barChains₂ R).obj G).map θ (cGen R n x) = cGen R m x :=
  (lin_map_mk R _ _).trans (congrArg (linMk R (X := barObj G m)) (NatTrans.naturality_apply (BarH.sec G singletonIsoOne) θ x).symm)

@[simp] lemma map_cGen (n) (f : G ⟶ G') (x) : ((barChains₂ R).map f).app n (cGen R n x) = cGen R n (f.app _ x) :=
  (lin_map_mk R _ _).trans (congrArg (linMk R (X := barObj G' n)) (Bar.ext (NatTrans.naturality_apply f _ x) rfl))

def reducedLinearToBarChains : redLin R ⋙ Functor.const _ ⟶ barChains₂ R where
  app G := ⟨fun n => rDesc R (cGen R n), fun n m θ =>
    show rDesc R (cGen R (G := G) m) = rDesc R (cGen R n) ≫ ((barChains₂ R).obj G).map θ from r_ext R (by simp)⟩
  naturality G G' f := NatTrans.ext (funext fun n =>
    show (redLin R).map f ≫ rDesc R (cGen R n) = rDesc R (cGen R n) ≫ ((barChains₂ R).map f).app n from r_ext R (by simp))

@[simp] lemma pnt_comp_eq_pnt_bind {L} (k : Option K) (f : K ⟶ L) : pnt k ≫ f = pnt (k.bind f.fn) := rfl
@[simp] lemma pointMap_none : pnt (K := K) none = FinPt.null _ _ := rfl
lemma pnt_some_comp_ind (k : K) (s : Set K) [Decidable (k ∈ s)] : pnt (some k) ≫ FinPt.ind s = if k ∈ s then 𝟙 _ else FinPt.null _ _ := by
  rw [pnt_comp_eq_pnt_bind, Option.bind_some, FinPt.ind_fn]; split_ifs <;> rfl

lemma one_cases (u : .one ⟶ K) : u = FinPt.null _ _ ∨ ∃ k, u = pnt (some k) := by
  rcases e : u.fn () with _ | k
  exacts [.inl (FinPt.hom_ext fun _ => e), .inr ⟨k, FinPt.hom_ext fun _ => e⟩]

lemma Lin.isIso (h : Lin G) : IsIso (rDesc R (linMk R (X := G))) := by
  suffices h : ∀ x : G.obj (.of Bool), reducedLinearMk R (G.map (FinPt.ind .univ) x) =
      reducedLinearMk R (G.map (FinPt.ind (K := .of Bool) {true}) x) + reducedLinearMk R (G.map (FinPt.ind (K := .of Bool) {false}) x) by
    obtain ⟨g, hg⟩ : ∃ g : (lin R).obj G ⟶ (redLin R).obj G, ∀ x, g (linMk R x) = reducedLinearMk R x :=
      ⟨ModuleCat.ofHom (linDesc R (reducedLinearMk R) h), linDesc_mk R _ h⟩
    exact ⟨g, r_ext R (by simp [hg]), lin_hom_ext (by simp [hg])⟩
  intro x
  obtain ⟨u, y, rfl⟩ := h _ x
  obtain rfl | ⟨k, rfl⟩ := one_cases u
  · gsimp [gammaSet_map_map]
  · classical
    rw [gammaSet_map_map, gammaSet_map_map, gammaSet_map_map, pnt_some_comp_ind k, pnt_some_comp_ind k, pnt_some_comp_ind k]
    cases k <;> simp

open Cross in
lemma Lin.isZero (h : Lin G) (i : ℕ) : IsZero ((disc ⋙ H R (i + 1)).obj G) := by
  classical
  have (K : FinPt) := Fintype.ofFinite K
  obtain ⟨F, hF, c, g, hg⟩ : ∃ F : GammaModule R, IsZero ((Cross.T R (i + 1)).obj F) ∧
      ∃ (c : F ⟶ (freeM R).obj G) (g : G.obj .one → F.obj .one), ∀ y, c.app _ (g y) = fm R y := by
    choose g hg using fun y => mem_cover ((freeM R).obj G) (fun _ : G.obj .one => .one) (fm R) y (𝟙 _)
    exact ⟨_, isZero_T_sigmaCorepresentable R _ i, _, g, fun y => (hg y).trans (by simp)⟩
  let ρ {K} (u : .one ⟶ K) (y : G.obj .one) := F.map u (g y - g (G.map (FinPt.null _ _) y))
  have ρ0 {K : FinPt} (u : .one ⟶ K) (y : G.obj .one) : ρ u (G.map (FinPt.null _ _) y) = 0 := by gsimp [ρ, gammaSet_map_map]
  obtain ⟨r, hr⟩ : ∃ r : ∀ K, G.obj K → F.obj K, ∀ K (u : FinPt.one ⟶ K) y,
      r K (G.map u y) = F.map (FinPt.null _ _) (g (G.map (FinPt.null _ _) y)) + (ρ u y - ρ (FinPt.null _ _) y) := by
    refine ⟨fun K x => F.map (FinPt.null _ _) (g (G.map (FinPt.null _ _) x)) +
      ∑ k : K, (ρ (pnt (some k)) (G.map (FinPt.ind {k}) x) - ρ (FinPt.null _ _) (G.map (FinPt.ind {k}) x)), fun K u y => ?_⟩
    obtain rfl | ⟨k, rfl⟩ := one_cases u
    · gsimp [gammaSet_map_map, ρ0]
    · simp only [gammaSet_map_map, pnt_some_comp_ind, comp_null]
      rw [Fintype.sum_eq_single k fun l hl => by simp [hl.symm, ρ0]]
      simp
  have m {K L M} (f : K ⟶ L) (g : L ⟶ M) (x) : F.map g (F.map f x) = F.map (f ≫ g) x := by simp
  let s := freeDesc (M := F) r fun K L f x => by
    obtain ⟨u, y, rfl⟩ := h _ x
    simp only [gammaSet_map_map, hr, ρ, map_add, map_sub, m, null_comp]
  have : IsSplitMono s := .mk' ⟨c, NatTrans.ext (funext fun K => ModuleCat.hom_ext (freeModule_hom_ext fun x => by
    obtain ⟨u, y, rfl⟩ := h _ x
    change c.app K (freeModuleLift (r K) (fm R _)) = fm R _
    simp only [freeModuleLift_generator, hr, ρ, map_add, map_sub, NatTrans.naturality_apply, hg, freeGammaModule_map_generator, gammaSet_map_map, null_comp]
    abel))⟩
  exact (hF.of_mono ((Cross.T R (i + 1)).map s)).of_iso ((torIso R (i + 1)).app G)

section
variable {C : Type*} [Category* C] [Abelian C]

lemma isZero_const (A : C) (i : ℕ) (h : i ≠ 0) : IsZero (((alternatingFaceMapComplex C).obj ((Functor.const _).obj A)).homology i) :=
  ((ChainComplex.alternatingConst_exactAt A i h).of_iso (alternatingFaceMapComplexConst.app A).symm).isZero_homology

lemma isIso_of_epi_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) [Epi f] (h : IsIso (f ≫ g)) : IsIso g :=
  have := mono_of_mono f g
  have := isIso_of_mono_of_epi f
  .of_isIso_comp_left f g

lemma quasiIso_const {A Q : C} {M : SimplicialObject C} (u : (Functor.const _).obj A ⟶ M)
    (h : ∀ i, IsZero (((alternatingFaceMapComplex C).obj M).homology (i + 1))) (e : _ ≅ Q) (q)
    (he : zeroClass.app ((alternatingFaceMapComplex C).obj M) ≫ e.hom = q) (hu : IsIso (u.app (op ⦋0⦌) ≫ q)) :
    QuasiIso ((alternatingFaceMapComplex C).map u) := by
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
  obtain _ | i := i
  · refine isIso_of_epi_comp (zeroClass.app _) ((homologyFunctor C _ 0).map _) ?_
    rwa [← NatTrans.naturality, ← isIso_comp_right_iff _ e.hom, Category.assoc, he]
  · exact (isZero_const A _ i.succ_ne_zero).isIso (h i) _

lemma exists_diagMap {F : GammaSet₂ ⥤ C} {B : GammaSet₂ ⥤ SimplicialObject C} {S : GSp ⥤ SimplicialObject C} (e : each _ B ⋙ diagonal C ≅ S)
    (u : F ⋙ Functor.const _ ⟶ B) : ∃ σ : each _ F ⋙ alternatingFaceMapComplex C ⟶ S ⋙ alternatingFaceMapComplex C,
      ∀ X : GSp, (∀ n, QuasiIso ((alternatingFaceMapComplex C).map (u.app (X.obj n)))) → QuasiIso (σ.app X) := by
  have e' : each _ (F ⋙ Functor.const _) ⋙ diagonal C ≅ each _ F :=
    Functor.isoWhiskerLeft (each _ F) (Functor.isoWhiskerLeft (Functor.const _) diagonalFlip ≪≫ diagonalConst)
  let v := Functor.whiskerRight ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).map u) (diagonal C)
  refine ⟨Functor.whiskerRight (e'.inv ≫ v ≫ e.hom) _, fun X h => ?_⟩
  have : QuasiIso ((alternatingFaceMapComplex C).map (v.app X)) := ConnMap.quasiIso fun c => connMap_diagonal _ c fun a => .of_quasiIso (h _)
  simp only [Functor.whiskerRight_app, NatTrans.comp_app, Functor.map_comp]
  infer_instance

omit [Abelian C] in
lemma isIso_square {A B D E : C} {f : A ⟶ B} {g : B ⟶ E} {u : A ⟶ D} {v : D ⟶ E} (w : f ≫ g = u ≫ v) (_ : IsIso f) (_ : IsIso v) :
    IsIso g ↔ IsIso u := by rw [← isIso_comp_left_iff f, w, isIso_comp_right_iff]
end

lemma Lin.quasiIso (h : Lin G) : QuasiIso ((alternatingFaceMapComplex _).map ((reducedLinearToBarChains R).app G)) := by
  let q : (barChains₂ R).obj G _⦋0⦌ ⟶ (lin R).obj G := (lin R).map (barEval G _)
  have k (x) : q (cGen R _ x) = linMk R x :=
    (lin_map_mk R _ _).trans (congrArg (linMk R) (ConcreteCategory.congr_hom (congr_app (BarH.sec_aug G singletonIsoOne) (op ⦋0⦌)) x))
  have : IsIso (rDesc R (cGen R _) ≫ q) := by
    rw [show rDesc R (cGen R _) ≫ q = rDesc R (linMk R) from r_ext R (by simp [k])]
    exact h.isIso R
  exact quasiIso_const _ (h.isZero R) ((H0Iso R).app G) q (zeroClass_H0Iso R G) this

lemma exists_linPart (X : GSp) : ∃ (A : GSp) (f : A ⟶ X), (∀ n, Lin (A.obj n)) ∧ ∀ n, Function.Bijective ((f.app n).app .one) := by
  let S (G : GammaSet₂) : Subfunctor G := ⟨fun K => {x | ∃ (u : .one ⟶ K) (y : _), G.map u y = x}, by
    rintro K L f _ ⟨u, y, rfl⟩; exact ⟨_, _, (gammaSet_map_map G u f y).symm⟩⟩
  let F : GammaSet₂ ⥤ GammaSet₂ :=
    { obj G := (S G).toFunctor
      map {G G'} f := Subfunctor.lift ((S G).ι ≫ f) (by rintro K _ ⟨⟨_, u, y, rfl⟩, rfl⟩; exact ⟨u, _, (NatTrans.naturality_apply f u y).symm⟩)
      map_id _ := rfl
      map_comp _ _ := rfl }
  have m (G : GammaSet₂) (y) : y ∈ (S G).obj .one := ⟨𝟙 _, y, by simp⟩
  exact ⟨X ⋙ F, ⟨fun n => (S _).ι, fun _ _ _ => rfl⟩, fun n K ⟨_, u, y, e⟩ => ⟨u, ⟨y, m _ y⟩, Subtype.ext e⟩,
    fun n => ⟨Subtype.val_injective, fun y => ⟨⟨y, m _ y⟩, rfl⟩⟩⟩

lemma isIso_redLin (f : G ⟶ G') (h : Function.Bijective (f.app .one)) : IsIso ((redLin R).map f) := by
  obtain ⟨g, hg, -⟩ := Function.bijective_iff_has_inverse.1 h
  have k (x) : rDesc R (fun y => reducedLinearMk R (g y)) (reducedLinearMk R (f.app _ x)) = reducedLinearMk R x := by
    rw [rDesc_mk, ← NatTrans.naturality_apply, hg, hg, rMk_null, sub_zero]
  exact ⟨rDesc R fun y => reducedLinearMk R (g y), r_ext R (by simp [-rDesc_mk, k]), r_ext R (h.2.forall.2 (by simp [-rDesc_mk, k]))⟩

def ReducedLevelOneHomology (i : ℕ) : GSp ⥤ ModuleCat.{0} R := reducedChains R ⋙ homologyFunctor _ _ i

theorem exists_range : ∃ σ : reducedChains R ⟶ ch R, ∀ {c X i}, AddBelow R c X → i + 1 < c → QuasiIsoAt (σ.app X) i := by
  obtain ⟨σ, hσ⟩ : ∃ σ : reducedChains R ⟶ ch R, ∀ X : GSp, (∀ n, Lin (X.obj n)) → QuasiIso (σ.app X) :=
    (exists_diagMap (stableChainDiagonalBar R) (reducedLinearToBarChains R)).imp fun σ h X hX => h X fun n => (hX n).quasiIso R
  refine ⟨σ, fun {c X i} h hi => ?_⟩
  obtain ⟨A, f, hA, hf⟩ := exists_linPart X
  have := hσ A hA
  have : IsIso ((level .one).map f) := (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 (hf n)
  have : IsIso ((each _ (redLin R)).map f) := (NatTrans.isIso_iff_isIso_app _).2 fun n => isIso_redLin R _ (hf n)
  have : IsIso ((reducedChains R).map f) := Functor.map_isIso (alternatingFaceMapComplex _) ((each _ (redLin R)).map f)
  have k (F : SSet.{0} ⥤ ModuleCat.{0} R) (a : HasNoCrossEffect (Functor.flip A ⋙ F)) (b : HasNoCrossEffect (Functor.flip X ⋙ F)) (K) : IsIso (F.map ((level K).map f)) :=
    a.isIso b (Functor.whiskerRight ((flipFunctor _ _ _).map f) F) (F.map_isIso ((level .one).map f)) K
  have := (quasiIsoAt_iff_isIso_homologyMap _ _).2 <|
    (connMap_of_level R f fun K => .of_isIso fun j hj => k (SimplicialSetHomology R j) (addBelow_of_lin R hA c j hj) (h j hj) K).isIso i hi
  rw [← quasiIsoAt_iff_comp_left ((reducedChains R).map f), σ.naturality]
  infer_instance

lemma isIso_homology_map_iff_reducedLevelOne {X Y : GSp} {c i : ℕ} (hX : AddBelow R c X) (hY : AddBelow R c Y) (hi : i + 1 < c) (f : X ⟶ Y) :
    IsIso ((H R i).map f) ↔ IsIso ((ReducedLevelOneHomology R i).map f) := by
  obtain ⟨σ, h⟩ := exists_range R
  simp only [quasiIsoAt_iff_isIso_homologyMap] at h
  exact isIso_square ((Functor.whiskerRight σ (homologyFunctor _ _ i)).naturality f).symm (h hX hi) (h hY hi)

end ArtinAllFields.GammaSpaceModel.StableRange
