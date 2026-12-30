import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.LongExactSequence
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableChains.Flat
import Gln.ArtinConjecture.AllFields.GammaSpaces.GammaTor.FoldMap
import Gln.ArtinConjecture.AllFields.GammaSpaces.GammaTor.Comparison
open CategoryTheory Limits Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cross

variable (R : Type) [CommRing R]

theorem isZero_H_flat {X : GammaSet₂} (h : GammaSet₂.Flat X) (i : ℕ) : IsZero ((H R (i + 1)).obj (disc.obj X)) :=
  have := quasiIso_resolvedToUnderivedChains R (X := disc.obj X) fun _ => h
  ((exactAt_iff_of_quasiIsoAt ((alternatingFaceMapComplex _).map ((resolvedToUnderivedChains R).app (disc.obj X))) (i + 1)).2 <|
    (ChainComplex.alternatingConst_exactAt ((lin R).obj X) (i + 1) i.succ_ne_zero).of_iso
      (alternatingFaceMapComplexConst.symm.app _ ≪≫
        (alternatingFaceMapComplex _).mapIso (Functor.constComp _ X (lin R)).symm)).isZero_homology

lemma isZero_T_sigmaCorepresentable {J : Type} (L : J → FinPt) (i : ℕ) : IsZero ((T R (i + 1)).obj ((freeM R).obj (GammaSet₂.sigmaCorepresentable L))) :=
  (isZero_H_flat R (GammaSet₂.flat_sigmaCorepresentable L) i).of_iso ((torIso R _).app _).symm

lemma map_add_of_iso {F G : GammaSet₂ ⥤ ModuleCat.{0} R} (e : F ≅ G) {X Y : GammaSet₂} {f g h : X ⟶ Y} (H : G.map f = G.map g + G.map h) :
    F.map f = F.map g + F.map h := by
  simp only [← NatIso.naturality_2 e, H, Preadditive.add_comp, Preadditive.comp_add]

theorem H_add (i : ℕ) {X Y : GammaSet₂} {f g h : X ⟶ Y} (s : ∀ K : FinPt, X.obj K → Y.obj (K.wedge K))
    (hs : ∀ K L (u : K ⟶ L) x, s L (X.map u x) = Y.map (wedgeSelfMap u) (s K x)) (hf : ∀ K x, Y.map (fold K) (s K x) = f.app K x)
    (hg : ∀ (K : FinPt) x, Y.map (K.prl K) (s K x) = g.app K x) (hh : ∀ (K : FinPt) x, Y.map (K.prr K) (s K x) = h.app K x) :
    (disc ⋙ H R i).map f = (disc ⋙ H R i).map g + (disc ⋙ H R i).map h := by
  let S : X ⟶ dbl ⋙ Y := { app K := ↾(s K), naturality K L u := ConcreteCategory.hom_ext _ _ (hs K L u) }
  obtain rfl : S ≫ along foldNatTrans Y = f := GammaSet₂.hom_ext hf
  obtain rfl : S ≫ along wedgeLeftProjNat Y = g := GammaSet₂.hom_ext hg
  obtain rfl : S ≫ along wedgeRightProjNat Y = h := GammaSet₂.hom_ext hh
  simp only [Functor.map_comp, ← Preadditive.comp_add]
  refine congrArg _ (map_add_of_iso R (torIso R i) ?_)
  have := tor_map_dev_eq_zero (isZero_T_sigmaCorepresentable R) i ((freeM R).obj Y)
  rw [dev, Functor.map_sub, Functor.map_add, sub_eq_zero] at this
  exact this

theorem H_null (i : ℕ) {X Y : GammaSet₂} (f : X ⟶ Y) (h : ∀ (K : FinPt) x, Y.map (K.null K) (f.app K x) = f.app K x) :
    (disc ⋙ H R i).map f = 0 := by
  refine left_eq_add.1 (H_add R i (f := f) (fun K x => Y.map (K.null _) (f.app K x)) (fun K L u x => ?_) ?_ ?_ ?_)
  · rw [NatTrans.naturality_apply, GammaSet₂.map_map, GammaSet₂.map_map, FinPt.comp_null, FinPt.null_comp]
  all_goals intro K x; rw [GammaSet₂.map_map, FinPt.null_comp, h]

lemma isEqv_of_isIso {X Y : GSp} (f : X ⟶ Y) (h : ∀ i, IsIso ((H R i).map f)) : IsEqv R f :=
  ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).2 (h i)⟩

def nullNatTrans (F G : FinPt ⥤ FinPt) : F ⟶ G where
  app _ := FinPt.null _ _

theorem isEqv_of_bifunctor {X Y : FinPt × FinPt ⥤ Type} (f : X ⟶ Y) (hl : ∀ K, IsIso (f.app (K, .nil)))
    (hr : ∀ K, IsIso (f.app (.nil, K))) : IsEqv R (disc.map (Functor.whiskerLeft (Functor.diag FinPt) f)) := by
  refine isEqv_of_isIso R _ fun i => ?_
  have key (F : GammaSet₂ ⥤ ModuleCat.{0} R) (D A B : FinPt ⥤ FinPt × FinPt) (a : D ⟶ A) (a' : A ⟶ D) (b : D ⟶ B) (b' : B ⟶ D)
      (hA : IsIso (Functor.whiskerLeft A f)) (hB : IsIso (Functor.whiskerLeft B f))
      (h : ∀ Z, F.map (𝟙 _) = F.map (Functor.whiskerRight (a ≫ a') Z) + F.map (Functor.whiskerRight (b ≫ b') Z)) :
      IsIso (F.map (Functor.whiskerLeft D f)) := by
    refine ⟨F.map (Functor.whiskerRight a Y ≫ inv (Functor.whiskerLeft A f) ≫ Functor.whiskerRight a' X) +
      F.map (Functor.whiskerRight b Y ≫ inv (Functor.whiskerLeft B f) ≫ Functor.whiskerRight b' X), ?_, ?_⟩
    · rw [← F.map_id, h]
      simp only [Preadditive.comp_add, ← F.map_comp, Functor.whiskerLeft_comp_whiskerRight_assoc, IsIso.hom_inv_id_assoc,
        Functor.whiskerRight_comp]
    · rw [← F.map_id, h]
      simp only [Preadditive.add_comp, ← F.map_comp, Category.assoc, ← Functor.whiskerLeft_comp_whiskerRight, IsIso.inv_hom_id_assoc,
        Functor.whiskerRight_comp]
  let C : FinPt ⥤ FinPt := (Functor.const _).obj .nil
  refine key (disc ⋙ H R i) (.prod' (𝟭 _) (𝟭 _)) (.prod' (𝟭 _) C) (.prod' C (𝟭 _)) (NatTrans.prod' (𝟙 _) (nullNatTrans _ _))
    (NatTrans.prod' (𝟙 _) (nullNatTrans _ _)) (NatTrans.prod' (nullNatTrans _ _) (𝟙 _)) (NatTrans.prod' (nullNatTrans _ _) (𝟙 _))
    ((NatTrans.isIso_iff_isIso_app _).2 hl) ((NatTrans.isIso_iff_isIso_app _).2 hr) fun Z => ?_
  let m {K L : FinPt} (u v : K ⟶ L) : (K, K) ⟶ (L, L) := (u, v)
  have mm {K L M : FinPt} (u v : K ⟶ L) (u' v' : L ⟶ M) (x) : Z.map (m u' v') (Z.map (m u v) x) = Z.map (m (u ≫ u') (v ≫ v')) x :=
    (ConcreteCategory.congr_hom (Z.map_comp (m u v) (m u' v')) x).symm
  refine H_add R i (fun K => Z.map (m (il K) (ir K))) (fun K L u (x : Z.obj (K, K)) => ?_)
    (fun K x => (mm _ _ (fold K) (fold K) x).trans (ConcreteCategory.congr_hom (Z.map_id (K, K)) x))
    (fun K x => mm _ _ (K.prl K) (K.prl K) x) fun K x => mm _ _ (K.prr K) (K.prr K) x
  change Z.map (m (il L) (ir L)) (Z.map (m u u) x) = Z.map (m (wedgeSelfMap u) (wedgeSelfMap u)) (Z.map (m (il K) (ir K)) x)
  rw [mm, mm, il_comp_wmap, ir_comp_wmap]

open CartesianMonoidalCategory

lemma map_point {X : GammaSet₂} (x : 𝟙_ GammaSet₂ ⟶ X) {K L : FinPt} (u : K ⟶ L) : X.map u (x.app K .unit) = x.app L .unit :=
  (ConcreteCategory.congr_hom (x.naturality u) .unit).symm

lemma map_null {X : GammaSet₂} [Subsingleton (X.obj .nil)] (x : 𝟙_ GammaSet₂ ⟶ X) {K L : FinPt} (a : X.obj K) :
    X.map (K.null L) a = x.app L .unit :=
  (GammaSet₂.map_map X (K.null .nil) (FinPt.null .nil L) a).symm.trans ((congrArg _ (Subsingleton.elim _ _)).trans (map_point x _))

lemma H_point (i : ℕ) (X : GammaSet₂) {Y : GammaSet₂} (y : 𝟙_ GammaSet₂ ⟶ Y) : (disc ⋙ H R i).map (toUnit X ≫ y) = 0 :=
  H_null R i _ fun _ _ => map_point y _

lemma H_prod (i : ℕ) {X Y : GammaSet₂} [Subsingleton (X.obj .nil)] [Subsingleton (Y.obj .nil)] (x : 𝟙_ GammaSet₂ ⟶ X) (y : 𝟙_ GammaSet₂ ⟶ Y) :
    (disc ⋙ H R i).map (𝟙 (X ⊗ Y)) =
      (disc ⋙ H R i).map (fst X Y ≫ lift (𝟙 X) (toUnit X ≫ y)) + (disc ⋙ H R i).map (snd X Y ≫ lift (toUnit Y ≫ x) (𝟙 Y)) := by
  have id (X : GammaSet₂) {K} (a : X.obj K) : X.map (𝟙 K) a = a := by simp
  have mm {K L : FinPt} (u : K.wedge K ⟶ L) (a : X.obj K × Y.obj K) :
      (X.map u (X.map (il K) a.1), Y.map u (Y.map (ir K) a.2)) = (X.map (il K ≫ u) a.1, Y.map (ir K ≫ u) a.2) := by simp
  refine H_add R i (fun K a => (X.map (il K) a.1, Y.map (ir K) a.2)) (fun K L u (a : X.obj K × Y.obj K) => Eq.trans ?_ (mm _ a).symm)
    (fun K a => (mm _ a).trans (Prod.ext (id X a.1) (id Y a.2))) (fun K a => (mm _ a).trans (Prod.ext (id X a.1) (map_null y a.2)))
    fun K a => (mm _ a).trans (Prod.ext (map_null x a.1) (id Y a.2))
  rw [il_comp_wmap, ir_comp_wmap, X.map_comp, Y.map_comp]
  rfl

theorem isEqv_sum_prod {X Y : GSp} (hX : Reduced X) (hY : Reduced Y) (x : 𝟙_ GSp ⟶ X) (y : 𝟙_ GSp ⟶ Y) :
    IsEqv R (coprod.desc (lift (𝟙 X) (toUnit X ≫ y)) (lift (toUnit Y ≫ x) (𝟙 Y))) := by
  have key (F : GSp ⥤ ModuleCat.{0} R) [PreservesColimitsOfShape (Discrete WalkingPair) F] (hx : F.map (toUnit Y ≫ x) = 0)
      (hy : F.map (toUnit X ≫ y) = 0)
      (h : F.map (𝟙 _) = F.map (fst X Y ≫ lift (𝟙 X) (toUnit X ≫ y)) + F.map (snd X Y ≫ lift (toUnit Y ≫ x) (𝟙 Y))) :
      IsIso (F.map (coprod.desc (lift (𝟙 X) (toUnit X ≫ y)) (lift (toUnit Y ≫ x) (𝟙 Y)))) := by
    refine ⟨F.map (fst X Y) ≫ F.map coprod.inl + F.map (snd X Y) ≫ F.map coprod.inr, ?_, ?_⟩
    · rw [← cancel_epi (coprodComparison F X Y)]
      apply coprod.hom_ext <;>
        simp only [coprodComparison_inl_assoc, coprodComparison_inr_assoc] <;>
        simp only [Preadditive.comp_add, ← F.map_comp_assoc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, lift_fst, lift_snd, hx, hy] <;>
        simp
    · rw [← F.map_id, h]
      simp only [Preadditive.add_comp, ← F.map_comp, Category.assoc, coprod.inl_desc, coprod.inr_desc]
  refine Formal.isEqv_of_terms R _ fun n => isEqv_of_isIso R _ fun i => ?_
  obtain ⟨_⟩ := hX n
  obtain ⟨_⟩ := hY n
  exact key ((evaluation _ _).obj n ⋙ disc ⋙ H R i) (H_point R i (Y.obj n) (x.app n)) (H_point R i (X.obj n) (y.app n))
    (H_prod R i (x.app n) (y.app n))

end ArtinAllFields.GammaSpaceModel.Cross
