import Gln.ArtinConjecture.AllFields.GammaSpaces.StableChains.SimplicialModules
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableChains.BarContractions
import Gln.ArtinConjecture.AllFields.GammaSpaces.GammaTor.Comparison
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (R : Type) [CommRing R]

lemma isEqv_iff_isIso {X Y : GSp} (f : X ⟶ Y) : IsEqv R f ↔ ∀ i, IsIso ((H R i).map f) :=
  (quasiIso_iff _).trans (forall_congr' fun _ => quasiIsoAt_iff_isIso_homologyMap _ _)

theorem shortExact_pushout {A B C E : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} [Mono f] (s : IsPushout f g u v) :
    (s.map (ch R)).shortComplex.ShortExact := Formal.shortExact_square (s.map (ch R))

namespace collapse
variable {A B A' B' : GSp} (f : A ⟶ B)
open HomologicalComplex

def π : B ⟶ collapse.obj (.mk f) := pushout.inl _ _
def pt : 𝟙_ GSp ⟶ collapse.obj (.mk f) := pushout.inr _ _
lemma isPushout : IsPushout f (CartesianMonoidalCategory.toUnit A) (π f) (pt f) := .of_hasPushout _ _

@[simp] lemma π_map {g : A' ⟶ B'} (u : Arrow.mk f ⟶ .mk g) : π f ≫ collapse.map u = u.right ≫ π g := pushout.inl_desc _ _ _
@[simp] lemma pt_map {g : A' ⟶ B'} (u : Arrow.mk f ⟶ .mk g) : pt f ≫ collapse.map u = pt g :=
  (pushout.inr_desc _ _ _).trans (Category.id_comp _)

lemma reduced (h : ∀ n, Function.Surjective ((f.app n).app .nil)) : Reduced (collapse.obj (.mk f)) := fun n => by
  have s := (isPushout f).map ((evaluation _ _).obj n ⋙ (evaluation _ _).obj .nil)
  refine ⟨⟨((pt f).app n).app _ .unit⟩, fun x => ?_⟩
  obtain ⟨b, rfl⟩ | ⟨_, rfl⟩ := Types.eq_or_eq_of_isPushout s x
  · obtain ⟨a, rfl⟩ := h n b
    exact ConcreteCategory.congr_hom s.w a
  · rfl

section
variable {R} {Q : ChainComplex (ModuleCat.{0} R) ℕ} (q : (ch R).obj B ⟶ Q) (w : (ch R).map f ≫ q = 0)

def desc : (ch R).obj (collapse.obj (.mk f)) ⟶ Q := ((isPushout f).map (ch R)).desc q 0 (w.trans comp_zero.symm)
@[reassoc (attr := simp)] lemma π_desc : (ch R).map (π f) ≫ desc f q w = q := IsPushout.inl_desc _ _ _ _
@[reassoc (attr := simp)] lemma pt_desc : (ch R).map (pt f) ≫ desc f q w = 0 := IsPushout.inr_desc _ _ _ _

theorem quasiIso_desc (h : (ShortComplex.mk _ _ w).ShortExact) : QuasiIso (desc f q w) :=
  (quasiIso_g_iff (Formal.shortExact_push h ((isPushout f).map (ch R)) (π_desc f q w) (pt_desc f q w))).2 (acyclic_point R)

lemma desc_naturality {g : A' ⟶ B'} (u : Arrow.mk f ⟶ .mk g) {Q'} (q' : (ch R).obj B' ⟶ Q') (w' : (ch R).map g ≫ q' = 0) (v : Q ⟶ Q')
    (h : (ch R).map u.right ≫ q' = q ≫ v) : (ch R).map (collapse.map u) ≫ desc g q' w' = desc f q w ≫ v := by
  apply ((isPushout f).map (ch R)).hom_ext
  · rw [← Functor.map_comp_assoc, π_map, Functor.map_comp_assoc, π_desc, π_desc_assoc, h]
  · rw [← Functor.map_comp_assoc, pt_map, pt_desc, pt_desc_assoc, zero_comp]
end

variable [Mono f]

def δ (i : ℕ) : (H R (i + 1)).obj (collapse.obj (.mk f)) ⟶ (H R i).obj A :=
  homologyMap (desc f _ (cokernel.condition _)) (i + 1) ≫ (Formal.shortExact_cokernel ((ch R).map f)).δ (i + 1) i rfl

instance quasiIso_desc_cokernel : QuasiIso (desc (R := R) f _ (cokernel.condition _)) := quasiIso_desc _ _ _ (Formal.shortExact_cokernel _)

theorem stable_homology_long_exact_sequence (i : ℕ) : Function.Exact (δ R f i) ((H R i).map f) ∧ Function.Exact ((H R i).map f) ((H R i).map (π f)) ∧
    Function.Exact ((H R (i + 1)).map (π f)) (δ R f i) ∧ Function.Surjective ((H R 0).map (π f)) :=
  Formal.long_exact_sequence_of_quasiIso (Formal.shortExact_cokernel ((ch R).map f)) (quasiIso_desc_cokernel R f) (π_desc f _ (cokernel.condition _)) i

theorem δ_naturality {g : A' ⟶ B'} [Mono g] (u : Arrow.mk f ⟶ .mk g) (i : ℕ) :
    (H R (i + 1)).map (collapse.map u) ≫ δ R g i = δ R f i ≫ (H R i).map u.left := by
  have w := ((CommSq.mk (Arrow.w u)).map (ch R)).w
  let φ : ShortComplex.cokernelSequence ((ch R).map f) ⟶ .cokernelSequence ((ch R).map g) :=
    ⟨(ch R).map u.left, (ch R).map u.right, cokernel.map _ _ _ _ w.symm, w, (cokernel.π_desc _ _ _).symm⟩
  exact (((CommSq.mk (desc_naturality f _ (cokernel.condition _) u _ (cokernel.condition _) _ φ.comm₂₃)).map
    (homologyFunctor _ _ (i + 1))).vert_comp
    ⟨(HomologySequence.δ_naturality φ (Formal.shortExact_cokernel _) (Formal.shortExact_cokernel _) (i + 1) i rfl).symm⟩).w

theorem connMap_iff (c : ℕ) : ConnMap c ((ch R).map f) ↔ ∀ i < c, IsZero ((H R i).obj (collapse.obj (.mk f))) :=
  (connMap_f_iff (Formal.shortExact_cokernel ((ch R).map f)) c).trans <| forall₂_congr fun i _ =>
    (asIso (homologyMap (desc (R := R) f _ (cokernel.condition _)) i)).isZero_iff.symm

theorem isEqv_iff : IsEqv R f ↔ Acyclic R (collapse.obj (.mk f)) :=
  ⟨fun h i => (connMap_iff R f (i + 1)).1 (.of_quasiIso h) i (by omega),
    fun h => ConnMap.quasiIso fun c => (connMap_iff R f c).2 fun i _ => h i⟩

theorem isEqv_π (h : GammaSpaceModel.Acyclic R A) : IsEqv R (π f) :=
  ConnMap.quasiIso fun c => (Formal.connMap_pushout ((isPushout f).map (ch R)) c).2.1
    (.of_isIso fun i _ => (h i).isIso (acyclic_point R i) _)
end collapse

def stableChainDiagonalBar : each _ (bar ⋙ underivedChains R) ⋙ diagonal _ ≅ stableSimplicialChains R := Functor.isoWhiskerLeft (each _ bar) (Formal.diagonalEach (lin R))

def stableChainDiagonal : each _ (stableSimplicialChains R) ⋙ diagonal _ ≅ diagonal _ ⋙ stableSimplicialChains R :=
  Functor.isoWhiskerRight ((Functor.whiskeringRight _ _ _).mapIso (stableChainDiagonalBar R).symm) _ ≪≫ Formal.diagonalAssoc _ ≪≫
    Functor.isoWhiskerLeft _ (stableChainDiagonalBar R)

def stableChainViaModules : each _ (Cross.freeM R ⋙ Cross.simplicialBar R) ⋙ diagonal _ ≅ stableSimplicialChains R :=
  Functor.isoWhiskerRight ((Functor.whiskeringRight _ _ _).mapIso (Cross.simplicialBarIso R).symm) _ ≪≫ stableChainDiagonalBar R

theorem connMap_of_level_mod {M N : SimplicialObject (Cross.GammaModule R)} (f : M ⟶ N) {c : ℕ}
    (h : ∀ K, ConnMap c ((each _ ((evaluation _ _).obj K) ⋙ alternatingFaceMapComplex _).map f)) :
    ConnMap c ((each _ (Cross.simplicialBar R) ⋙ diagonal _ ⋙ alternatingFaceMapComplex _).map f) :=
  have : (Cross.simplicialBar R ⋙ alternatingFaceMapComplex _).Additive := inferInstanceAs (Cross.cx R).Additive
  Formal.connMap_exact _ (fun _ => Cross.shortExact_barComplex) (Formal.connMap_of_eval f h)

theorem connMap_of_level {X Y : GSp} (f : X ⟶ Y) {c : ℕ}
    (h : ∀ K, ConnMap c ((level K ⋙ each _ (ModuleCat.free R) ⋙ alternatingFaceMapComplex _).map f)) : ConnMap c ((ch R).map f) :=
  .of_natIso (Functor.isoWhiskerRight (stableChainViaModules R) (alternatingFaceMapComplex _)) (connMap_of_level_mod R ((each _ (Cross.freeM R)).map f) h)

theorem connMap_chains_diagonal {X Y : SimplicialObject GSp} (f : X ⟶ Y) (c : ℕ) (h : ∀ a, ConnMap (c - a) ((ch R).map (f.app (op ⦋a⦌)))) :
    ConnMap c ((ch R).map ((diagonal _).map f)) :=
  ConnMap.of_natIso (Functor.isoWhiskerRight (stableChainDiagonal R) (alternatingFaceMapComplex _)) (f := f)
    (connMap_diagonal ((each _ (stableSimplicialChains R)).map f) c h)

theorem connMap_cst_tensor (B : SSet.{0}) {X Y : GSp} {f : X ⟶ Y} {c : ℕ} (h : ConnMap c ((ch R).map f)) :
    ConnMap c ((ch R).map (cst.obj B ◁ f)) :=
  ConnMap.of_natIso (Functor.isoWhiskerRight (stableChainTensorLeft R B).symm (alternatingFaceMapComplex _)) (f := f)
    (Formal.connMap_whiskerLeft ((each _ (ModuleCat.free R)).obj B) (fun n => inferInstanceAs (Module.Flat R (B.obj n →₀ R))) h)

theorem connMap_cst_map {A B : SSet.{0}} (f : A ⟶ B) (X : GSp) {c : ℕ}
    (h : ConnMap c ((each _ (ModuleCat.free R) ⋙ alternatingFaceMapComplex _).map f)) : ConnMap c ((ch R).map (cst.map f ▷ X)) :=
  ConnMap.of_natIso (Functor.isoWhiskerRight (stableChainTensorRight R X).symm (alternatingFaceMapComplex _)) (f := f)
    (Formal.connMap_whiskerRight ((stableSimplicialChains R).obj X) inferInstance h)

def SimplicialObjectHomotopy.stable {X Y : GSp} {f g : X ⟶ Y} (T : SimplicialObjectHomotopy f g) : SimplicialObjectHomotopy ((stableSimplicialChains R).map f) ((stableSimplicialChains R).map g) :=
  (T.whisker bar).diag.whisker (lin R)

lemma SimplicialObjectHomotopy.H_eq {X Y : GSp} {f g : X ⟶ Y} (T : SimplicialObjectHomotopy f g) (i : ℕ) : (H R i).map f = (H R i).map g := (T.stable R).homologyMap_eq i

lemma SimplicialObjectHomotopy.isEqv {X Y : GSp} {f : X ⟶ Y} (s : Y ⟶ X) (h : s ≫ f = 𝟙 _) (T : SimplicialObjectHomotopy (f ≫ s) (𝟙 _)) : IsEqv R f :=
  (isEqv_iff_isIso R f).2 fun i => ⟨(H R i).map s, by rw [← Functor.map_comp, T.H_eq R, CategoryTheory.Functor.map_id],
    by rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]⟩

namespace Formal

def squash {n : ℕ} {m : SimplexCategoryᵒᵖ} (α : Fin (m.unop.len + 1) →o Bool) (x : (Δ[n] : SSet.{0}).obj m) : (Δ[n] : SSet.{0}).obj m :=
  SSet.stdSimplex.objMk ⟨fun i => bif α i then x.down.toOrderHom i else 0, fun i j h => by
    cases e : α i
    · simp [e]
    · simpa [e, Bool.le_iff_imp.1 (α.monotone h) e] using x.down.toOrderHom.monotone h⟩

lemma squash_true {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{0}).obj m) : squash (OrderHom.const _ true) x = x :=
  SSet.stdSimplex.ext (d := m.unop.len) _ x fun _ => rfl

theorem isEqv_simplex (n : ℕ) (X : GSp) : IsEqv R (CartesianMonoidalCategory.snd (cst.obj Δ[n]) X) :=
  SimplicialObjectHomotopy.isEqv R ⟨fun _ => ⟨fun _ => ↾fun x => (SSet.stdSimplex.objMk (OrderHom.const _ 0), x), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩ rfl
    ⟨fun _ α => ⟨fun _ => ↾fun x => (squash α x.1, x.2), fun _ _ _ => rfl⟩, fun _ _ => rfl, fun _ => rfl,
      fun _ => GammaSet₂.hom_ext fun _ x => Prod.ext (squash_true x.1) rfl⟩

lemma mem_horn {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{0}).obj m) :
    x ∈ (SSet.horn (n + 1) 0).obj m ↔ ∃ j : Fin (n + 1), ∀ i, SSet.stdSimplex.asOrderHom x i ≠ j.succ := by
  change ¬ _ = _ ↔ _
  rw [Set.eq_univ_iff_forall, Fin.forall_fin_succ]
  simp

theorem isEqv_horn (n : ℕ) (X : GSp) : IsEqv R (CartesianMonoidalCategory.snd (cst.obj (SSet.horn (n + 1) 0)) X) := by
  have h₀ (m : SimplexCategoryᵒᵖ) : SSet.stdSimplex.objMk (OrderHom.const _ 0) ∈ (SSet.horn.{0} (n + 1) 0).obj m :=
    (mem_horn _).2 ⟨0, fun _ => (Fin.succ_ne_zero _).symm⟩
  have h {m : SimplexCategoryᵒᵖ} (α) (x : (SSet.horn.{0} (n + 1) 0).obj m) : squash α x.1 ∈ (SSet.horn.{0} (n + 1) 0).obj m := by
    obtain ⟨j, hj⟩ := (mem_horn _).1 x.2
    refine (mem_horn _).2 ⟨j, fun i => ?_⟩
    change (bif α i then _ else _) ≠ _
    cases α i
    exacts [(Fin.succ_ne_zero _).symm, hj i]
  exact SimplicialObjectHomotopy.isEqv R ⟨fun m => ⟨fun _ => ↾fun x => (⟨_, h₀ m⟩, x), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩ rfl
    ⟨fun _ α => ⟨fun _ => ↾fun x => (⟨_, h α x.1⟩, x.2), fun _ _ _ => rfl⟩, fun _ _ => rfl, fun _ => rfl,
      fun _ => GammaSet₂.hom_ext fun _ x => Prod.ext (Subtype.ext (squash_true x.1.1)) rfl⟩

theorem isEqv_of_level {X Y : GSp} (f : X ⟶ Y)
    (h : ∀ K, QuasiIso ((level K ⋙ each _ (ModuleCat.free R) ⋙ alternatingFaceMapComplex _).map f)) : IsEqv R f :=
  ConnMap.quasiIso fun _ => connMap_of_level R f fun K => .of_quasiIso (h K)

theorem isEqv_diagonal {X Y : SimplicialObject GSp} (f : X ⟶ Y) (h : ∀ n, IsEqv R (f.app n)) : IsEqv R ((diagonal _).map f) :=
  ConnMap.quasiIso fun c => connMap_chains_diagonal R f c fun _ => .of_quasiIso (h _)

theorem isEqv_of_terms {X Y : GSp} (f : X ⟶ Y) (h : ∀ n, IsEqv R (disc.map (f.app n))) : IsEqv R f :=
  isEqv_diagonal R ((each _ disc).map f) h

theorem isEqv_flatResolutionEval (X : GSp) : IsEqv R (flatResolutionEval.app X) :=
  isEqv_diagonal R (Functor.whiskerLeft X BarH.aug) fun _ => isEqv_of_level R _ (BarH.quasiIso_aug _ _)

theorem isEqv_ringHom {S : Type} [CommRing S] (φ : R →+* S) {X Y : GSp} {f : X ⟶ Y} (h : IsEqv R f) : IsEqv S f :=
  (quasiIso_natIso (chainExtendScalars φ) f).2 (quasiIso_map_of_free ((ch R).map f) _ h)

theorem isEqv_nilpotent {p : ℕ} (h0 : p ≠ 0) (hp : IsNilpotent (p : R)) {X Y : GSp} {f : X ⟶ Y} (h : IsEqv (ZMod p) f) : IsEqv R f := by
  have key (m : ℕ) := (over_iff ((ch ℤ).map f) (Int.castRingHom (ZMod m)) ZMod.intCast_surjective).trans
    (quasiIso_natIso (chainExtendScalars (Int.castRingHom (ZMod m))) f).symm
  obtain ⟨n, hn⟩ := hp
  refine isEqv_ringHom _ (ZMod.castHom (ringChar.dvd (R := R) (x := p ^ (n + 1)) (by simp [pow_succ, hn])) R) ((key _).1 ?_)
  have h := (key p).2 h
  rw [ZMod.ker_intCastRingHom] at h ⊢
  exact Over.pow _ (mem_nonZeroDivisors_of_ne_zero (by simpa)) h n

theorem isEqv_pushout {A B C E : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} [Mono f] (s : IsPushout f g u v) :
    (IsEqv R f ↔ IsEqv R v) ∧ (IsEqv R g ↔ IsEqv R u) := by
  simp only [IsEqv, quasiIso_iff_connMap]
  exact ⟨forall_congr' fun c => (connMap_pushout (s.map (ch R)) c).1, forall_congr' fun c => (connMap_pushout (s.map (ch R)) c).2⟩

instance filtered_H (i : ℕ) : PreservesFilteredColimitsOfSize.{0, 0} (H R i) := ⟨fun _ _ _ => comp_preservesColimitsOfShape _ _⟩
instance sum_H (i : ℕ) (J : Type) : PreservesColimitsOfShape (Discrete J) (H R i) := comp_preservesColimitsOfShape _ _

theorem flat_flatResolution (X : GSp) : GSp.Flat (flatResolution.obj X) := fun n =>
  (GammaSet₂.flat_sigmaCorepresentable fun j : Σ σ : Fin (n.unop.len + 1) ⥤ Gam, (X.obj n).obj (Gam.ι.obj (σ.obj 0)) => Gam.ι.obj (j.1.obj (Fin.last _))).of_iso <|
    NatIso.ofComponents (fun _ => Equiv.toIso ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩) fun _ => rfl

theorem flat_sphere : GSp.Flat sphere := fun _ => (GammaSet₂.flat_corep .one).of_iso <|
  NatIso.ofComponents (fun _ => Equiv.toIso ⟨fun f => FinPt.Hom.fn f (), fun x => ⟨fun _ => x⟩, fun _ => rfl, fun _ => rfl⟩) fun _ => rfl

theorem flat_cst (B : SSet.{0}) : GSp.Flat (cst.obj B) := fun _ =>
  .of_elements (fun x _ e => ⟨.nil, x, FinPt.null _ _, FinPt.null _ _, rfl, e⟩) fun _ _ x _ => ⟨.nil, x, FinPt.null _ _, rfl, rfl⟩

theorem flat_prod {X Y : GammaSet₂} (hX : GammaSet₂.Flat X) (hY : GammaSet₂.Flat Y) : GammaSet₂.Flat (X ⊗ Y) := by
  refine ⟨fun {F} => ⟨fun {c} hc => (Types.isLimit_iff _).2 fun s hs => ?_⟩⟩
  obtain ⟨x, hx, ux⟩ := (Types.isLimit_iff _).1 (hX.1.1 hc) (fun j => (s j).1) fun u => congrArg (·.1) (hs u)
  obtain ⟨y, hy, uy⟩ := (Types.isLimit_iff _).1 (hY.1.1 hc) (fun j => (s j).2) fun u => congrArg (·.2) (hs u)
  exact ⟨(x, y), fun j => Prod.ext (hx j) (hy j), fun z h =>
    Prod.ext (ux z.1 fun j => congrArg (·.1) (h j)) (uy z.2 fun j => congrArg (·.2) (h j))⟩

def baseIncl : level .nil ⋙ cst ⟶ 𝟭 GSp :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ GammaSet₂ GammaSet₂).map (X := (evaluation _ _).obj .nil ⋙ Functor.const _) (Y := 𝟭 _)
    ⟨fun X => ⟨fun K => X.map (FinPt.null _ K), fun K _ f => X.map_comp (FinPt.null _ K) f⟩,
      fun _ _ f => NatTrans.ext (funext fun _ => (f.naturality _).symm)⟩

lemma null_nil (X : GammaSet₂) (x : X.obj .nil) : X.map (FinPt.null _ _) x = x := by
  rw [show FinPt.null .nil .nil = 𝟙 _ from FinPt.hom_ext fun k => k.elim, X.map_id]; rfl

instance mono_baseIncl (X : GSp) : Mono (baseIncl.app X) := (GSp.mono_iff _).2 fun n _ =>
  Function.LeftInverse.injective (g := GammaSet₂.base (X.obj n)) fun x => (GammaSet₂.base_map (X.obj n) _ x).trans (null_nil (X.obj n) x)

def baseArrow : GSp ⥤ Arrow GSp where
  obj X := .mk (baseIncl.app X)
  map f := Arrow.homMk' _ f (baseIncl.naturality f)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem exists_reduction : ∃ (F : GSp ⥤ GSp) (η : 𝟭 GSp ⟶ F), ∀ X, Reduced (F.obj X) ∧ IsEqv ℤ (η.app X) :=
  ⟨baseArrow ⋙ collapse, ⟨fun X => collapse.π (baseIncl.app X), fun _ _ f => (collapse.π_map _ (baseArrow.map f)).symm⟩, fun X =>
    ⟨collapse.reduced _ fun n x => ⟨x, null_nil (X.obj n) x⟩, collapse.isEqv_π ℤ _ (acyclic_const ℤ _)⟩⟩

end Formal
end ArtinAllFields.GammaSpaceModel
