import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.GodementEmbedding
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.CartanCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.Existence
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.SectionsInLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
variable {J : Type} [SmallCategory J]
variable [IsFiltered J] [IsQuasiCompactSeparated X]
theorem col_zero {F : J ⥤ Sh Λ X} (c : Cocone F) (hc : IsColimit c) :
    ((cSys c).H 0).Surj ∧ ((cSys c).H 0).Inj := by
  have : IsQuasiCompactSeparated (top X).left := inferInstanceAs (IsQuasiCompactSeparated X)
  constructor
  · refine (cSys_surj c 0).2 fun x => ?_
    obtain ⟨j, t, ht⟩ := col_sec_surj c hc (top X) (h0Equiv c.pt x)
    obtain ⟨y, rfl⟩ := (h0Equiv (F.obj j)).surjective t
    exact ⟨j, y, (h0Equiv c.pt).injective ((h0Equiv_map _ _).trans ht)⟩
  · refine (cSys_inj c 0).2 fun j y hy => ?_
    obtain ⟨k, a, h⟩ := col_sec_inj c hc (top X) j (h0Equiv _ y)
      ((h0Equiv_map _ _).symm.trans ((congrArg (h0Equiv c.pt) hy).trans (map_zero _)))
    exact ⟨k, a, (h0Equiv (F.obj k)).injective ((h0Equiv_map _ _).trans (h.trans (map_zero _).symm))⟩
theorem col_main (n : ℤ) : ∀ {F : J ⥤ Sh Λ X} (c : Cocone F) (_ : IsColimit c),
    ((cSys c).H n).Surj ∧ ((cSys c).H n).Inj := by
  rcases lt_or_ge n 0 with hn | hn
  · intro F c hc
    have : Subsingleton ((cSys c).H n).pt := cSys_sub c n (subsingleton_HH_single_of_neg _ n hn)
    have : ∀ j, Subsingleton (((cSys c).H n).obj j) := fun j => cSys_sub' c n j (subsingleton_HH_single_of_neg _ n hn)
    exact ⟨AbelianSystemCocone.surj_of_subsingleton, AbelianSystemCocone.inj_of_subsingleton⟩
  induction n, hn using Int.leInduction with
  | base => exact col_zero
  | succ n hn ih =>
    intro F c hc
    obtain ⟨T, η, hm, hT⟩ := exists_godement_embedding Λ X
    let f : F ⟶ F ⋙ T := { app j := η.app (F.obj j), naturality _ _ a := η.naturality (F.map a) }
    have : ∀ j, Mono (f.app j) := fun j => hm _
    obtain ⟨Q, g, w, c₂, h₂, c₃, h₃, f', g', w', hf, hg, h, h'⟩ := exists_shortExact_colimit f c hc
    let R := cTri f g w c c₂ c₃ f' g' w' hf hg h h'
    have : Subsingleton ((cSys c₂).H (n + 1)).pt :=
      cSys_sub _ _ ((col_isCechExactQuasiCompactSep c₂ h₂ fun j => hT _).acyc _ (by omega))
    have : ∀ j, Subsingleton (((cSys c₂).H (n + 1)).obj j) := fun j =>
      cSys_sub' _ _ j (IsCechExactQuasiCompactSep.acyc (F := (F ⋙ T).obj j.unop) (hT _) _ (by omega))
    refine ⟨fun x => ?_, AbelianSystemCocone.four_inj (R.ex₃ n (n + 1) (by omega)) (R.ex₁ n (n + 1) (by omega))
      (ih c₂ h₂).1 (ih c₃ h₃).2 AbelianSystemCocone.inj_of_subsingleton⟩
    obtain ⟨q, rfl⟩ := ((R.ex₁ n (n + 1) (by omega)).p x).1 (Subsingleton.elim _ _)
    obtain ⟨j, y, rfl⟩ := (ih c₃ h₃).1 q
    exact ⟨j, _, AbelianSystemCocone.Hom.natι _ j y⟩
theorem col_surj {F : J ⥤ Sh Λ X} (c : Cocone F) (hc : IsColimit c) (n : ℤ) (x : EtaleHypercohomology ((singleTerm₂ Λ X).obj c.pt) n) :
    ∃ (j : J) (y : EtaleHypercohomology ((singleTerm₂ Λ X).obj (F.obj j)) n), (ar (cι c j)).act y n = x :=
  (cSys_surj c n).1 (col_main n c hc).1 x
theorem col_inj {F : J ⥤ Sh Λ X} (c : Cocone F) (hc : IsColimit c) (n : ℤ) (j : J) (y : EtaleHypercohomology ((singleTerm₂ Λ X).obj (F.obj j)) n)
    (h : (ar (cι c j)).act y n = 0) : ∃ (k : J) (a : j ⟶ k), (ar (F.map a)).act y n = 0 :=
  (cSys_inj c n).1 (col_main n c hc).2 j y h
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem sh_zero_of_nbhd {T : SmallScheme₂} (F : Sh Λ T) (P : ∀ {U : SmallScheme₂}, (U ⟶ T) → Prop)
    (base : ∀ (V : SmallScheme₂) (v : V ⟶ T) [Etale v] (x : V), ∃ (U : SmallScheme₂) (u : U ⟶ T) (_ : Etale u) (b : U ⟶ V),
      P u ∧ b ≫ v = u ∧ x ∈ Set.range b)
    (van : ∀ (U : SmallScheme₂) (u : U ⟶ T) [Etale u], P u → Subsingleton (F.obj.obj (op (Scheme.Etale.mk u)))) :
    IsZero F := by
  have hs : ∀ (V : T.Etaleᵒᵖ) (s : F.obj.obj V), s = 0 := by
    rintro ⟨W⟩ s
    choose U u hu b hP hb hx using fun x : W.left => base W.left (eh W) x
    let Z : W.left → T.Etale := fun x => haveI := hu x; Scheme.Etale.mk (u x)
    let π : ∀ x, Z x ⟶ W := fun x => etaleHomMk (V := W) (U := Z x) (b x) (hb x)
    have hS : Sieve.ofArrows Z π ∈ T.smallEtaleTopology W :=
      (Scheme.ofArrows_mem_smallEtaleTopology_iff π).2
        (Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨y, hx y⟩)
    refine Sheaf.isSeparated F W _ hS s 0 fun Y f hf => ?_
    obtain ⟨Z', g, h, ⟨i⟩, rfl⟩ := hf
    have hz := @van (U i) (u i) (hu i) (hP i)
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, map_zero]
    rw [Subsingleton.elim ((F.obj.map (π i).op) s) 0, map_zero]
  refine (IsZero.iff_id_eq_zero F).2 (Sheaf.hom_ext (NatTrans.ext (funext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun s => ?_))))
  rw [hs V s, map_zero, map_zero]

theorem ge_step {T : SmallScheme₂} (C : D Λ T) (P : ∀ {U : SmallScheme₂}, (U ⟶ T) → Prop)
    (base : ∀ (V : SmallScheme₂) (v : V ⟶ T) [Etale v] (x : V), ∃ (U : SmallScheme₂) (u : U ⟶ T) (_ : Etale u) (b : U ⟶ V),
      P u ∧ b ≫ v = u ∧ x ∈ Set.range b)
    (van : ∀ (U : SmallScheme₂) (u : U ⟶ T) [Etale u], P u → ∀ m, Subsingleton (PullbackHypercohomologyAlong C u m)) (b : ℤ) (hb : C.IsGE b) :
    C.IsGE (b + 1) := by
  obtain ⟨C₁, C₃, Tr, h1, h3, h1', -⟩ := exists_trunc C b
  have : C₁.IsGE b := h1' b hb
  obtain ⟨F, α, hα⟩ := exists_single_isCartesianOfDegree C₁ b
  have hF : IsZero F := by
    refine sh_zero_of_nbhd F P base fun U u _ hu => ?_
    haveI := van U u hu b
    have sq : IsPullback u (𝟙 U) (𝟙 T) u := IsPullback.of_vert_isIso ⟨by simp⟩
    obtain ⟨αU, hαU⟩ := exists_isBC sq α (DerivedArrowOver.cartesianArrow u C₁) (DerivedArrowOver.cartesianArrow u ((singleTerm₂ Λ T).obj F))
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have cU : αU.IsCartesianOfDegree := by
      refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := u ≫ 𝟙 T) (k := b) sq.w.symm (by omega) ?_ (DerivedArrowOver.cart_isCartesianOfDegree u ((singleTerm₂ Λ T).obj F))
      rw [hαU.w]
      exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hα _ _
    have pU : αU.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree αU).2 cU
    obtain ⟨TU, -⟩ := Tri.exists_pull (T' := Tr) u (DerivedArrowOver.cartesianArrow u C₁) (DerivedArrowOver.cartesianArrow u C) (DerivedArrowOver.cartesianArrow u C₃)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have : ((derivedEtalePullback Λ u).obj C₃).IsGE (b + 1) := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree u C₃) (b + 1) (b + 1) (by omega)
    haveI := sub_of_isGE (f := 𝟙 U) ((derivedEtalePullback Λ u).obj C₃) (b - 1) (b + 1) (by omega) (L := done Λ U)
    have h0 : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ T).obj F) u 0) := by
      refine ⟨fun x y => (pU 0 b (by omega) (done Λ U)).1 ?_⟩
      have key : ∀ c' : EtaleHypercohomology ((derivedEtalePullback Λ u).obj C₁) b, c' = 0 := by
        intro c'
        have e1 : TU.a.comp c' (𝟙 U) b = 0 := Subsingleton.elim (α := PullbackHypercohomologyAlong C u b) _ _
        obtain ⟨z, hz⟩ := TU.ex₁ (b - 1) b (by omega) _ c' e1
        rw [← hz, Subsingleton.elim z 0, DerivedArrowOver.comp_zero]
      show αU.comp x (𝟙 U) b = αU.comp y (𝟙 U) b
      rw [key (αU.comp x (𝟙 U) b), key (αU.comp y (𝟙 U) b)]
    haveI : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ T).obj F) (eh (Scheme.Etale.mk u)) 0) := h0
    exact (etSec F (Scheme.Etale.mk u)).symm.injective.subsingleton
  have hC₁ : IsZero C₁ := by
    have h2 : IsZero ((derivedEtalePullback Λ (𝟙 T)).obj ((singleTerm₂ Λ T).obj F)) :=
      IsZero.of_iso (Functor.map_isZero (singleTerm₂ Λ T) hF) ((derivedPullbackIdIso Λ T).app _)
    haveI : IsIso (α.hom : _ ⟶ C₁⟦b⟧) := hα
    have h3 : IsZero (C₁⟦b⟧) := IsZero.of_iso h2 (asIso (α.hom : _ ⟶ C₁⟦b⟧)).symm
    exact IsZero.of_iso ((shiftFunctor _ (-b)).map_isZero h3)
      ((shiftFunctorCompIsoId (D Λ T) b (-b) (by omega)).symm.app C₁)
  have hb' : Tr.b.IsCartesianOfDegree := Tr.isCartesianOfDegree_b_iff.2 hC₁
  haveI : IsIso (Tr.b.hom : _ ⟶ C₃⟦(0 : ℤ)⟧) := hb'
  haveI : DerivedCategory.TStructure.t.IsGE ((𝟭 (D Λ T)).obj C₃) (b + 1) := h3
  exact DerivedCategory.TStructure.t.isGE_of_iso (((shiftFunctorZero (D Λ T) ℤ).app C₃).symm ≪≫
    (asIso (Tr.b.hom : _ ⟶ C₃⟦(0 : ℤ)⟧)).symm ≪≫ (derivedPullbackIdIso Λ T).app C) (b + 1)

theorem zero_of_nbhd {T : SmallScheme₂} (C : D Λ T) (hC : Bdd C) (P : ∀ {U : SmallScheme₂}, (U ⟶ T) → Prop)
    (base : ∀ (V : SmallScheme₂) (v : V ⟶ T) [Etale v] (x : V), ∃ (U : SmallScheme₂) (u : U ⟶ T) (_ : Etale u) (b : U ⟶ V),
      P u ∧ b ≫ v = u ∧ x ∈ Set.range b)
    (van : ∀ (U : SmallScheme₂) (u : U ⟶ T) [Etale u], P u → ∀ m, Subsingleton (PullbackHypercohomologyAlong C u m)) : IsZero C := by
  obtain ⟨a, ha⟩ := hC
  have all : ∀ m, a ≤ m → C.IsGE m := fun m hm =>
    Int.le_induction ha (fun k _ hk => ge_step C P base van k hk) m hm
  refine zero_of_all_ge C fun m => ?_
  rcases le_or_gt a m with h | h
  · exact all m h
  · exact DerivedCategory.TStructure.t.isGE_of_ge C m a h.le
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]
section gen
variable {X Y : SmallScheme₂}
def evW (W : X.Etale) : Sh Λ X ⥤ ModuleCat.{0} Λ := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)
instance (W : X.Etale) : PreservesFiniteLimits (evW (Λ := Λ) W) := by unfold evW; infer_instance
instance (W : X.Etale) : (evW (Λ := Λ) W).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
theorem ker_sec {A B : Sh Λ X} (g : A ⟶ B) (W : X.Etale) (s : A.obj.obj (op W)) (h : g.hom.app (op W) s = 0) :
    ∃ t, (kernel.ι g).hom.app (op W) t = s := by
  have e : (ShortComplex.mk _ _ (kernel.condition g)).Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g)
  exact (ShortComplex.moduleCat_exact_iff _).1
    (e.map_of_mono_of_preservesKernel (evW W) (inferInstanceAs (Mono (kernel.ι g))) inferInstance) s h
theorem mono_sec {A B : Sh Λ X} (g : A ⟶ B) [Mono g] (W : X.Etale) : Function.Injective (g.hom.app (op W)) :=
  (ModuleCat.mono_iff_injective ((evW W).map g)).1 inferInstance
def pullbackPushUnit (f : X ⟶ Y) (N : Sh Λ Y) : N ⟶ (push Λ f).obj ((pb Λ f).obj N) := (etalePullbackPushAdj Λ f).homEquiv _ _ (𝟙 _)
theorem uni_iff (f : X ⟶ Y) {M N : Sh Λ Y} (i : M ⟶ N) : i ≫ pullbackPushUnit f N = 0 ↔ (pb Λ f).map i = 0 := by
  have h (M : Sh Λ Y) (i : M ⟶ N) : (etalePullbackPushAdj Λ f).homEquiv _ _ ((pb Λ f).map i) = i ≫ pullbackPushUnit f N := by
    rw [pullbackPushUnit, ← Adjunction.homEquiv_naturality_left, Category.comp_id]
  have h0 := h M 0
  rw [Functor.map_zero, zero_comp] at h0
  rw [← h, ← h0, Equiv.apply_eq_iff_eq]
theorem pullback_comp_map_eq_zero {Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg) (e : f ≫ g = fg) {M N : Sh Λ Z} (i : M ⟶ N)
    (h : (pb Λ g).map i = 0) : (pb Λ fg).map i = 0 := by
  have := (pbComp Λ f g fg e).hom.naturality i
  rw [Functor.comp_map, h, Functor.map_zero, zero_comp] at this
  rw [← cancel_epi ((pbComp Λ f g fg e).hom.app M), ← this, comp_zero]
end gen
variable {I : Type} [SmallCategory I] {F : I ⥤ SmallScheme₂} (c : Cone F)
def oh (F : I ⥤ SmallScheme₂) {k : I} (l : Over k) : F.obj l.left ⟶ F.obj k := F.map l.hom
theorem map_left_comp_oh {k : I} {l m : Over k} (b : m ⟶ l) : F.map b.left ≫ oh F l = oh F m :=
  (F.map_comp _ _).symm.trans (congrArg F.map (Over.w b))
variable {k : I} (N : Sh Λ (F.obj k))
def zF : (Over k)ᵒᵖ ⥤ Sh Λ (F.obj k) where
  obj l := kernel (pullbackPushUnit (oh F l.unop) N)
  map b := kernel.lift _ (kernel.ι _) ((uni_iff _ _).2 (pullback_comp_map_eq_zero _ _ _ (map_left_comp_oh b.unop) _
    ((uni_iff _ _).1 (kernel.condition _))))
  map_id _ := by rw [← cancel_mono (kernel.ι _), kernel.lift_ι, Category.id_comp]
  map_comp _ _ := by rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, kernel.lift_ι, kernel.lift_ι]
def kernelCocone : Cocone (zF N) where
  pt := N
  ι := { app l := kernel.ι (pullbackPushUnit (oh F l.unop) N)
         naturality _ _ _ := (kernel.lift_ι ..).trans (Category.comp_id _).symm }
theorem isLocallyInjectiveCocone_kernelCocone : IsLocallyInjectiveCocone (kernelCocone N) := by
  intro W j s hs x
  have : s = 0 := mono_sec (kernel.ι (pullbackPushUnit (oh F j.unop) N)) W (hs.trans (map_zero _).symm)
  exact ⟨W, 𝟙 _, j, 𝟙 _, ⟨x, rfl⟩, by rw [this, map_zero, map_zero]⟩
def J0 (k : I) (K : D Λ (F.obj k)) (n : ℤ) : Prop :=
  ∀ y : HypercohomologySynonym K n, toPullbackHypercohomology K (cπ c k) n y = 0 → ∃ (l : I) (a : l ⟶ k), toPullbackHypercohomology K (F.map a) n y = 0
theorem toPullbackHypercohomology_eq_zero_iff {T Y : SmallScheme₂} {s : T ⟶ Y} {K' : D Λ T} {K : D Λ Y} {φ : DerivedArrowOver s 0 K' K} (h : φ.IsCartesianOfDegree) {n : ℤ}
    (y : HypercohomologySynonym K n) : toPullbackHypercohomology K s n y = 0 ↔ φ.aw n n (zero_add n) y = 0 := by
  rw [← liftAlong_canonical, map_eq_zero_iff _ (ofPullbackHypercohomology_bijective h).1]
theorem exists_toPullbackHypercohomology_eq_zero {X : SmallScheme₂} [IsQuasiCompactSeparated X] {J : Type} [SmallCategory J] [IsFiltered J] {Z : J ⥤ Sh Λ X} (d : Cocone Z)
    (h : IsColimit d) (N : Sh Λ X) (e : d.pt = N) (T : J → SmallScheme₂) (s : ∀ j, T j ⟶ X)
    (hs : ∀ j, (pb Λ (s j)).map (cι d j) = 0) (n : ℤ) (y : HypercohomologySynonym ((singleTerm₂ Λ X).obj N) n) : ∃ j, toPullbackHypercohomology _ (s j) n y = 0 := by
  subst e
  obtain ⟨l, y, rfl⟩ := col_surj _ h n y
  refine ⟨l, (toPullbackHypercohomology_eq_zero_iff (ofSh_id_isCartesianOfDegree _ d.pt) _).2 ?_⟩
  refine (DerivedArrowOver.act_act _ _ y (Category.comp_id _) _ _ (add_zero 0)).trans ?_
  rw [ofSh_comp_ar, hs, zero_comp, ofSh_zero4l, act_zero']
  rfl
variable [IsCofiltered I] (hc : IsLimit c) [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)]
include hc
theorem isLocallySurjectiveCocone_kernelCocone (hN : IsZero ((pb Λ (cπ c k)).obj N)) : IsLocallySurjectiveCocone (kernelCocone N) := by
  intro W s x
  obtain ⟨i, y, hy⟩ := W.left.affineCover.exists_eq x
  let W' : (F.obj k).Etale := Scheme.Etale.mk (W.left.affineCover.f i ≫ eh W)
  let p : W' ⟶ W := etaleHomMk (W.left.affineCover.f i) rfl
  have : IsQuasiCompactSeparated W'.left := of_affine4l (W.left.affineCover.X i)
  obtain ⟨l, a, h⟩ := lim_sec_inj' c hc N W' (N.obj.map p.op s) (by
    have : sec (𝟙 ((pb Λ (cπ c k)).obj N)) (etaleBaseChangeFst (cπ c k) W') (etaleBaseChange_isPullback _ W').w = 0 := by
      rw [hN.eq_of_src (𝟙 _) (𝟙 _ ≫ 0), sec_post]
      exact comp_zero
    exact (congrArg (fun g => g.hom (N.obj.map p.op s)) this).trans rfl)
  rw [sec_fst] at h
  obtain ⟨t, ht⟩ := ker_sec (pullbackPushUnit (F.map a) N) W' _ h
  exact ⟨W', p, op (Over.mk a), t, ⟨y, hy⟩, ht⟩
theorem j0_of_zero (hN : IsZero ((pb Λ (cπ c k)).obj N)) (n : ℤ) : J0 c k ((singleTerm₂ Λ _).obj N) n := by
  intro y _
  obtain ⟨h⟩ := isColimit_of_loc _ (isLocallySurjectiveCocone_kernelCocone c N hc hN) (isLocallyInjectiveCocone_kernelCocone N)
  obtain ⟨l, hl⟩ := exists_toPullbackHypercohomology_eq_zero _ h N rfl (fun l => F.obj l.unop.left) (fun l => oh F l.unop)
    (fun l => (uni_iff _ _).1 (kernel.condition _)) n y
  exact ⟨l.unop.left, l.unop.hom, hl⟩
theorem j0_zero : J0 c k ((singleTerm₂ Λ _).obj N) 0 := by
  have key {T : SmallScheme₂} (s : T ⟶ F.obj k) (y : HypercohomologySynonym ((singleTerm₂ Λ _).obj N) 0) : toPullbackHypercohomology _ s 0 y = 0 ↔
      sec (𝟙 ((pb Λ s).obj N)) (etaleBaseChangeFst s (top _)) (etaleBaseChange_isPullback _ _).w (h0Equiv N y) = 0 := by
    rw [toPullbackHypercohomology_eq_zero_iff (ofSh_id_isCartesianOfDegree s N), sec_fst]
    refine ((h0Equiv _).map_eq_zero_iff).symm.trans ?_
    refine (Eq.congr_left (h0Equiv_act (𝟙 ((pb Λ s).obj N)) y)).trans ?_
    exact map_eq_zero_iff _ ((ModuleCat.mono_iff_injective ((pushΓ Λ s).hom.app _)).1 inferInstance)
  intro y hy
  have : IsQuasiCompactSeparated (top (F.obj k)).left := inferInstanceAs (IsQuasiCompactSeparated (F.obj k))
  obtain ⟨l, a, h⟩ := lim_sec_inj' c hc N (top _) (h0Equiv N y) ((key _ y).1 hy)
  exact ⟨l, a, (key _ y).2 h⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {I : Type} [SmallCategory I] {F : I ⥤ SmallScheme₂} (c : Cone F)
def kBase (k : I) : Base (Over k) where
  X l := F.obj l.left
  P := c.pt
  f a := F.map a.left
  π l := cπ c l.left
  ff _ _ := (F.map_comp _ _).symm
  πf a := cπ_w c a.left
def overSystemToObj (k : I) : (kBase c k).To (F.obj k) where
  g l := oh F l
  gP := cπ c k
  fg a := map_left_comp_oh a
  πg l := cπ_w c l.hom
def ComesFromFiniteLevel (k : I) (K : D Λ (F.obj k)) (n : ℤ) (x : PullbackHypercohomology K (cπ c k) n) : Prop :=
  ∃ (l : I) (a : l ⟶ k) (y : PullbackHypercohomology K (F.map a) n), trw K (cπ c l) _ _ (cπ_w c a) n y = x
theorem exists_eq_iff_comesFromFiniteLevel (k : I) (K : D Λ (F.obj k)) (n : ℤ) (x : PullbackHypercohomology K (cπ c k) n) :
    (∃ i y, ((overSystemToObj c k).pS K n).ι i y = x) ↔ ComesFromFiniteLevel c k K n x :=
  ⟨fun ⟨l, y, h⟩ => ⟨l.left, l.hom, y, h⟩, fun ⟨_, a, y, h⟩ => ⟨Over.mk a, y, h⟩⟩
section core
variable {Y : SmallScheme₂} {i : I} {g : F.obj i ⟶ Y} {K : D Λ Y} {K' : D Λ (F.obj i)} {α : DerivedArrowOver g 0 K' K} (hα : α.IsCartesianOfDegree) {n : ℤ}
  {gP : c.pt ⟶ Y} (e : cπ c i ≫ g = gP)
include hα
theorem core_inj (h : J0 c i K' n) (y : PullbackHypercohomology K g n) (hy : trw K (cπ c i) g gP e n y = 0) :
    ∃ (l : I) (a : l ⟶ i), ∀ g' e', trw K (F.map a) g g' e' n y = 0 := by
  obtain ⟨l, a, h⟩ := h (ofPullbackHypercohomology α n y) (by rw [canonical_liftAlong α _ gP e, hy, map_zero])
  refine ⟨l, a, fun g' e' => ?_⟩
  rwa [canonical_liftAlong α _ g' e', map_eq_zero_iff _ (plw_bijective hα _ _ _ _).1] at h
theorem core_surj (x : PullbackHypercohomology K gP n) (h : ComesFromFiniteLevel c i K' n (hypercohomologyMapOfArrow α _ gP e n n (zero_add n) x)) :
    ∃ (l : I) (a : l ⟶ i), ∀ g' (e' : F.map a ≫ g = g'), ∃ y : PullbackHypercohomology K g' n,
      trw K (cπ c l) g' gP (by rw [← e', ← Category.assoc, cπ_w, e]) n y = x := by
  obtain ⟨l, a, y, h⟩ := h
  refine ⟨l, a, fun g' e' => ?_⟩
  obtain ⟨y, rfl⟩ := (plw_bijective hα _ g' e' (zero_add n)).2 y
  rw [transition_pullAlong α _ g' e' _ _ gP e _ (by rw [← e', ← Category.assoc, cπ_w, e])] at h
  exact ⟨y, (plw_bijective hα _ _ _ _).1 h⟩
end core
theorem inj_of_j0 (k : I) (G : Sh Λ (F.obj k)) (n : ℤ)
    (h : ∀ (l : I) (a : l ⟶ k), J0 c l ((singleTerm₂ Λ _).obj ((pb Λ (F.map a)).obj G)) n) :
    ((overSystemToObj c k).pS ((singleTerm₂ Λ _).obj G) n).Inj := by
  intro l y hy
  obtain ⟨m, b, H⟩ := core_inj c (ofSh_id_isCartesianOfDegree (F.map l.hom) G) (cπ_w c l.hom) (h l.left l.hom) y hy
  exact ⟨Over.mk (b ≫ l.hom), Over.homMk b rfl, H _ (F.map_comp _ _).symm⟩
theorem comesFromFiniteLevel_of_plw {l k : I} (a : l ⟶ k) {K : D Λ (F.obj k)} {K' : D Λ (F.obj l)} {α : DerivedArrowOver (F.map a) 0 K' K}
    (hα : α.IsCartesianOfDegree) {n : ℤ} (x : PullbackHypercohomology K (cπ c k) n)
    (h : ComesFromFiniteLevel c l K' n (hypercohomologyMapOfArrow α _ _ (cπ_w c a) n n (zero_add n) x)) : ComesFromFiniteLevel c k K n x := by
  obtain ⟨m, b, H⟩ := core_surj c hα (cπ_w c a) x h
  obtain ⟨y, hy⟩ := H _ (F.map_comp b a).symm
  exact ⟨m, b ≫ a, y, hy⟩
theorem exists_J {T Y : SmallScheme₂} (p : T ⟶ Y) (G : Sh Λ T) (n : ℤ) (hn : 0 ≤ n) (x : HypercohomologySynonym ((singleTerm₂ Λ T).obj G) n) :
    ∃ (J : Sh Λ T) (ι : G ⟶ J) (t : HypercohomologySynonym ((singleTerm₂ Λ Y).obj ((push Λ p).obj J)) n), Mono ι ∧
      (DerivedArrowOver.ofSh (pullbackPushCounit p J)).aw n n (zero_add n) t = (ar ι).aw n n (zero_add n) x := by
  rcases hn.eq_or_lt with rfl | hn
  · obtain ⟨s, hs⟩ := (ModuleCat.epi_iff_surjective ((pushΓ Λ p).hom.app G)).1 inferInstance
      (h0Equiv G ((ar (𝟙 G)).act x 0))
    obtain ⟨t, rfl⟩ := (h0Equiv ((push Λ p).obj G)).surjective s
    refine ⟨G, 𝟙 G, t, inferInstance, (h0Equiv G).injective ((h0Equiv_act (pullbackPushCounit p G) t).trans ?_)⟩
    rw [pullbackPushCounit, Equiv.apply_symm_apply, CategoryTheory.Functor.map_id]
    exact hs
  · exact ⟨Injective.under G, Injective.ι G, 0, inferInstance, (subsingleton_HH_single_of_injective _ n hn).elim _ _⟩
def HS {X : SmallScheme₂} (G : Sh Λ X) (n : ℤ) : Type 1 := HypercohomologySynonym ((singleTerm₂ Λ X).obj G) n
instance {X : SmallScheme₂} (G : Sh Λ X) (n : ℤ) : AddCommGroup (HS G n) := inferInstanceAs (AddCommGroup (HypercohomologySynonym _ n))
def sheafCohomologyMap {X : SmallScheme₂} {G G' : Sh Λ X} (a : G ⟶ G') (n : ℤ) : HS G n →+ HS G' n := (ar a).aw n n
theorem exists_sheafCohomologyMap_eq_zero_of_isColimit {X : SmallScheme₂} [IsQuasiCompactSeparated X] {J : Type} [SmallCategory J] [IsFiltered J] {Z : J ⥤ Sh Λ X} (d : Cocone Z)
    (h : IsColimit d) (n : ℤ) (j : J) (y : HS (Z.obj j) n) (hy : sheafCohomologyMap (cι d j) n y = 0) :
    ∃ (k : J) (a : j ⟶ k), sheafCohomologyMap (Z.map a) n y = 0 := (cSys_inj _ n).1 (col_main n _ h).2 j y hy
theorem mono_of_isIso_comp_comp {A : Type*} [Category* A] {a b c d : A} (e : a ⟶ b) [IsIso e] (f : b ⟶ c) (g : c ⟶ d)
    (ι : a ⟶ d) [Mono ι] (h : e ≫ f ≫ g = ι) : Mono f := by
  rw [← IsIso.eq_inv_comp] at h
  have : Mono (f ≫ g) := by rw [h]; infer_instance
  exact mono_of_mono f g
variable [IsCofiltered I] (hc : IsLimit c) [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)]
include hc
theorem j_inj (J : Sh Λ c.pt) (k : I) (n : ℤ) (z : HS ((pb Λ (cπ c k)).obj (jT c J k)) n)
    (hz : sheafCohomologyMap (pullbackPushCounit (cπ c k) J) n z = 0) : ∃ (l : I) (a : l ⟶ k), sheafCohomologyMap (jC c J a) n z = 0 := by
  have := isQuasiCompactSeparated_limit_pt F c hc
  obtain ⟨h⟩ := jColim c J hc
  obtain ⟨l, a, hl⟩ := exists_sheafCohomologyMap_eq_zero_of_isColimit _ h n (op k) z hz
  exact ⟨l.unop, a.unop, hl⟩
theorem efface (k : I) (G : Sh Λ (F.obj k)) (n : ℤ) (hn : 0 ≤ n) (x : PullbackHypercohomology ((singleTerm₂ Λ _).obj G) (cπ c k) n) :
    ∃ (l : I) (a : l ⟶ k) (T : Sh Λ (F.obj l)) (u : (pb Λ (F.map a)).obj G ⟶ T) (t : HypercohomologySynonym ((singleTerm₂ Λ _).obj T) n),
      Mono ((pb Λ (cπ c l)).map u) ∧ toPullbackHypercohomology _ (cπ c l) n t = hypercohomologyMapOfArrow (ar u) _ _ (Category.comp_id _) n n (zero_add n)
        (hypercohomologyMapOfArrow (DerivedArrowOver.ofSh (𝟙 _)) _ _ (cπ_w c a) n n (zero_add n) x) := by
  obtain ⟨J, ι, t, hι, ht⟩ := exists_J (cπ c k) _ n hn (ofPullbackHypercohomology (DerivedArrowOver.ofSh (𝟙 ((pb Λ (cπ c k)).obj G))) n x)
  let u : G ⟶ jT c J k := (etalePullbackPushAdj Λ (cπ c k)).homEquiv _ _ ι
  have hu : (pb Λ (cπ c k)).map u ≫ pullbackPushCounit _ J = ι := by
    rw [pullbackPushCounit, ← Adjunction.homEquiv_naturality_left_symm, Category.comp_id, Equiv.symm_apply_apply]
  let z : HypercohomologySynonym ((singleTerm₂ Λ _).obj ((pb Λ (cπ c k)).obj (jT c J k))) n :=
    (DerivedArrowOver.ofSh (𝟙 _)).aw n n (zero_add n) t - (ar ((pb Λ (cπ c k)).map u)).aw n n (zero_add n)
      (ofPullbackHypercohomology (DerivedArrowOver.ofSh (𝟙 ((pb Λ (cπ c k)).obj G))) n x)
  have hz : (ar (pullbackPushCounit (cπ c k) J)).aw n n (zero_add n) z = 0 := by
    rw [map_sub, DerivedArrowOver.aw_aw_eq_comp_aw _ _ _ (Category.id_comp _) _ _ (add_zero 0),
      DerivedArrowOver.aw_aw_eq_comp_aw _ _ _ (Category.id_comp _) _ _ (add_zero 0), ar_comp_ofSh, arrowOfSheafHom_comp, hu, Category.id_comp, ht, sub_self]
  obtain ⟨l, a, hl⟩ := j_inj c hc J k n z hz
  replace hl : (ar (jC c J a)).aw n n (zero_add n) z = 0 := hl
  have hn : (pbComp Λ _ _ _ (cπ_w c a)).inv.app G ≫ (pb Λ (cπ c l)).map ((pb Λ (F.map a)).map u ≫ jτ c J a) =
      (pb Λ (cπ c k)).map u ≫ jC c J a := by
    rw [jC, Category.comp_id, ← Category.assoc, (pbComp Λ _ _ _ (cπ_w c a)).inv.naturality u, Functor.map_comp,
      Category.assoc]
    rfl
  refine ⟨l, a, jT c J l, (pb Λ (F.map a)).map u ≫ jτ c J a, (DerivedArrowOver.ofSh (jτ c J a)).aw n n (zero_add n) t, ?_, ?_⟩
  · have h1 : (pbComp Λ _ _ _ (cπ_w c a)).inv.app G ≫ (pb Λ (cπ c l)).map ((pb Λ (F.map a)).map u ≫ jτ c J a) ≫
        pullbackPushCounit _ J = ι := by rw [← Category.assoc, hn, Category.assoc, jC_comp_cou, hu]
    exact mono_of_isIso_comp_comp _ _ _ _ h1
  · apply (ofPullbackHypercohomology_bijective (ofSh_id_isCartesianOfDegree (cπ c l) (jT c J l))).1
    rw [map_sub, sub_eq_zero, DerivedArrowOver.aw_aw_eq_comp_aw _ _ _ (Category.id_comp _) _ _ (add_zero 0),
      DerivedArrowOver.aw_aw_eq_comp_aw _ _ _ (Category.id_comp _) _ _ (add_zero 0), ar_comp_ofSh, arrowOfSheafHom_comp, aw_ofPullbackHypercohomology, ar_comp_ofSh, Category.id_comp,
      Category.id_comp, ← hn] at hl
    rw [liftAlong_canonical, liftAlong_pullAlong, liftAlong_pullAlong, DerivedArrowOver.aw_aw_eq_comp_aw _ _ _ (cπ_w c a) _ _ (add_zero 0), DerivedArrowOver.ofSh_comp, ofSh_comp_ar, DerivedArrowOver.ofSh_comp,
      CategoryTheory.Functor.map_id]
    refine hl.trans ?_
    exact congrArg (fun g => ofPullbackHypercohomology (DerivedArrowOver.ofSh ((pbComp Λ _ _ _ (cπ_w c a)).inv.app G ≫ g)) n x)
      ((Category.id_comp _).trans (Category.comp_id _)).symm
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
section abs
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
theorem shortExact_cokernel_of_mono₂ {G T : A} (m : G ⟶ T) [Mono m] : (ShortComplex.mk _ _ (cokernel.condition m)).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel m) }
theorem exists_shortExact_mono_factorization {G T : A} (u : G ⟶ T) (P : A ⥤ B) [P.Additive] [P.PreservesMonomorphisms] [Mono (P.map u)] :
    ∃ (N G' : A) (i : N ⟶ G) (e : G ⟶ G') (m : G' ⟶ T) (w : i ≫ e = 0), e ≫ m = u ∧ Mono m ∧
      (ShortComplex.mk i e w).ShortExact ∧ IsZero (P.obj N) := by
  refine ⟨_, _, kernel.ι (Limits.factorThruImage u), Limits.factorThruImage u, Limits.image.ι u, kernel.condition _, Limits.image.fac u,
    inferInstance, { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }, ?_⟩
  refine IsZero.of_mono_eq_zero (P.map (kernel.ι (Limits.factorThruImage u))) ?_
  rw [← cancel_mono (P.map u), ← P.map_comp, zero_comp, ← P.map_zero]
  refine congrArg P.map ?_
  exact (congrArg _ (Limits.image.fac u).symm).trans ((kernel.condition_assoc _ _).trans zero_comp)
end abs
variable {Λ : Type} [CommRing Λ] {I : Type} [SmallCategory I] {F : I ⥤ SmallScheme₂} (c : Cone F)
theorem pullbackHypercohomology_neg_subsingleton {T Y : SmallScheme₂} (g : T ⟶ Y) (G : Sh Λ Y) (n : ℤ) (hn : n < 0) : Subsingleton (PullbackHypercohomology ((singleTerm₂ Λ Y).obj G) g n) :=
  have : Subsingleton (HypercohomologySynonym ((singleTerm₂ Λ T).obj ((pb Λ g).obj G)) n) := subsingleton_HH_single_of_neg _ n hn
  (ofPullbackHypercohomology_bijective (ofSh_id_isCartesianOfDegree g G)).1.subsingleton
theorem pullbackHypercohomology_subsingleton_of_isZero {T Y : SmallScheme₂} (g : T ⟶ Y) (G : Sh Λ Y) (h : IsZero ((pb Λ g).obj G)) (n : ℤ) :
    Subsingleton (PullbackHypercohomology ((singleTerm₂ Λ Y).obj G) g n) :=
  have : Subsingleton (HypercohomologySynonym ((singleTerm₂ Λ T).obj ((pb Λ g).obj G)) n) :=
    ⟨fun _ _ => (((shiftFunctor _ n).map_isZero ((singleTerm₂ Λ T).map_isZero h)).eq_of_tgt _ _)⟩
  (ofPullbackHypercohomology_bijective (ofSh_id_isCartesianOfDegree g G)).1.subsingleton
variable [IsCofiltered I]
theorem j0_step (n : ℤ) (hn : 0 ≤ n) (hS : ∀ k (G : Sh Λ (F.obj k)), ((overSystemToObj c k).pS ((singleTerm₂ Λ _).obj G) n).Surj)
    (hJ : ∀ k (G : Sh Λ (F.obj k)), J0 c k ((singleTerm₂ Λ _).obj G) n) (k : I) (G : Sh Λ (F.obj k)) :
    J0 c k ((singleTerm₂ Λ _).obj G) (n + 1) := by
  intro y hy
  let R := shortExactTriangle (shortExact_cokernel_of_mono₂ (Injective.ι G))
  obtain ⟨q, rfl⟩ : ∃ q, R.c.aw n (n + 1) (by omega) q = y :=
    (R.hypercohomology_exact_first n (n + 1) (by omega) y).1 ((subsingleton_HH_single_of_injective _ _ (by omega)).elim _ _)
  have e := pullAlong_canonical R.c (oh F (Over.mk (𝟙 k))) _ (Category.comp_id _) (show 1 + n = n + 1 by omega) q
  obtain ⟨l, a, h⟩ := AbelianSystemCocone.inj_core ((overSystemToObj c k).ex₃ R n (n + 1) (by omega)) (hS k _)
    (inj_of_j0 c k _ n fun _ _ => hJ _ _) (Over.mk (𝟙 k)) (toPullbackHypercohomology _ (oh F (Over.mk (𝟙 k))) n q)
    ((congrArg _ e).trans ((transition_canonical _ _ _ _ _ _).trans hy))
  exact ⟨l.left, l.hom, ((congrArg _ e).trans (transition_canonical _ _ _ _ (map_left_comp_oh a) _)).symm.trans h⟩
variable (hc : IsLimit c) [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)]
include hc
theorem s_step (n : ℤ) (hn : 0 ≤ n + 1) (hS : ∀ k (G : Sh Λ (F.obj k)), ((overSystemToObj c k).pS ((singleTerm₂ Λ _).obj G) n).Surj)
    (hJ : ∀ k (G : Sh Λ (F.obj k)), J0 c k ((singleTerm₂ Λ _).obj G) (n + 1)) (k : I) (G : Sh Λ (F.obj k)) :
    ((overSystemToObj c k).pS ((singleTerm₂ Λ _).obj G) (n + 1)).Surj := by
  intro x
  refine (exists_eq_iff_comesFromFiniteLevel c k _ _ x).2 ?_
  obtain ⟨l, a, T, u, t, hu, ht⟩ := efface c hc k G (n + 1) hn x
  refine comesFromFiniteLevel_of_plw c a (ofSh_id_isCartesianOfDegree (F.map a) G) x ((exists_eq_iff_comesFromFiniteLevel c l _ _ _).1 ?_)
  generalize hypercohomologyMapOfArrow (DerivedArrowOver.ofSh (𝟙 ((pb Λ (F.map a)).obj G))) _ _ (cπ_w c a) (n + 1) (n + 1) (zero_add _) x = x' at ht
  obtain ⟨N, G', i, e, m, w, rfl, hm, h₁, hN⟩ := exists_shortExact_mono_factorization u (pb Λ (cπ c l))
  let R₁ := shortExactTriangle h₁
  let R₂ := shortExactTriangle (shortExact_cokernel_of_mono₂ m)
  rw [← arrowOfSheafHom_comp, ← pullAlong_pullAlong (ar m) (ar e) _ _ _ (Category.comp_id _) (Category.comp_id _)] at ht
  obtain ⟨j, y, hy⟩ := AbelianSystemCocone.surj_core ((overSystemToObj c l).ex₁ R₂ n (n + 1) (by omega)) ((overSystemToObj c l).ex₂ R₂ (n + 1)) (hS l _)
    (inj_of_j0 c l _ _ fun _ _ => hJ _ _) (hypercohomologyMapOfArrow (ar e) _ _ (Category.comp_id _) _ _ (zero_add _) x') (Over.mk (𝟙 l))
    (toPullbackHypercohomology _ (oh F (Over.mk (𝟙 l))) (n + 1) t) ((transition_canonical _ _ _ _ _ _).trans ht)
  have : Subsingleton ((overSystemToObj c l).pS ((singleTerm₂ Λ _).obj N) (n + 1)).pt := pullbackHypercohomology_subsingleton_of_isZero _ N hN _
  exact AbelianSystemCocone.surj_core ((overSystemToObj c l).ex₂ R₁ (n + 1)) ((overSystemToObj c l).ex₃ R₁ (n + 1) (n + 2) (by omega))
    AbelianSystemCocone.surj_of_subsingleton (inj_of_j0 c l _ _ fun j b => j0_of_zero c _ hc
      (hN.of_iso ((pbComp Λ _ _ _ (cπ_w c b)).app N)) _) x' j y hy
theorem lim_sheaf (n : ℤ) : (∀ k (G : Sh Λ (F.obj k)), ((overSystemToObj c k).pS ((singleTerm₂ Λ _).obj G) n).Surj) ∧
    ∀ k (G : Sh Λ (F.obj k)), J0 c k ((singleTerm₂ Λ _).obj G) n := by
  have neg (n : ℤ) (hn : n < 0) : (∀ k (G : Sh Λ (F.obj k)), ((overSystemToObj c k).pS ((singleTerm₂ Λ _).obj G) n).Surj) ∧
      ∀ k (G : Sh Λ (F.obj k)), J0 c k ((singleTerm₂ Λ _).obj G) n := by
    refine ⟨fun k G => ?_, fun k G y _ => ⟨k, 𝟙 k, (pullbackHypercohomology_neg_subsingleton _ G n hn).elim _ _⟩⟩
    have : Subsingleton ((overSystemToObj c k).pS ((singleTerm₂ Λ _).obj G) n).pt := pullbackHypercohomology_neg_subsingleton _ G n hn
    exact AbelianSystemCocone.surj_of_subsingleton
  rcases lt_or_ge n (-1) with hn | hn
  · exact neg n (by omega)
  induction n, hn using Int.leInduction with
  | base => exact neg _ (by omega)
  | succ n hn ih =>
    have hJ : ∀ k (G : Sh Λ (F.obj k)), J0 c k ((singleTerm₂ Λ _).obj G) (n + 1) := by
      rcases hn.eq_or_lt with rfl | hn
      · exact fun k G => j0_zero c G hc
      · exact j0_step c n (by omega) ih.1 ih.2
    exact ⟨s_step c hc n (by omega) ih.1 hJ, hJ⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
section lim
variable {I : Type} [SmallCategory I] (F : I ⥤ Over X) (c : Cone F)
def oBase : Base I where
  X i := (F.obj i).left
  P := c.pt.left
  f a := (F.map a).left
  π i := (c.π.app i).left
  ff _ _ := by rw [F.map_comp]; rfl
  πf a := congrArg (·.left) (c.w a)
def overDiagramToBase : (oBase F c).To X where
  g i := (F.obj i).hom
  gP := c.pt.hom
  fg a := Over.w (F.map a)
  πg i := Over.w (c.π.app i)
variable [IsCofiltered I] (hc : IsLimit c)
  [∀ i, IsQuasiCompactSeparated (F.obj i).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left] (K : D Λ X) (hK : Bdd K) (n : ℤ)
include hc hK
theorem lim_main : ((overDiagramToBase F c).pS K n).Surj ∧ ((overDiagramToBase F c).pS K n).Inj := by
  refine (overDiagramToBase F c).dev (fun G n => ?_) K hK n
  have : ∀ i, IsQuasiCompactSeparated ((F ⋙ Over.forget X).obj i) := fun i => inferInstanceAs (IsQuasiCompactSeparated (F.obj i).left)
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom ((F ⋙ Over.forget X).map a) := fun a =>
    inferInstanceAs (IsAffineHom (F.map a).left)
  let c' := (Over.forget X).mapCone c
  let g (i : I) : (F ⋙ Over.forget X).obj i ⟶ X := (F.obj i).hom
  let gP : c'.pt ⟶ X := c.pt.hom
  have e i : cπ c' i ≫ g i = gP := Over.w (c.π.app i)
  obtain ⟨hS, hJ⟩ := lim_sheaf (Λ := Λ) c' (isLimit_forget F c hc) n
  constructor
  · intro x
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
    obtain ⟨l, a, H⟩ := core_surj c' (ofSh_id_isCartesianOfDegree (g i) G) (e i) x ((exists_eq_iff_comesFromFiniteLevel c' i _ _ _).1 (hS i _ _))
    exact ⟨l, H (g l) (Over.w (F.map a))⟩
  · intro i y hy
    obtain ⟨l, a, H⟩ := core_inj c' (ofSh_id_isCartesianOfDegree (g i) G) (e i) (hJ i _) y hy
    exact ⟨l, a, H (g l) (Over.w (F.map a))⟩
theorem exists_trw_eq_of_isLimit (x : PullbackHypercohomology K c.pt.hom n) :
    ∃ (i : I) (y : PullbackHypercohomology K (F.obj i).hom n), trw K (c.π.app i).left _ _ (Over.w _) n y = x :=
  (lim_main F c hc K hK n).1 x
theorem exists_trw_eq_zero_of_isLimit (i : I) (y : PullbackHypercohomology K (F.obj i).hom n) (h : trw K (c.π.app i).left _ c.pt.hom (Over.w _) n y = 0) :
    ∃ (j : I) (a : j ⟶ i), trw K (F.map a).left _ (F.obj j).hom (Over.w _) n y = 0 :=
  (lim_main F c hc K hK n).2 i y h
end lim
theorem trw_eq_res {T T' : SmallScheme₂} (K : D Λ X) (b : T' ⟶ T) (g g' h) (n : ℤ) (y : PullbackHypercohomologyAlong K g n) :
    trw K b g g' h n y = y.res b g' h := rfl
section lim
variable {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over X) (c : Cone F) (hc : IsLimit c)
  [∀ i, IsQuasiCompactSeparated (F.obj i).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left] (K : D Λ X) (hK : Bdd K) (n : ℤ)
include hc hK
theorem lim_surj (x : PullbackHypercohomologyAlong K c.pt.hom n) :
    ∃ (i : I) (y : PullbackHypercohomologyAlong K (F.obj i).hom n), y.res (c.π.app i).left _ (Over.w _) = x :=
  exists_trw_eq_of_isLimit F c hc K hK n x
theorem lim_inj (i : I) (y : PullbackHypercohomologyAlong K (F.obj i).hom n) (h : y.res (c.π.app i).left c.pt.hom (Over.w _) = 0) :
    ∃ (j : I) (a : j ⟶ i), y.res (F.map a).left (F.obj j).hom (Over.w _) = 0 :=
  exists_trw_eq_zero_of_isLimit F c hc K hK n i y h
end lim
section colim
variable [IsQuasiCompactSeparated X] {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ Sh Λ X) (c : Cocone F) (hc : IsColimit c) (n : ℤ)
include hc
theorem colim_surj (x : EtaleHypercohomology ((singleTerm₂ Λ X).obj c.pt) n) :
    ∃ (j : J) (y : EtaleHypercohomology ((singleTerm₂ Λ X).obj (F.obj j)) n), (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (c.ι.app j))).act y n = x :=
  col_surj c hc n x
theorem colim_inj (j : J) (y : EtaleHypercohomology ((singleTerm₂ Λ X).obj (F.obj j)) n)
    (h : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (c.ι.app j))).act y n = 0) :
    ∃ (k : J) (a : j ⟶ k), (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (F.map a))).act y n = 0 :=
  col_inj c hc n j y h
end colim
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

instance isAffineHom_snd4b {X Y Z : SmallScheme₂} (f : X ⟶ Z) (g : Y ⟶ Z) [IsAffineHom f] :
    IsAffineHom (pullback.snd f g) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback f g) ‹_›

theorem isQuasiCompactSeparated_of_isAffineHom (f : Y ⟶ X) [IsAffineHom f] [IsQuasiCompactSeparated X] : IsQuasiCompactSeparated Y where
  qc := QuasiCompact.compactSpace_of_compactSpace f
  sep := ⟨by rw [← terminal.comp_from f]; infer_instance⟩

theorem DerivedArrowOver.act_zero {f : X ⟶ Y} {n m k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k h = 0 :=
  (DerivedArrowOver.actLinearMap φ n k h).map_zero

theorem PullbackHypercohomologyAlong.res_zero {K : D Λ X} {T T' : SmallScheme₂} {a : T ⟶ X} {n : ℤ} (b : T' ⟶ T) (a' : T' ⟶ X) (h : b ≫ a = a') :
    (0 : PullbackHypercohomologyAlong K a n).res b a' h = 0 :=
  DerivedArrowOver.act_zero _ _

theorem PullbackHypercohomologyAlong.res_congr {K : D Λ X} {T T' : SmallScheme₂} {a : T ⟶ X} {n : ℤ} (c : PullbackHypercohomologyAlong K a n) {b b' : T' ⟶ T} (a' : T' ⟶ X)
    (e : b = b') (h : b ≫ a = a') : c.res b a' h = c.res b' a' (e ▸ h) := by
  subst e; rfl

theorem res_nat {S : SmallScheme₂} {p : X ⟶ S} {n : ℤ} {K : D Λ X} {L : D Λ S} (φ : DerivedArrowOver p n K L)
    {T₁ T₂ X₁ X₂ : SmallScheme₂} {t₁ : T₁ ⟶ S} {t₂ : T₂ ⟶ S} {x₁ : X₁ ⟶ X} {x₂ : X₂ ⟶ X} {p₁ : X₁ ⟶ T₁}
    {p₂ : X₂ ⟶ T₂} (sq₁ : p₁ ≫ t₁ = x₁ ≫ p) (sq₂ : p₂ ≫ t₂ = x₂ ≫ p)
    (φ₁ : DerivedArrowOver p₁ n ((derivedEtalePullback Λ x₁).obj K) ((derivedEtalePullback Λ t₁).obj L)) (φ₂ : DerivedArrowOver p₂ n ((derivedEtalePullback Λ x₂).obj K) ((derivedEtalePullback Λ t₂).obj L))
    (R₁ : φ₁.comp (DerivedArrowOver.cartesianArrow t₁ L) (x₁ ≫ p) n sq₁ = (DerivedArrowOver.cartesianArrow x₁ K).comp φ (x₁ ≫ p) n)
    (R₂ : φ₂.comp (DerivedArrowOver.cartesianArrow t₂ L) (x₂ ≫ p) n sq₂ = (DerivedArrowOver.cartesianArrow x₂ K).comp φ (x₂ ≫ p) n)
    (a : T₂ ⟶ T₁) (b : X₂ ⟶ X₁) (ha : a ≫ t₁ = t₂) (hb : b ≫ x₁ = x₂) (hab : p₂ ≫ a = b ≫ p₁)
    (m k : ℤ) (hk : n + m = k) (c : PullbackHypercohomologyAlong L t₁ m) :
    φ₂.act (c.res a t₂ ha) k = PullbackHypercohomologyAlong.res (φ₁.act c k) b x₂ hb := by
  refine DerivedArrowOver.act_nat φ₁ φ₂ (DerivedArrowOver.tr K b x₁ x₂ hb) (DerivedArrowOver.tr L a t₁ t₂ ha) hab ?_ m k hk c
  have e3 : (b ≫ p₁) ≫ t₁ = x₂ ≫ p := by rw [Category.assoc, sq₁, ← Category.assoc, hb]
  apply DerivedArrowOver.cancel (DerivedArrowOver.cart_isCartesianOfDegree t₁ L) (ef := x₂ ≫ p) (k := n) e3 (by omega)
  rw [DerivedArrowOver.comp_assoc φ₂ (DerivedArrowOver.tr L a t₁ t₂ ha) (DerivedArrowOver.cartesianArrow t₁ L) (ef := b ≫ p₁) (fg := t₂) (efg := x₂ ≫ p)
      (a := n) (b := 0) (c := n) hab ha e3 (by omega) (by omega) (by omega),
    DerivedArrowOver.tr_comp_cart_eq_cart, R₂, ← DerivedArrowOver.tr_comp_cart_eq_cart K b x₁ x₂ hb,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K b x₁ x₂ hb) (DerivedArrowOver.cartesianArrow x₁ K) φ (ef := x₂) (fg := x₁ ≫ p) (efg := x₂ ≫ p)
      (a := 0) (b := n) (c := n) hb rfl rfl (by omega) (by omega) (by omega),
    ← R₁, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K b x₁ x₂ hb) φ₁ (DerivedArrowOver.cartesianArrow t₁ L) (ef := b ≫ p₁) (fg := x₁ ≫ p)
      (efg := x₂ ≫ p) (a := n) (b := n) (c := n) rfl sq₁ e3 (by omega) (by omega) (by omega)]

theorem acyc_lim {S : SmallScheme₂} [IsQuasiCompactSeparated X] {p : X ⟶ S} {n : ℤ} {K : D Λ X} {L : D Λ S} (φ : DerivedArrowOver p n K L) (hK : Bdd K)
    (hL : Bdd L) (hφ : φ.IsPush) {J : Type} [SmallCategory J] [IsCofiltered J] (G : J ⥤ Over S) (c : Cone G)
    (hc : IsLimit c) [∀ j, IsQuasiCompactSeparated (G.obj j).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (G.map a).left]
    [∀ j, Etale (G.obj j).hom] [∀ j, IsAffineHom (G.obj j).hom]
    (φU : DerivedArrowOver (pullback.fst c.pt.hom p) n ((derivedEtalePullback Λ (pullback.snd c.pt.hom p)).obj K) ((derivedEtalePullback Λ c.pt.hom).obj L))
    (hU : φU.comp (DerivedArrowOver.cartesianArrow c.pt.hom L) (pullback.snd c.pt.hom p ≫ p) n pullback.condition =
      (DerivedArrowOver.cartesianArrow (pullback.snd c.pt.hom p) K).comp φ (pullback.snd c.pt.hom p ≫ p) n) : φU.Acyc := by
  have lev : ∀ j, ∃ φj : DerivedArrowOver (pullback.fst (G.obj j).hom p) n ((derivedEtalePullback Λ (pullback.snd (G.obj j).hom p)).obj K)
      ((derivedEtalePullback Λ (G.obj j).hom).obj L), φj.comp (DerivedArrowOver.cartesianArrow (G.obj j).hom L) (pullback.snd (G.obj j).hom p ≫ p) n
        pullback.condition = (DerivedArrowOver.cartesianArrow (pullback.snd (G.obj j).hom p) K).comp φ (pullback.snd (G.obj j).hom p ≫ p) n
        ∧ φj.Acyc := by
    intro j
    obtain ⟨φj, hj⟩ := exists_isBC (IsPullback.of_hasPullback (G.obj j).hom p).flip φ
      (DerivedArrowOver.cartesianArrow (pullback.snd (G.obj j).hom p) K) (DerivedArrowOver.cartesianArrow (G.obj j).hom L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact ⟨φj, hj.w, DerivedArrowOver.IsPush.acyc (baseChangeAlong_etale p (G.obj j).hom φj φ _ _ hj hK hφ)⟩
  choose Φ hΦ hA using lev
  let GX := G ⋙ Over.pullback p
  have hcX : IsLimit ((Over.pullback p).mapCone c) := isLimitOfPreserves (Over.pullback p) hc
  haveI : ∀ j, IsQuasiCompactSeparated (GX.obj j).left := fun j => isQuasiCompactSeparated_of_isAffineHom (pullback.snd (G.obj j).hom p)
  haveI : ∀ {i j} (a : i ⟶ j), IsAffineHom (GX.map a).left := fun {i j} a => by
    have e := Over.w (GX.map a)
    haveI : IsAffineHom ((GX.map a).left ≫ (GX.obj j).hom) := by
      rw [e]; exact (inferInstance : IsAffineHom (pullback.snd (G.obj i).hom p))
    haveI : IsSeparated (GX.obj j).hom := (inferInstance : IsSeparated (pullback.snd (G.obj j).hom p))
    exact IsAffineHom.of_comp _ (GX.obj j).hom
  intro m k hk
  have natU : ∀ j (y : PullbackHypercohomologyAlong L (G.obj j).hom m), φU.act (y.res (c.π.app j).left c.pt.hom (Over.w _)) k =
      PullbackHypercohomologyAlong.res ((Φ j).act y k) ((Over.pullback p).map (c.π.app j)).left (pullback.snd c.pt.hom p) (Over.w _) :=
    fun j y => res_nat φ pullback.condition pullback.condition (Φ j) φU (hΦ j) hU (c.π.app j).left
      ((Over.pullback p).map (c.π.app j)).left (Over.w _) (Over.w ((Over.pullback p).map (c.π.app j)))
      (pullback.lift_fst _ _ _).symm m k hk y
  have natT : ∀ {i j} (f : i ⟶ j) (y : PullbackHypercohomologyAlong L (G.obj j).hom m),
      (Φ i).act (y.res (G.map f).left (G.obj i).hom (Over.w _)) k =
        PullbackHypercohomologyAlong.res ((Φ j).act y k) (GX.map f).left (pullback.snd (G.obj i).hom p) (Over.w (GX.map f)) :=
    fun f y => res_nat φ pullback.condition pullback.condition (Φ _) (Φ _) (hΦ _) (hΦ _) (G.map f).left
      (GX.map f).left (Over.w _) (Over.w (GX.map f)) (pullback.lift_fst _ _ _).symm m k hk y
  constructor
  · refine (injective_iff_map_eq_zero (DerivedArrowOver.actLinearMap φU m k hk)).2 fun c₀ hc₀ => ?_
    change φU.act c₀ k = 0 at hc₀
    obtain ⟨j, y, rfl⟩ := lim_surj G c hc L hL m c₀
    have h1 : PullbackHypercohomologyAlong.res ((Φ j).act y k) ((Over.pullback p).map (c.π.app j)).left (pullback.snd c.pt.hom p) (Over.w _) = 0 := by
      rw [← natU]; exact hc₀
    obtain ⟨i, f, h2⟩ := lim_inj GX _ hcX K hK k j ((Φ j).act y k) h1
    have h3 : y.res (G.map f).left (G.obj i).hom (Over.w _) = 0 := by
      apply (hA i m k hk).1
      change (Φ i).act _ k = (Φ i).act 0 k
      rw [natT f y, DerivedArrowOver.act_zero]; exact h2
    have e : (c.π.app j).left = (c.π.app i).left ≫ (G.map f).left := by
      rw [← Over.comp_left, c.w f]
    change PullbackHypercohomologyAlong.res (K := L) (a := (G.obj j).hom) (n := m) y (c.π.app j).left c.pt.hom (Over.w _) = 0
    rw [PullbackHypercohomologyAlong.res_congr y _ e, ← PullbackHypercohomologyAlong.res_res y (G.map f).left (G.obj i).hom (c.π.app i).left c.pt.hom (Over.w _)
      (Over.w _), h3, PullbackHypercohomologyAlong.res_zero]
  · intro d
    obtain ⟨j, e, rfl⟩ := lim_surj GX _ hcX K hK k d
    obtain ⟨y, rfl⟩ := (hA j m k hk).2 e
    exact ⟨PullbackHypercohomologyAlong.res (K := L) (a := (G.obj j).hom) (n := m) y (c.π.app j).left c.pt.hom (Over.w _), natU j y⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem affHom_of_affine4b {W V : SmallScheme₂} (w : W ⟶ V) [IsAffine W] [IsQuasiCompactSeparated V] : IsAffineHom w := by
  haveI : IsAffineHom (w ≫ terminal.from V) := by rw [terminal.comp_from]; infer_instance
  exact IsAffineHom.of_comp w (terminal.from V)
theorem etale_pullback_snd {A B C : SmallScheme₂} (f : A ⟶ C) (g : B ⟶ C) (h : Etale f) : Etale (pullback.snd f g) := inferInstance
theorem etale_comp_comp {A B C S : SmallScheme₂} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ S) (ha : Etale a) (hb : Etale b)
    (hc : Etale c) : Etale (a ≫ b ≫ c) := inferInstance
theorem isAffineHom_comp_comp {A B C S : SmallScheme₂} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ S) (ha : IsAffineHom a)
    (hb : IsAffineHom b) (hc : IsAffineHom c) : IsAffineHom (a ≫ b ≫ c) := inferInstance
theorem isAffineHom_pullback_snd {A B C : SmallScheme₂} (f : A ⟶ C) (g : B ⟶ C) (h : IsAffineHom f) : IsAffineHom (pullback.snd f g) :=
  inferInstance
theorem over_isQuasiCompactSeparated_left {S : SmallScheme₂} [IsQuasiCompactSeparated S] (A : Over S) (h : IsAffineHom A.hom) : IsQuasiCompactSeparated A.left := isQuasiCompactSeparated_of_isAffineHom A.hom
theorem over_isAffineHom_left {S : SmallScheme₂} [IsQuasiCompactSeparated S] {A B : Over S} (a : A ⟶ B) (hA : IsAffineHom A.hom) (hB : IsAffineHom B.hom) :
    IsAffineHom a.left := by
  haveI : IsAffineHom (a.left ≫ B.hom) := by rw [Over.w]; exact hA
  exact IsAffineHom.of_comp a.left B.hom
theorem over_etale_left {S : SmallScheme₂} {A B : Over S} (a : A ⟶ B) (hA : Etale A.hom) (hB : Etale B.hom) : Etale a.left := by
  haveI : Etale (a.left ≫ B.hom) := by rw [Over.w]; exact hA
  exact Etale.of_comp a.left B.hom

theorem acyc_desc {S : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated S] {p : X ⟶ S} {n : ℤ} {K : D Λ X} {L : D Λ S} (φ : DerivedArrowOver p n K L)
    (hK : Bdd K) (hφ : φ.IsPush) {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over S) (c : Cone F)
    (hc : IsLimit c) (hF : ∀ i, Etale (F.obj i).hom ∧ IsAffineHom (F.obj i).hom)
    {i : I} {W' : SmallScheme₂} (w' : W' ⟶ (F.obj i).left) [Etale w'] [IsAffine W']
    (φU : DerivedArrowOver (pullback.fst (pullback.fst (c.π.app i).left w' ≫ c.pt.hom) p) n
      ((derivedEtalePullback Λ (pullback.snd (pullback.fst (c.π.app i).left w' ≫ c.pt.hom) p)).obj K)
      ((derivedEtalePullback Λ (pullback.fst (c.π.app i).left w' ≫ c.pt.hom)).obj L))
    (hU : φU.comp (DerivedArrowOver.cartesianArrow (pullback.fst (c.π.app i).left w' ≫ c.pt.hom) L)
      (pullback.snd (pullback.fst (c.π.app i).left w' ≫ c.pt.hom) p ≫ p) n pullback.condition =
      (DerivedArrowOver.cartesianArrow (pullback.snd (pullback.fst (c.π.app i).left w' ≫ c.pt.hom) p) K).comp φ
        (pullback.snd (pullback.fst (c.π.app i).left w' ≫ c.pt.hom) p ≫ p) n) : φU.Acyc := by
  haveI hQ : ∀ j, IsQuasiCompactSeparated ((F ⋙ Over.forget S).obj j) := fun j => over_isQuasiCompactSeparated_left (F.obj j) (hF j).2
  haveI hA : ∀ {j k} (a : j ⟶ k), IsAffineHom ((F ⋙ Over.forget S).map a) := fun a =>
    over_isAffineHom_left (F.map a) (hF _).2 (hF _).2
  have hE : ∀ {j k} (a : j ⟶ k), Etale ((F ⋙ Over.forget S).map a) := fun a =>
    over_etale_left (F.map a) (hF _).1 (hF _).1
  haveI : IsQuasiCompactSeparated W' := ⟨inferInstance, inferInstance⟩
  haveI := hQ i
  haveI : IsAffineHom w' := affHom_of_affine4b (V := (F ⋙ Over.forget S).obj i) w'
  let c' := (Over.forget S).mapCone c
  have hc' : IsLimit c' := isLimit_forget F c hc
  let s : baseChangeDiagram (F ⋙ Over.forget S) w' ⟶ (Functor.const (Over i)).obj S :=
    { app := fun j => pullback.snd ((F ⋙ Over.forget S).map j.hom) w' ≫ w' ≫ (F.obj i).hom
      naturality := fun j k a => (pullback.lift_snd_assoc _ _ _ _).trans (Category.comp_id _).symm }
  have hp : ∀ j, (baseChangeCone (F ⋙ Over.forget S) c' w').π.app j ≫ s.app j =
      pullback.fst (c.π.app i).left w' ≫ c.pt.hom := fun j => by
    have e : (c.π.app i).left ≫ (F.obj i).hom = c.pt.hom := Over.w (c.π.app i)
    have e2 := pullback.condition_assoc (f := (c.π.app i).left) (g := w') (F.obj i).hom
    rw [← e, e2]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (by simp only [Category.comp_id]; rfl)
  haveI : Nonempty (Over i) := ⟨Over.mk (𝟙 i)⟩
  let G := Over.lift (baseChangeDiagram (F ⋙ Over.forget S) w') s
  have hG := Over.isLimitLiftCone (baseChangeDiagram (F ⋙ Over.forget S) w') s (baseChangeCone (F ⋙ Over.forget S) c' w') _ hp
    (baseChangeConeIsLimit (F ⋙ Over.forget S) c' hc' w')
  haveI : ∀ j, IsQuasiCompactSeparated (G.obj j).left := fun j => qsBaseChangeDiagramObj (F ⋙ Over.forget S) w' j
  haveI : ∀ {j k} (a : j ⟶ k), IsAffineHom (G.map a).left := fun a => baseChangeDiagram_aff (F ⋙ Over.forget S) w' a
  haveI : ∀ j, Etale (G.obj j).hom := fun j =>
    etale_comp_comp _ _ _ (etale_pullback_snd _ _ (hE j.hom)) inferInstance (hF i).1
  haveI : ∀ j, IsAffineHom (G.obj j).hom := fun j =>
    isAffineHom_comp_comp _ _ _ (isAffineHom_pullback_snd _ _ (hA j.hom)) inferInstance (hF i).2
  exact acyc_lim φ hK (hφ.bdd hK) hφ G _ hG φU hU
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem etale_pullback_fst {A B C : SmallScheme₂} (f : A ⟶ C) (g : B ⟶ C) (h : Etale g) : Etale (pullback.fst f g) := inferInstance

theorem subsingleton_HP_of_iso {K : D Λ X} {T T' : SmallScheme₂} (e : T' ≅ T) (a : T ⟶ X) (a' : T' ⟶ X) (h : e.hom ≫ a = a') (n : ℤ)
    (H : Subsingleton (PullbackHypercohomologyAlong K a n)) : Subsingleton (PullbackHypercohomologyAlong K a' n) := by
  have h' : e.inv ≫ a' = a := by rw [← h, e.inv_hom_id_assoc]
  have key : ∀ x : PullbackHypercohomologyAlong K a' n, x = (x.res e.inv a h').res e.hom a' h := fun x => by
    rw [PullbackHypercohomologyAlong.res_res, PullbackHypercohomologyAlong.res_congr _ _ e.hom_inv_id, PullbackHypercohomologyAlong.res_id]
  exact ⟨fun x y => by rw [key x, key y, Subsingleton.elim (x.res e.inv a h') (y.res e.inv a h')]⟩

theorem van_desc {S S' X' : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated S] {p : X ⟶ S} {g : S' ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X}
    {n : ℤ} {K : D Λ X} {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'} {φ' : DerivedArrowOver p' n K' L'} {φ : DerivedArrowOver p n K L}
    {ψ : DerivedArrowOver g' 0 K' K} {χ : DerivedArrowOver g 0 L' L} (hBC : IsBC φ' φ ψ χ) (hK : Bdd K) (hφ : φ.IsPush)
    {L₀ C : D Λ S'} (T : Tri L' L₀ C) (φ₀ : DerivedArrowOver p' n K' L₀) (hφ₀ : φ₀.IsPush) (h0 : φ₀.comp T.a p' n = φ')
    {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over S)
    (π : (Functor.const I).obj (Over.mk g) ⟶ F) (hlim : IsLimit (Cone.mk _ π))
    (hF : ∀ i, Etale (F.obj i).hom ∧ IsAffineHom (F.obj i).hom)
    {i : I} {W' : SmallScheme₂} (w' : W' ⟶ (F.obj i).left) [Etale w'] [IsAffine W'] (m : ℤ) :
    Subsingleton (PullbackHypercohomologyAlong C (pullback.fst (π.app i).left w') m) := by
  have hK' : Bdd K' := hBC.c₁.bdd hK
  let u₀ := pullback.fst (π.app i).left w'
  let tU := u₀ ≫ g
  let xU := pullback.snd tU p
  let pU := pullback.fst tU p
  let xX : pullback tU p ⟶ X' := hBC.sq.lift xU (pU ≫ u₀) (by rw [Category.assoc]; exact pullback.condition.symm)
  have hf : xX ≫ g' = xU := hBC.sq.lift_fst _ _ _
  have hs : xX ≫ p' = pU ≫ u₀ := hBC.sq.lift_snd _ _ _
  have sqU : IsPullback xX pU p' u₀ := by
    refine IsPullback.of_right ?_ hs hBC.sq
    rw [hf]; exact (IsPullback.of_hasPullback tU p).flip
  obtain ⟨ψU, hψU⟩ := (hBC.c₁.bij xX xU hf 0 0 (by omega) ((derivedEtalePullback Λ xU).obj K)).2 (DerivedArrowOver.cartesianArrow xU K)
  beta_reduce at hψU
  have cψU : ψU.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := xU) (k := 0) hf (by omega) (by rw [hψU]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _) hBC.c₁
  obtain ⟨φU, hU⟩ := exists_isBC sqU φ' ψU (DerivedArrowOver.cartesianArrow u₀ L') cψU (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨φ₀U, h₀U⟩ := exists_isBC sqU φ₀ ψU (DerivedArrowOver.cartesianArrow u₀ L₀) cψU (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have a2 : φ₀U.Acyc := DerivedArrowOver.IsPush.acyc (baseChangeAlong_etale p' u₀ φ₀U φ₀ ψU _ h₀U hK' hφ₀)
  obtain ⟨γ, hγ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree tU L).bij (𝟙 _) tU (by simp) 0 0 (by omega) ((derivedEtalePullback Λ u₀).obj L')).2
    ((DerivedArrowOver.cartesianArrow u₀ L').comp χ tU 0 rfl)
  beta_reduce at hγ
  have cγ : γ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := tU) (k := 0) (by simp) (by omega)
    (by rw [hγ]; exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hBC.c₂ _ _) (DerivedArrowOver.cart_isCartesianOfDegree tU L)
  have e3 : (xX ≫ p') ≫ g = xU ≫ p := by rw [Category.assoc, ← hBC.sq.w, ← Category.assoc, hf]
  have hω : (φU.comp γ pU n).comp (DerivedArrowOver.cartesianArrow tU L) (xU ≫ p) n pullback.condition =
      (DerivedArrowOver.cartesianArrow xU K).comp φ (xU ≫ p) n := by
    rw [DerivedArrowOver.comp_assoc φU γ (DerivedArrowOver.cartesianArrow tU L) (ef := pU) (fg := tU) (efg := xU ≫ p) (a := n) (b := 0) (c := n)
        (by simp) (by simp) pullback.condition (by omega) (by omega) (by omega), hγ,
      ← DerivedArrowOver.comp_assoc φU (DerivedArrowOver.cartesianArrow u₀ L') χ (ef := xX ≫ p') (fg := tU) (efg := xU ≫ p) (a := n) (b := 0) (c := n)
        hs.symm rfl e3 (by omega) (by omega) (by omega), hU.w,
      DerivedArrowOver.comp_assoc ψU φ' χ (ef := xX ≫ p') (fg := g' ≫ p) (efg := xU ≫ p) (a := n) (b := n) (c := n)
        rfl hBC.sq.w.symm e3 (by omega) (by omega) (by omega), hBC.w,
      ← DerivedArrowOver.comp_assoc ψU ψ φ (ef := xU) (fg := g' ≫ p) (efg := xU ≫ p) (a := 0) (b := n) (c := n)
        hf rfl rfl (by omega) (by omega) (by omega), hψU]
  have aω : (φU.comp γ pU n).Acyc := acyc_desc φ hK hφ F (Cone.mk _ π) hlim hF w' _ hω
  have a1 : φU.Acyc := DerivedArrowOver.Acyc.of_comp_right (by simp) (by omega) aω
    (DerivedArrowOver.IsPush.acyc ((DerivedArrowOver.isPush_iff_isCartesianOfDegree γ).2 cγ))
  exact subsingleton_HP_cone_of_acyc T φ' φ₀ h0 u₀ xX pU hs.symm ψU φU φ₀U hU.w h₀U.w a1 a2 m

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem bcAlong_of_isProEt {S S' : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated S] (p : X ⟶ S) (g : S' ⟶ S) (hg : IsProEt g) : BCAlong Λ p g := by
  intro X' p' g' n K L K' L' φ' φ ψ χ hBC hK hφ
  obtain ⟨I, _, _, F, π, ⟨hlim⟩, hF⟩ := hg
  have hL : Bdd L := hφ.bdd hK
  have hK' : Bdd K' := hBC.c₁.bdd hK
  have hL' : Bdd L' := hBC.c₂.bdd hL
  obtain ⟨L₀, C, T, φ₀, hφ₀, h0, hC, hz⟩ := push_cone φ' hK' hL'
  apply hz
  haveI hQ : ∀ j, IsQuasiCompactSeparated ((F ⋙ Over.forget S).obj j) := fun j => over_isQuasiCompactSeparated_left (F.obj j) (hF j).2
  haveI hA : ∀ {j k} (a : j ⟶ k), IsAffineHom ((F ⋙ Over.forget S).map a) := fun a =>
    over_isAffineHom_left (F.map a) (hF _).2 (hF _).2
  have hc' : IsLimit ((Over.forget S).mapCone (Cone.mk _ π)) := isLimit_forget F _ hlim
  refine zero_of_nbhd C hC (fun {U} u => ∃ (i : I) (W' : SmallScheme₂) (w' : W' ⟶ (F.obj i).left) (_ : Etale w')
      (_ : IsAffine W') (e : U ≅ pullback (π.app i).left w'), e.hom ≫ pullback.fst _ _ = u) ?_ ?_
  · intro V v hv x
    haveI : Etale (v : V ⟶ ((Over.forget S).mapCone (Cone.mk _ π)).pt) := hv
    obtain ⟨i, W', w', hw, hW, b, -, hb, hx⟩ := @desc_nbhd I _ _ (F ⋙ Over.forget S) _ hc' hQ (fun a => hA a) V v hv x
    exact ⟨_, _, etale_pullback_fst _ _ hw, b, ⟨i, W', w', hw, hW, Iso.refl _, Category.id_comp _⟩, hb, hx⟩
  · rintro U u _ ⟨i, W', w', hw, hW, e, he⟩ m
    exact subsingleton_HP_of_iso e (pullback.fst (π.app i).left w') u he m
      (van_desc hBC hK hφ T φ₀ hφ₀ h0 F π hlim hF w' m)
end EtaleCohomologyTheory
end
end
