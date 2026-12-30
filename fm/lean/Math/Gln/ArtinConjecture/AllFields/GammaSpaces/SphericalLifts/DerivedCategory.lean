import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.Defs
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
set_option backward.isDefEq.respectTransparency false

namespace SphericalLifts
variable {R : Type} [CommRing R]

theorem sc_quasiIso_iff {S T : ShortComplex (ModuleCat.{0} R)} (φ : S ⟶ T) : ShortComplex.QuasiIso φ ↔
    (∀ x y, S.g x = 0 → T.f y = φ.τ₂ x → ∃ z, S.f z = x) ∧ ∀ y, T.g y = 0 → ∃ x z, S.g x = 0 ∧ φ.τ₂ x = y + T.f z := by
  let c (S : ShortComplex (ModuleCat.{0} R)) (x) (h : S.g x = 0) : S.moduleCatLeftHomologyData.H := S.moduleCatLeftHomologyData.π ⟨x, h⟩
  have sur (S y) : ∃ x h, c S x h = y := by obtain ⟨x, h⟩ := y; exact ⟨x, h, rfl⟩
  have eq (S x h y k) : c S x h = c S y k ↔ ∃ z, S.f z = x - y :=
    (Submodule.Quotient.eq _).trans (exists_congr fun _ => Subtype.ext_iff)
  have zero (S x h) : c S x h = 0 ↔ ∃ z, S.f z = x := (eq S x h 0 (map_zero _)).trans (by rw [sub_zero])
  have cyc {x} (h : S.g x = 0) : T.g (φ.τ₂ x) = 0 := by rw [← ModuleCat.comp_apply, φ.comm₂₃, ModuleCat.comp_apply, h, map_zero]
  have nat (x h) : ShortComplex.leftHomologyMap' φ _ _ (c S x h) = c T _ (cyc h) := by
    let x' : S.moduleCatLeftHomologyData.K := ⟨x, h⟩
    have a := ConcreteCategory.congr_hom (ShortComplex.leftHomologyπ_naturality' φ S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData) x'
    have b := ConcreteCategory.congr_hom (ShortComplex.cyclesMap'_i φ S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData) x'
    exact a.trans (congrArg T.moduleCatLeftHomologyData.π (Subtype.ext b))
  clear_value c
  rw [ShortComplex.quasiIso_iff_isIso_leftHomologyMap' φ S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData,
    ConcreteCategory.isIso_iff_bijective, Function.Bijective, injective_iff_map_eq_zero]
  refine and_congr ⟨fun h x y a b => (zero S x a).1 (h _ ((nat x a).trans ((zero _ _ _).2 ⟨y, b⟩))), fun h x b => ?_⟩
    ⟨fun h y a => ?_, fun h y => ?_⟩
  · obtain ⟨x, a, rfl⟩ := sur _ x
    obtain ⟨y, b⟩ := (zero _ _ _).1 ((nat x a).symm.trans b)
    exact (zero _ _ _).2 (h x y a b)
  · obtain ⟨x, b⟩ := h (c T y a)
    obtain ⟨x, k, rfl⟩ := sur _ x
    obtain ⟨z, b⟩ := (eq _ _ _ _ _).1 ((nat x k).symm.trans b)
    exact ⟨x, z, k, by rw [b, add_sub_cancel]⟩
  · obtain ⟨y, a, rfl⟩ := sur _ y
    obtain ⟨x, z, k, b⟩ := h y a
    exact ⟨c S x k, (nat x k).trans ((eq _ _ _ _ _).2 ⟨z, by rw [b, add_sub_cancel_left]⟩)⟩

theorem quasiIsoAt_iff {ι : Type} {c : ComplexShape ι} {S T : HomologicalComplex (ModuleCat.{0} R) c} (φ : S ⟶ T) (i j k)
    (hi : c.prev j = i) (hk : c.next j = k) : QuasiIsoAt φ j ↔ (∀ x y, S.d j k x = 0 → T.d i j y = φ.f j x → ∃ z, S.d i j z = x) ∧
      ∀ y, T.d j k y = 0 → ∃ x z, S.d j k x = 0 ∧ φ.f j x = y + T.d i j z :=
  (quasiIsoAt_iff' φ i j k hi hk).trans (sc_quasiIso_iff _)

variable {M N : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N] (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R N)

theorem of_parts {P : M → Prop} (x : M) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y)) (H : ∀ n, P (h.part n x)) : P x := by
  have : ∀ᶠ s : Finset ℤ in .atTop, ∑ n ∈ s, h.part n x = x := by
    refine h.induct (p := fun x => ∀ᶠ s : Finset ℤ in .atTop, ∑ n ∈ s, h.part n x = x) (fun n x m => ?_) (fun x y a b => ?_) x
    · filter_upwards [Filter.eventually_ge_atTop {n}] with s hs
      simp [h.part_apply _ m, Finset.singleton_subset_iff.1 hs]
    · filter_upwards [a, b] with s a b
      simp [Finset.sum_add_distrib, a, b]
  obtain ⟨s, e⟩ := this.exists
  exact e ▸ Finset.sum_induction _ P add zero fun n _ => H n

def pr (n : ℤ) : M →ₗ[R] h.piece n := (h.part n).codRestrict _ (h.part_mem n)

def dd (a b : ℤ) : h.piece (-a) →ₗ[R] h.piece (-b) := pr h _ ∘ₗ { d (M := M) with map_smul' := h.d_smul } ∘ₗ Submodule.subtype _

theorem gradedDifferential_val {a b : ℤ} (e : a + 1 = b) (x) : (dd h a b x).1 = d x.1 := (h.part_apply _ (h.d_mem x.2)).trans (if_pos (by omega))

abbrev co : CochainComplex (ModuleCat.{0} R) ℤ where
  X n := .of R (h.piece (-n))
  d a b := ModuleCat.ofHom (dd h a b)
  shape a b (e : ¬a + 1 = b) := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ((h.part_apply _ (h.d_mem x.2)).trans (if_neg (by omega)))
  d_comp_d' a b c e e' := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <|
    show (dd h b c (dd h a b x)).1 = 0 by rw [gradedDifferential_val h e', gradedDifferential_val h e, h.dd]

def coMap {f : M →ₗ[R] N} (hf : IsHom 0 f) : co h ⟶ co k where
  f n := ModuleCat.ofHom (f.restrict fun x m => by have := hf.deg m; rwa [add_zero] at this)
  comm' a b e := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <|
    (gradedDifferential_val k e _).trans ((hf.comm x.1).trans (congrArg f (gradedDifferential_val h e x).symm))

theorem quasiIso_coMap {f : M →ₗ[R] N} (hf : IsHom 0 f) : QuasiIso (coMap h k hf) ↔ IsQuasiIsomorphism f := by
  have fp (n x) : f (h.part n x) = k.part n (f x) := by rw [hf.deg.map_part h k, add_zero]
  have key (n : ℤ) : QuasiIsoAt (coMap h k hf) n ↔
      (∀ (x : h.piece (-n)) (y : k.piece (-n + 1)), d x.1 = 0 → d y.1 = f x → ∃ z : h.piece (-n + 1), d z.1 = x) ∧
      ∀ y : k.piece (-n), d y.1 = 0 → ∃ (x : h.piece (-n)) (z : k.piece (-n + 1)), d x.1 = 0 ∧ f x = y + d z.1 := by
    rw [quasiIsoAt_iff _ (n - 1) n (n + 1) (by simp) (by simp), show -n + 1 = -(n - 1) by ring]
    simp only [Subtype.ext_iff, ModuleCat.hom_ofHom, Submodule.coe_add, gradedDifferential_val _ rfl, gradedDifferential_val _ (sub_add_cancel n 1)]
    rfl
  rw [quasiIso_iff]
  refine ⟨fun H => ?_, fun H n => (key n).2 ⟨fun x y a b => ?_, fun y a => ?_⟩⟩
  · refine ⟨fun x y a b => of_parts h (P := fun x => ∃ z, d z = x) x ⟨0, by simp⟩ ?_ fun n => ?_,
      fun y a => of_parts k (P := fun y => ∃ x z, d x = 0 ∧ f x = y + d z) y ⟨0, 0, by simp⟩ ?_ fun n => ?_⟩
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨_, map_add _ _ _⟩
    · obtain ⟨n, rfl⟩ := neg_surjective n
      obtain ⟨z, e⟩ := ((key n).1 (H n)).1 ⟨_, h.part_mem _ x⟩ ⟨_, k.part_mem _ y⟩ (by simp [h.d_part, a]) (by simp [k.d_part, b, fp])
      exact ⟨z, e⟩
    · rintro _ _ ⟨x, z, a, b⟩ ⟨x', z', a', b'⟩
      exact ⟨x + x', z + z', by simp [a, a'], by simp only [map_add, b, b']; abel⟩
    · obtain ⟨n, rfl⟩ := neg_surjective n
      obtain ⟨x, z, e⟩ := ((key n).1 (H n)).2 ⟨_, k.part_mem _ y⟩ (by simp [k.d_part, a])
      exact ⟨x, z, e⟩
  · obtain ⟨z, m, e⟩ := h.exists_homog x.2 (H.inj _ _ a b)
    exact ⟨⟨z, m⟩, e⟩
  · obtain ⟨x, z, a, b⟩ := H.surj _ a
    exact ⟨⟨_, h.part_mem _ x⟩, ⟨_, k.part_mem _ z⟩, by simp [h.d_part, a], by simp [k.d_part, fp, b, k.part_self y.2]⟩

end SphericalLifts

variable {p : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J]

section
variable {X Y Z : Cx p I} {e e' n : ℤ} {f : ∀ i, X.M i → Y.M i} {g : ∀ i, Y.M i → Z.M i}

def SphericalLifts.lm (h : IsNat (𝟭 I) X Y e f) (i) : X.M i →ₗ[ZMod p] Y.M i := (AddMonoidHom.mk' (f i) (h.add i)).toZModLinearMap p

theorem SphericalLifts.isHom (h : IsMap (𝟭 I) X Y e f) (i) : IsHom e (lm h.1 i) := ⟨h.deg i, h.comm i⟩

theorem SphericalLifts.nat_comp (h : IsNat (𝟭 I) X Y e f) (k : IsNat (𝟭 I) Y Z e' g) (s : e + e' = n := by omega) :
    IsNat (𝟭 I) X Z n fun i x => g i (f i x) :=
  ⟨fun i x y => (congrArg _ (h.add i x y)).trans (k.add _ _ _), fun i => s ▸ (k.deg _).comp (h.deg i),
    fun φ x => (congrArg _ (h.nat φ x)).trans (k.nat _ _)⟩

theorem SphericalLifts.isMap_comp (h : IsMap (𝟭 I) X Y e f) (k : IsMap (𝟭 I) Y Z e' g) (s : e + e' = n := by omega) :
    IsMap (𝟭 I) X Z n fun i x => g i (f i x) := ⟨nat_comp h.1 k.1 s, fun i x => (k.comm _ _).trans (congrArg _ (h.comm i x))⟩

theorem SphericalLifts.quasiIso_comp_of_isMap (h : IsMap (𝟭 I) X Y e f) (k : IsMap (𝟭 I) Y Z e' g) (a : ∀ i, IsQuasiIsomorphism (f i)) (b : ∀ i, IsQuasiIsomorphism (g i)) (i) :
    IsQuasiIsomorphism fun x => g i (f i x) := IsQuasiIsomorphism.comp (f := lm h.1 i) (g := lm k.1 i) (b i) (a i) (isHom k i) (isHom h i)

theorem IsDiagramQuasiIso.comp (h : IsDiagramQuasiIso X Y f) (k : IsDiagramQuasiIso Y Z g) : IsDiagramQuasiIso X Z fun i x => g i (f i x) :=
  ⟨SphericalLifts.isMap_comp h.1 k.1, SphericalLifts.quasiIso_comp_of_isMap h.1 k.1 h.2 k.2⟩
end

@[ext] structure ComplexHom (X Y : Cx p I) where
  fn : ∀ i, X.M i → Y.M i
  isMap : IsMap (𝟭 I) X Y 0 fn

scoped instance complexCategory : Category (Cx p I) where
  Hom := ComplexHom
  id X := ⟨fun _ x => x, (IsDiagramQuasiIso.id X).1⟩
  comp f g := ⟨fun i x => g.fn i (f.fn i x), SphericalLifts.isMap_comp f.2 g.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev complexHomMk {X Y : Cx p I} {f : ∀ i, X.M i → Y.M i} (h : IsMap (𝟭 I) X Y 0 f) : X ⟶ Y := ⟨f, h⟩

theorem complexHomMk_ext {X Y : Cx p I} {f g : X ⟶ Y} (h : ∀ i x, f.fn i x = g.fn i x) : f = g := ComplexHom.ext (funext₂ h)

def SphericalLifts.coObj (X : Cx p I) : I ⥤ CochainComplex (ModuleCat.{0} (ZMod p)) ℤ where
  obj i := co (X.isDG i)
  map φ := coMap _ _ (f := (X.map φ).toZModLinearMap p) (X.isHom φ)
  map_id i := HomologicalComplex.hom_ext _ _ fun _ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (X.map_id i x.1)
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ fun _ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (X.map_comp φ ψ x.1)

section
variable (p I)
def cochain : Cx p I ⥤ CochainComplex (I ⥤ ModuleCat.{0} (ZMod p)) ℤ where
  obj X := (pack _ I _).obj (SphericalLifts.coObj X)
  map f := (pack _ I _).map
    { app i := SphericalLifts.coMap _ _ (SphericalLifts.isHom f.2 i)
      naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun _ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (f.2.nat φ x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

def cxD : Cx p I ⥤ D (ZMod p) I := cochain p I ⋙ DerivedCategory.Q

abbrev complexOfFunctor : (I ⥤ ChainComplex (ModuleCat.{0} (ZMod p)) ℕ) ⥤ Cx p I where
  obj := totalComplexDiagram
  map f := complexHomMk (isMap_tot_map f)
  map_id _ := complexHomMk_ext fun _ x => Tot.map_id x
  map_comp f g := complexHomMk_ext fun i x => Tot.map_comp (f.app i) (g.app i) x

variable {I}
abbrev comapF (u : I ⥤ J) : Cx p J ⥤ Cx p I where
  obj X := X.comap u
  map f := ⟨fun i => f.fn (u.obj i), ⟨fun _ => f.2.add _, fun _ => f.2.deg _, fun φ => f.2.nat (u.map φ)⟩, fun _ => f.2.comm _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isMap_chainsFn {A B : I ⥤ GSp} (φ : A ⟶ B) : IsMap (𝟭 I) (stableChainComplex p A) (stableChainComplex p B) 0 (chFn p φ) := isMap_tot_map (Functor.whiskerRight φ _)
theorem isMap_linFn {A B : I ⥤ GSp} (φ : A ⟶ B) : IsMap (𝟭 I) (underivedChainComplex p A) (underivedChainComplex p B) 0 (linFn p φ) := isMap_tot_map (Functor.whiskerRight φ _)
theorem isMap_toLinFn (A : I ⥤ GSp) : IsMap (𝟭 I) (stableChainComplex p A) (underivedChainComplex p A) 0 (toLinFn p A) :=
  isMap_tot_map (Functor.whiskerLeft A (Functor.whiskerRight (resolvedToUnderivedChains (ZMod p)) (alternatingFaceMapComplex _)))

abbrev stableChainHom {A B : I ⥤ GSp} (φ : A ⟶ B) : stableChainComplex p A ⟶ stableChainComplex p B := complexHomMk (isMap_chainsFn p φ)
end

theorem isIso_complexToDerived_map_iff {X Y : Cx p I} (f : X ⟶ Y) : IsIso ((cxD p I).map f) ↔ ∀ i, IsQuasiIsomorphism (f.fn i) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ ((cochain p I).map f)).trans <| (HomologicalComplex.quasiIso_iff_evaluation ((cochain p I).map f)).trans <|
    forall_congr' fun i => SphericalLifts.quasiIso_coMap (X.isDG i) (Y.isDG i) (SphericalLifts.isHom f.2 i)

def IsDiagramQuasiIso.iso {X Y : Cx p I} {f} (h : IsDiagramQuasiIso X Y f) : (cxD p I).obj X ≅ (cxD p I).obj Y :=
  @asIso _ _ _ _ _ ((isIso_complexToDerived_map_iff (complexHomMk h.1)).2 h.2)

theorem IsDiagramQuasiIso.iso_hom {X Y : Cx p I} {f} (h : IsDiagramQuasiIso X Y f) : h.iso.hom = (cxD p I).map (complexHomMk h.1) := rfl

namespace SphericalLifts
open ComplexShape
variable (C : I ⥤ ChainComplex (ModuleCat.{0} (ZMod p)) ℕ)

theorem nat_ext {F G : I ⥤ ModuleCat.{0} (ZMod p)} {f g : F ⟶ G} (h : ∀ i x, f.app i x = g.app i x) : f = g :=
  NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ (h i))

def ofPack : (pack _ I _).obj C ⟶ ((cochain p I).obj (totalComplexDiagram C)).restriction embeddingDownNat where
  f n :=
    { app i := ModuleCat.ofHom ((Tot.of (C.obj i) n).codRestrict ((Tot.isDifferentialGraded_tot (C.obj i)).piece (- -(n : ℤ))) fun x => by
        rw [neg_neg]; exact Tot.of_mem n x)
      naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Tot.map_of (C.map φ) n x).symm }
  comm' := by
    rintro _ n rfl
    exact nat_ext fun i x => Subtype.ext ((gradedDifferential_val (Tot.isDifferentialGraded_tot (C.obj i)) (a := -(n + 1 : ℕ)) (b := -n) (by omega) _).trans (Tot.d_of_succ n x))

instance : IsIso (ofPack C) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => (NatTrans.isIso_iff_isIso_app _).2 fun i =>
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y e => ?_, fun x => ?_⟩
  · exact (Tot.get_of n x).symm.trans ((congrArg (Tot.get (C.obj i) n ·.1) e).trans (Tot.get_of n y))
  · obtain ⟨x : Tot (C.obj i), m⟩ := x
    have m' : x ∈ DifferentialGrading.X (- -(n : ℤ)) := m
    rw [neg_neg] at m'
    obtain ⟨y, e⟩ := m'
    exact ⟨y, Subtype.ext e⟩

def toExtend : (cochain p I).obj (totalComplexDiagram C) ⟶ ((pack _ I _).obj C).extend embeddingDownNat :=
  embeddingDownNat.liftExtend (inv (ofPack C)) fun j h => (h.2 (j + 1) (by simp)).elim

@[reassoc] theorem ofPack_toExtend (n : ℕ) : (ofPack C).f n ≫ (toExtend C).f (embeddingDownNat.f n) =
    (((pack _ I _).obj C).extendXIso embeddingDownNat (i := n) rfl).inv := by
  rw [toExtend, Embedding.liftExtend_f _ _ _ (i := n) rfl]
  change (ofPack C).f n ≫ 𝟙 _ ≫ _ = _
  rw [Category.id_comp, ← HomologicalComplex.comp_f_assoc, IsIso.hom_inv_id, HomologicalComplex.id_f, Category.id_comp]

theorem isZero_cochain (X : Cx p I) (n : ℤ) : (∃ k, embeddingDownNat.f k = n) ∨ IsZero (((cochain p I).obj X).X n) := by
  refine (le_or_gt n 0).imp (fun h => ⟨n.natAbs, show -(n.natAbs : ℤ) = n by omega⟩) fun h => Functor.isZero _ fun i => ?_
  have z (x : (X.isDG i).piece (-n)) : x = 0 := Subtype.ext (((X.isDG i).neg (-n) (by omega)).le x.2)
  exact @ModuleCat.isZero_of_subsingleton _ _ _ (subsingleton_of_forall_eq _ z)

instance : IsIso (toExtend C) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  by_cases h : ∃ k, embeddingDownNat.f k = n
  · obtain ⟨k, rfl⟩ := h
    have : IsIso ((ofPack C).f k) := (HomologicalComplex.eval _ _ k).map_isIso (ofPack C)
    exact IsIso.of_isIso_fac_left (ofPack_toExtend C k)
  · exact ((isZero_cochain _ n).resolve_left h).isIso (HomologicalComplex.isZero_extend_X _ _ _ (not_exists.1 h)) _

variable (p I) in
def extendIso : complexOfFunctor p I ⋙ cochain p I ≅ pack _ I _ ⋙ embeddingDownNat.extendFunctor _ :=
  NatIso.ofComponents (fun C => asIso (toExtend C)) fun {C C'} f => HomologicalComplex.hom_ext _ _ fun n => by
    obtain ⟨k, rfl⟩ | h := isZero_cochain (totalComplexDiagram C) n
    swap
    · exact h.eq_of_src _ _
    have : IsIso ((ofPack C).f k) := (HomologicalComplex.eval _ _ k).map_isIso (ofPack C)
    have e : (ofPack C).f k ≫ ((complexOfFunctor p I ⋙ cochain p I).map f).f (embeddingDownNat.f k) = ((pack _ I _).map f).f k ≫ (ofPack C').f k :=
      nat_ext fun i x => Subtype.ext (Tot.map_of (f.app i) k x)
    refine (cancel_epi ((ofPack C).f k)).1 ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, asIso_hom, asIso_hom, ← Category.assoc, e, Category.assoc, ofPack_toExtend, ofPack_toExtend_assoc]
    change _ = _ ≫ (HomologicalComplex.extendMap ((pack _ I _).map f) embeddingDownNat).f _
    rw [HomologicalComplex.extendMap_f _ _ (i := k) rfl, Iso.inv_hom_id_assoc]

end SphericalLifts

variable (p I) in
def complexOfIso : complexOfFunctor p I ⋙ cxD p I ≅ complexToDerived (ZMod p) I := Functor.isoWhiskerRight (SphericalLifts.extendIso p I) DerivedCategory.Q

theorem quasiIso_tot_map_iff {C C' : I ⥤ ChainComplex (ModuleCat.{0} (ZMod p)) ℕ} (f : C ⟶ C') :
    (∀ i, IsQuasiIsomorphism (Tot.map (f.app i))) ↔ ∀ i, QuasiIso (f.app i) :=
  (isIso_complexToDerived_map_iff ((complexOfFunctor p I).map f)).symm.trans ((NatIso.isIso_map_iff (complexOfIso p I) f).trans (isIso_complexToDerived_iff _ _ f))

theorem Tot.totMap_quasiIso_iff {C C' : ChainComplex (ModuleCat.{0} (ZMod p)) ℕ} (f : C ⟶ C') : IsQuasiIsomorphism (Tot.map f) ↔ QuasiIso f :=
  have h := quasiIso_tot_map_iff ((Functor.const ℕ).map f)
  ⟨fun k => h.1 (fun _ => k) 0, fun k => h.2 (fun _ => k) 0⟩

theorem quasiIso_chFn_iff_weakEquiv {A B : I ⥤ GSp} (φ : A ⟶ B) : (∀ i, IsQuasiIsomorphism (chFn p φ i)) ↔ stableHomologyEquivalences p I φ := forall_congr' fun _ => Tot.totMap_quasiIso_iff _

variable (p) in
def chainComplexDerivedIso (A : I ⥤ GSp) : (cxD p I).obj (stableChainComplex p A) ≅ (chD (ZMod p) I).obj A := (complexOfIso p I).app (A ⋙ ch (ZMod p))

@[reassoc] theorem chainComplexDerivedIso_nat {A B : I ⥤ GSp} (φ : A ⟶ B) :
    (cxD p I).map (stableChainHom p φ) ≫ (chainComplexDerivedIso p B).hom = (chainComplexDerivedIso p A).hom ≫ (chD (ZMod p) I).map φ :=
  (complexOfIso p I).hom.naturality (Functor.whiskerRight φ (ch (ZMod p)))

namespace GammaLift
variable {X Y : Cx p I}

def iso (a : GammaLift X) : (cxD p I).obj X ≅ (chD (ZMod p) I).obj a.sp := a.quasiIso_toComplex.iso.symm ≪≫ a.quasiIso_toSpace.iso ≪≫ chainComplexDerivedIso p a.sp

def push (a : GammaLift X) {f} (h : IsDiagramQuasiIso X Y f) : GammaLift Y :=
  ⟨a.sp, a.mid, a.toSp, fun i x => f i (a.toCx i x), a.quasiIso_toSpace, a.quasiIso_toComplex.comp h⟩

def Induces (a : GammaLift X) (b : GammaLift Y) (φ : a.sp ⟶ b.sp) (f : X ⟶ Y) : Prop :=
  (cxD p I).map f ≫ b.iso.hom = a.iso.hom ≫ (chD (ZMod p) I).map φ

end GammaLift
end ArtinAllFields.GammaSpaceModel
