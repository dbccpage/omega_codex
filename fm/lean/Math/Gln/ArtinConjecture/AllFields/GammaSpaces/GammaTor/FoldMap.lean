import Gln.ArtinConjecture.AllFields.GammaSpaces.GammaTor.Defs
open CategoryTheory Limits Opposite
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cross

def wedgeSelfMap {K L : FinPt} (f : K ⟶ L) : K.wedge K ⟶ L.wedge L :=
  FinPt.hom (Sum.elim (fun k => (f.fn k).map .inl) fun k => (f.fn k).map .inr)
def fold (K : FinPt) : K.wedge K ⟶ K := FinPt.hom (Sum.elim some some)
def il (K : FinPt) : K ⟶ K.wedge K := FinPt.hom fun k => some (.inl k)
def ir (K : FinPt) : K ⟶ K.wedge K := FinPt.hom fun k => some (.inr k)

section
variable {K L : FinPt}
lemma wedge_ext {f g : K.wedge K ⟶ L} (h : il K ≫ f = il K ≫ g) (h' : ir K ≫ f = ir K ≫ g) : f = g :=
  FinPt.hom_ext (Sum.rec (fun k => congrArg (·.fn k) h) fun k => congrArg (·.fn k) h')
@[reassoc (attr := simp)] lemma il_comp_wmap (f : K ⟶ L) : il K ≫ wedgeSelfMap f = f ≫ il L :=
  FinPt.hom_ext fun k => by cases h : f.fn k <;> simp [il, wedgeSelfMap, h]
@[reassoc (attr := simp)] lemma ir_comp_wmap (f : K ⟶ L) : ir K ≫ wedgeSelfMap f = f ≫ ir L :=
  FinPt.hom_ext fun k => by cases h : f.fn k <;> simp [ir, wedgeSelfMap, h]
@[reassoc (attr := simp)] lemma il_comp_fold : il K ≫ fold K = 𝟙 K := rfl
@[reassoc (attr := simp)] lemma ir_comp_fold : ir K ≫ fold K = 𝟙 K := rfl
@[reassoc (attr := simp)] lemma wedge_inl_comp_fst : il K ≫ K.prl K = 𝟙 K := rfl
@[reassoc (attr := simp)] lemma wedge_inr_comp_snd : ir K ≫ K.prr K = 𝟙 K := rfl
@[reassoc (attr := simp)] lemma wedge_inl_comp_snd : il K ≫ K.prr K = K.null K := rfl
@[reassoc (attr := simp)] lemma wedge_inr_comp_fst : ir K ≫ K.prl K = K.null K := rfl
end

def dbl : FinPt ⥤ FinPt where
  obj K := K.wedge K
  map := wedgeSelfMap
  map_id _ := by apply wedge_ext <;> simp
  map_comp _ _ := by apply wedge_ext <;> simp

def foldNatTrans : dbl ⟶ 𝟭 _ where
  app := fold
  naturality K L f := show wedgeSelfMap f ≫ fold L = fold K ≫ f by apply wedge_ext <;> simp
def wedgeLeftProjNat : dbl ⟶ 𝟭 _ where
  app K := K.prl K
  naturality K L f := show wedgeSelfMap f ≫ L.prl L = K.prl K ≫ f by apply wedge_ext <;> simp
def wedgeRightProjNat : dbl ⟶ 𝟭 _ where
  app K := K.prr K
  naturality K L f := show wedgeSelfMap f ≫ L.prr L = K.prr K ≫ f by apply wedge_ext <;> simp

def along {C : Type*} [Category* C] (α : dbl ⟶ 𝟭 _) (X : FinPt ⥤ C) : dbl ⋙ X ⟶ X := Functor.whiskerRight α X

lemma along_comp {C : Type*} [Category* C] (α : dbl ⟶ 𝟭 _) {X Y : FinPt ⥤ C} (f : X ⟶ Y) :
    along α X ≫ f = Functor.whiskerLeft dbl f ≫ along α Y := NatTrans.ext (funext fun K => f.naturality (α.app K))

variable {R : Type} [CommRing R]

def dev (M : GammaModule R) : dbl ⋙ M ⟶ M := along foldNatTrans M - (along wedgeLeftProjNat M + along wedgeRightProjNat M)

lemma dev_naturality {M N : GammaModule R} (f : M ⟶ N) : dev M ≫ f = Functor.whiskerLeft dbl f ≫ dev N := by
  simp only [dev, Preadditive.sub_comp, Preadditive.add_comp, Preadditive.comp_sub, Preadditive.comp_add, along_comp]

lemma dev_app_map (M : GammaModule R) {K L : FinPt} (a : K ⟶ L.wedge L) (z : M.obj K) :
    (dev M).app L (M.map a z) = M.map (a ≫ fold L) z - (M.map (a ≫ L.prl L) z + M.map (a ≫ L.prr L) z) := by
  simp only [M.map_comp]; rfl

def g1 : Gam := (1 : ℕ)
instance : Unique (Gam.ι.obj g1) := inferInstanceAs (Unique (Fin 1))

def c1 (M : GammaModule R) : M.obj (Gam.ι.obj g1) →ₗ[R] (T R 0).obj M := cl M g1 ∘ₗ LinearMap.pi fun _ => .id

lemma map_c1 {M N : GammaModule R} (f : M ⟶ N) (x) : (T R 0).map f (c1 M x) = c1 N (f.app _ x) := map_cl f _ _

lemma c1_map (M : GammaModule R) {n : Gam} (f : Gam.ι.obj n ⟶ Gam.ι.obj g1) (x) :
    c1 M (M.map f x) = cl M n fun k => (f.fn k).elim 0 fun _ => x := by
  refine (cl_rel M f fun _ => x).trans (congrArg _ (funext fun k => ?_))
  rw [bimap_apply, M.map_id]; rfl

lemma c1_surjective (M : GammaModule R) : Function.Surjective (c1 M) := by
  classical
  intro x
  change x ∈ LinearMap.range (c1 M)
  induction x using cl_ind with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | of n v =>
    induction v using Pi.single_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single k x =>
      refine ⟨_, (c1_map M (FinPt.hom fun l => if l = k then some default else none) x).trans (congrArg _ (funext fun l => ?_))⟩
      simp only [FinPt.hom_fn, Pi.single_apply]
      split_ifs <;> rfl

def freeDesc {X : GammaSet₂} {M : GammaModule R} (u : ∀ K, X.obj K → M.obj K) (h : ∀ K L (f : K ⟶ L) x, u L (X.map f x) = M.map f (u K x)) :
    (freeM R).obj X ⟶ M where
  app K := ModuleCat.ofHom (freeModuleLift (u K))
  naturality K K' f := ModuleCat.hom_ext <| freeModule_hom_ext fun x => by
    change freeModuleLift (u K') (((freeM R).obj X).map f (fm R x)) = M.map f (freeModuleLift (u K) (fm R x))
    simp only [freeGammaModule_map_generator, freeModuleLift_generator, h]

def cover (M : GammaModule R) {J : Type} (L : J → FinPt) (m : ∀ j, M.obj (L j)) : (freeM R).obj (GammaSet₂.sigmaCorepresentable L) ⟶ M :=
  freeDesc (fun _ x => M.map x.2 (m x.1)) fun _ _ f x => ConcreteCategory.congr_hom (M.map_comp x.2 f) _

lemma mem_cover (M : GammaModule R) {J : Type} (L : J → FinPt) (m : ∀ j, M.obj (L j)) (j : J) {K} (f : L j ⟶ K) :
    ∃ y, (cover M L m).app K y = M.map f (m j) :=
  ⟨_, freeModuleLift_generator (R := R) (X := GammaSet₂.sigmaCorepresentable L) (K := K) (fun x => M.map x.2 (m x.1)) ⟨j, f⟩⟩

lemma shortExact_kernel {E M : GammaModule R} (g : E ⟶ M) (h : ∀ K, Function.Surjective (g.app K)) :
    (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
  have : ∀ K, Epi (g.app K) := fun K => (ModuleCat.epi_iff_surjective _).2 (h K)
  .mk' (ShortComplex.exact_kernel g) (inferInstanceAs (Mono (kernel.ι g))) (NatTrans.epi_of_epi_app g)

lemma generate (M : GammaModule R) (K : FinPt) (N : Submodule R (M.obj K)) (h1 : ∀ (f : .one ⟶ K) x, M.map f x ∈ N)
    (h2 : ∀ x, (dev M).app K x ∈ N) (x) : x ∈ N := by
  classical
  have := Fintype.ofFinite K
  let e (s : Finset K) : K ⟶ K := FinPt.hom fun k => if k ∈ s then some k else none
  have h1' (g : K ⟶ .one) (f : .one ⟶ K) : M.map (g ≫ f) x ∈ N := by rw [M.map_comp]; exact h1 _ _
  suffices ∀ s, M.map (e s) x ∈ N by simpa [show e .univ = 𝟙 K from FinPt.hom_ext fun k => by simp [e]] using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact h1' (FinPt.null _ _) (FinPt.null _ _)
  | insert k s hk ih =>
    let a : K ⟶ K.wedge K := FinPt.hom fun l => if l = k then some (.inl l) else if l ∈ s then some (.inr l) else none
    have e1 : a ≫ fold K = e (insert k s) := FinPt.hom_ext fun l => by
      by_cases h : l = k <;> by_cases h' : l ∈ s <;> simp [a, e, fold, h, h']
    have e2 : a ≫ K.prl K = FinPt.ind {k} ≫ FinPt.hom fun _ => some k := FinPt.hom_ext fun l => by
      by_cases h : l = k <;> by_cases h' : l ∈ s <;> simp [a, FinPt.prl, FinPt.ind, h, h']
    have e3 : a ≫ K.prr K = e s := FinPt.hom_ext fun l => by
      by_cases h : l = k <;> by_cases h' : l ∈ s <;> simp [a, e, FinPt.prr, h, h', hk]
    have := h2 (M.map a x)
    rw [dev_app_map, e1, e2, e3] at this
    exact (N.sub_mem_iff_left (add_mem (h1' _ _) ih)).1 this

variable (hfree : ∀ {J : Type} (L : J → FinPt) (i : ℕ), IsZero ((T R (i + 1)).obj ((freeM R).obj (GammaSet₂.sigmaCorepresentable L))))
include hfree

theorem tor_map_dev_eq_zero (i : ℕ) (M : GammaModule R) : (T R i).map (dev M) = 0 := by
  have ex (M : GammaModule R) {K} (x : M.obj K) : ∃ (n : Gam) (z : M.obj (Gam.ι.obj n)) (a : Gam.ι.obj n ⟶ K), M.map a z = x :=
    GammaSet₂.exists_gam (M ⋙ forget _) (K := K) x
  induction i generalizing M with
  | zero =>
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := c1_surjective _ x
    obtain ⟨n, z, a, rfl⟩ := ex M (K := (Gam.ι.obj g1).wedge (Gam.ι.obj g1)) x
    refine (map_c1 (dev M) _).trans ((congrArg _ (dev_app_map M a z)).trans (?_ : _ = (0 : (T R 0).obj M)))
    rw [map_sub, map_add, c1_map, c1_map, c1_map, sub_eq_zero, ← map_add]
    refine congrArg _ (funext fun k => ?_)
    simp only [FinPt.comp_fn, Pi.add_apply]
    rcases a.fn k with _ | l | l
    exacts [(add_zero _).symm, (add_zero _).symm, (zero_add _).symm]
  | succ i ih =>
    obtain ⟨S, hS, z, rfl⟩ : ∃ S : ShortComplex (GammaModule R), S.ShortExact ∧ IsZero ((T R (i + 1)).obj S.X₂) ∧ S.X₃ = M := by
      refine ⟨_, shortExact_kernel (cover M (fun j : Σ n, M.obj (Gam.ι.obj n) => Gam.ι.obj j.1) (·.2)) fun K x => ?_, hfree _ i, rfl⟩
      obtain ⟨n, z, a, rfl⟩ := ex M x
      exact mem_cover M (fun j : Σ n, M.obj (Gam.ι.obj n) => Gam.ι.obj j.1) (·.2) ⟨n, z⟩ a
    have := mono_conn hS i (z.eq_of_src _ _)
    let W := (Functor.whiskeringLeft _ _ (ModuleCat.{0} R)).obj dbl
    have : PreservesFiniteLimits W := ⟨fun _ _ _ => inferInstance⟩
    have : PreservesFiniteColimits W := ⟨fun _ _ _ => inferInstance⟩
    have h := conn_naturality (hS.map_of_exact W) hS ⟨dev _, dev _, dev _, dev_naturality S.f, dev_naturality S.g⟩ i
    exact zero_of_comp_mono (conn hS i) (h.symm.trans ((congrArg _ (ih S.X₁)).trans comp_zero))

theorem finite_T [Finite R] (i : ℕ) (M : GammaModule R) (hM : ∀ K, Finite (M.obj K)) : Finite ((T R i).obj M) := by
  induction i generalizing M with
  | zero => exact .of_surjective _ (c1_surjective M)
  | succ i ih =>
    let c := cover M (fun _ : M.obj .one => .one) id
    let g := biprod.desc c (dev M)
    have hS := shortExact_kernel g fun K => generate M K (LinearMap.range (g.app K).hom)
      (fun f x => by
        obtain ⟨y, hy⟩ := mem_cover M (fun _ : M.obj .one => .one) id x f
        exact ⟨_, (congrArg (·.app K y) (biprod.inl_desc c (dev M))).trans hy⟩)
      fun x => ⟨_, congrArg (·.app K x) (biprod.inr_desc c (dev M))⟩
    have hm := mono_conn hS i <| show (T R (i + 1)).map (biprod.desc c (dev M)) = 0 by
      rw [biprod.desc_eq, Functor.map_add, Functor.map_comp, Functor.map_comp, tor_map_dev_eq_zero hfree, (hfree _ i).eq_of_src ((T R _).map c) 0]
      simp
    have hb (A B : GammaModule R) (K) (_ : Finite (A.obj K)) (_ : Finite (B.obj K)) : Finite ((A ⊞ B).obj K) :=
      .of_surjective (fun x : A.obj K × B.obj K => (biprod.inl : A ⟶ A ⊞ B).app K x.1 + (biprod.inr : B ⟶ A ⊞ B).app K x.2) fun x =>
        ⟨((biprod.fst : A ⊞ B ⟶ A).app K x, (biprod.snd : A ⊞ B ⟶ B).app K x), congrArg (·.app K x) (biprod.total (X := A) (Y := B))⟩
    refine @Finite.of_injective _ _ (ih _ fun K => ?_) _ ((ModuleCat.mono_iff_injective _).1 hm)
    have : Finite (FinPt.one ⟶ K) := .of_injective FinPt.Hom.fn fun _ _ => FinPt.Hom.ext
    have : Finite ((GammaSet₂.sigmaCorepresentable fun _ : M.obj .one => .one).obj K) := inferInstanceAs (Finite (Σ _ : M.obj .one, FinPt.one ⟶ K))
    exact @Finite.of_injective _ _ (hb _ (dbl ⋙ M) K inferInstance (hM _)) _ ((ModuleCat.mono_iff_injective ((kernel.ι g).app K)).1 inferInstance)

end ArtinAllFields.GammaSpaceModel.Cross
