import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Flat
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology DirectSum
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cross

variable (R : Type) [CommRing R]

abbrev GammaModule : Type 1 := FinPt ⥤ ModuleCat.{0} R

def GammaChain (n : SimplexCategoryᵒᵖ) : Type := Fin (n.unop.len + 1) ⥤ Gam
instance (n) : DecidableEq (GammaChain n) := Classical.decEq _

namespace GammaChain
variable {n m l : SimplexCategoryᵒᵖ} (σ : GammaChain n) (θ : n ⟶ m) (η : m ⟶ l)
def fn : Fin (n.unop.len + 1) ⥤ FinPt := σ ⋙ Gam.ι
def src : FinPt := σ.fn.obj 0
def tgt : FinPt := σ.fn.obj (Fin.last _)
def res : GammaChain m := θ.unop.toOrderHom.monotone.functor ⋙ σ
def srcMap : σ.src ⟶ (σ.res θ).src := σ.fn.map (homOfLE (Fin.zero_le _))
def tgtMap : (σ.res θ).tgt ⟶ σ.tgt := σ.fn.map (homOfLE (Fin.le_last _))
lemma srcMap_comp : σ.srcMap θ ≫ (σ.res θ).srcMap η = σ.srcMap (θ ≫ η) := (σ.fn.map_comp _ _).symm
lemma tgtMap_comp : (σ.res θ).tgtMap η ≫ σ.tgtMap θ = σ.tgtMap (θ ≫ η) := (σ.fn.map_comp _ _).symm
end GammaChain

variable {R}

def bimap (M : GammaModule R) {K K' L L' : FinPt} (f : K ⟶ K') (g : L' ⟶ L) : (L → M.obj K) →ₗ[R] (L' → M.obj K') where
  toFun v l := (g.fn l).elim 0 fun k => M.map f (v k)
  map_add' v w := funext fun l => by cases h : g.fn l <;> simp [h]
  map_smul' r v := funext fun l => by cases h : g.fn l <;> simp [h]

lemma bimap_apply (M : GammaModule R) {K K' L L' : FinPt} (f : K ⟶ K') (g : L' ⟶ L) (v l) :
    bimap M f g v l = (g.fn l).elim 0 fun k => M.map f (v k) := rfl

lemma bimap_id (M : GammaModule R) {K L : FinPt} {f : K ⟶ K} {g : L ⟶ L} (hf : f = 𝟙 _) (hg : g = 𝟙 _) (v) : bimap M f g v = v := by
  ext l; simp [bimap_apply, hf, hg]

lemma bimap_comp (M : GammaModule R) {K K' K'' L L' L'' : FinPt} {f : K ⟶ K'} {f' : K' ⟶ K''} {g : L' ⟶ L} {g' : L'' ⟶ L'} {a b}
    (hf : f ≫ f' = a) (hg : g' ≫ g = b) (v) : bimap M a b v = bimap M f' g' (bimap M f g v) := by
  subst hf hg
  ext l
  rcases h : g'.fn l with _ | k
  · simp [bimap_apply, h]
  · cases h' : g.fn k <;> simp [bimap_apply, h, h']

abbrev BarModule (M : GammaModule R) (n : SimplexCategoryᵒᵖ) : Type := ⨁ σ : GammaChain n, σ.tgt → M.obj σ.src

def gen (M : GammaModule R) {n} (σ : GammaChain n) : (σ.tgt → M.obj σ.src) →ₗ[R] BarModule M n := lof R (GammaChain n) (fun σ => σ.tgt → M.obj σ.src) σ

lemma gen_ext {M : GammaModule R} {n} {V : Type} [AddCommGroup V] [Module R V] {f g : BarModule M n →ₗ[R] V}
    (h : ∀ σ v, f (gen M σ v) = g (gen M σ v)) : f = g := linearMap_ext R fun σ => LinearMap.ext (h σ)

@[elab_as_elim] lemma gen_ind {M : GammaModule R} {n} {P : BarModule M n → Prop} (x : BarModule M n) (zero : P 0) (of : ∀ σ v, P (gen M σ v))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := DirectSum.induction_on x zero of add

def genLift {M : GammaModule R} {n} {V : Type} [AddCommGroup V] [Module R V] (f : ∀ σ : GammaChain n, (σ.tgt → M.obj σ.src) →ₗ[R] V) :
    BarModule M n →ₗ[R] V := toModule R _ _ f

@[simp] lemma genLift_gen {M : GammaModule R} {n} {V : Type} [AddCommGroup V] [Module R V]
    (f : ∀ σ : GammaChain n, (σ.tgt → M.obj σ.src) →ₗ[R] V) (σ v) : genLift f (gen M σ v) = f σ v := toModule_lof R (φ := f) σ v

def face (M : GammaModule R) {n m} (θ : n ⟶ m) : BarModule M n →ₗ[R] BarModule M m :=
  genLift fun σ => gen M (σ.res θ) ∘ₗ bimap M (σ.srcMap θ) (σ.tgtMap θ)

@[simp] lemma face_gen (M : GammaModule R) {n m} (θ : n ⟶ m) (σ v) :
    face M θ (gen M σ v) = gen M (σ.res θ) (bimap M (σ.srcMap θ) (σ.tgtMap θ) v) := genLift_gen _ _ _

def barModuleMap {M N : GammaModule R} (f : M ⟶ N) (n) : BarModule M n →ₗ[R] BarModule N n := lmap fun σ : GammaChain n => (f.app σ.src).hom.compLeft σ.tgt

@[simp] lemma barMap_gen {M N : GammaModule R} (f : M ⟶ N) {n} (σ : GammaChain n) (v) :
    barModuleMap f n (gen M σ v) = gen N σ fun k => f.app _ (v k) := lmap_lof _ _ _

lemma barModuleMap_apply {M N : GammaModule R} (f : M ⟶ N) {n} (x : BarModule M n) (σ k) : barModuleMap f n x σ k = f.app _ (x σ k) := rfl

lemma barMap_comp_face {M N : GammaModule R} (f : M ⟶ N) {n m} (θ : n ⟶ m) : barModuleMap f m ∘ₗ face M θ = face N θ ∘ₗ barModuleMap f n := by
  refine gen_ext fun σ v => ?_
  simp only [LinearMap.comp_apply, face_gen, barMap_gen]
  congr 1
  ext k
  cases h : (σ.tgtMap θ).fn k <;> simp [bimap_apply, h]

variable (R)

def simplicialBar : GammaModule R ⥤ SimplicialObject (ModuleCat.{0} R) where
  obj M :=
    { obj n := .of R (BarModule M n)
      map θ := ModuleCat.ofHom (face M θ)
      map_id _ := ModuleCat.hom_ext <| gen_ext fun σ v => (face_gen M _ σ v).trans <|
        congrArg (gen M σ) (bimap_id M (σ.fn.map_id 0) (σ.fn.map_id (Fin.last _)) v)
      map_comp θ η := ModuleCat.hom_ext <| gen_ext fun σ v => by
        change face M (θ ≫ η) (gen M σ v) = face M η (face M θ (gen M σ v))
        simp only [face_gen]
        exact congrArg (gen M ((σ.res θ).res η)) (bimap_comp M (σ.srcMap_comp θ η) (σ.tgtMap_comp θ η) v) }
  map f := { app n := ModuleCat.ofHom (barModuleMap f n), naturality _ _ θ := ModuleCat.hom_ext (barMap_comp_face f θ) }
  map_id _ := NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun _ => DFinsupp.ext fun _ => rfl
  map_comp _ _ := NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun _ => DFinsupp.ext fun _ => rfl

def cx : GammaModule R ⥤ ChainComplex (ModuleCat.{0} R) ℕ := simplicialBar R ⋙ alternatingFaceMapComplex _

instance : (cx R).Additive :=
  ⟨HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext <| LinearMap.ext fun _ => DFinsupp.ext fun _ => rfl⟩

def T (i : ℕ) : GammaModule R ⥤ ModuleCat.{0} R := cx R ⋙ HomologicalComplex.homologyFunctor _ _ i

instance (i : ℕ) : (T R i).Additive := by unfold T; infer_instance

variable {R}

lemma barMap_injective {M N : GammaModule R} (f : M ⟶ N) (h : ∀ K, Function.Injective (f.app K)) (n) : Function.Injective (barModuleMap f n) :=
  (lmap_injective _).2 fun σ => (h σ.src).comp_left

lemma shortExact_barComplex {S : ShortComplex (GammaModule R)} (h : S.ShortExact) : (S.map (cx R)).ShortExact := by
  have e (K) := h.map_of_exact ((evaluation _ _).obj K)
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => .mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (x : BarModule S.X₂ (op ⦋i⦌)) (hx : barModuleMap S.g _ x = 0)
    change x ∈ LinearMap.range (barModuleMap S.f (op ⦋i⦌))
    rw [barModuleMap, range_lmap]
    intro σ _
    choose y hy using fun k => (ShortComplex.moduleCat_exact_iff _).1 (e σ.src).exact (x σ k)
      (congrArg (fun z : BarModule S.X₃ _ => z σ k) hx)
    exact ⟨y, funext hy⟩
  · exact (ModuleCat.mono_iff_injective _).2 (barMap_injective S.f (fun K => (e K).moduleCat_injective_f) _)
  · exact (ModuleCat.epi_iff_surjective _).2 <| show Function.Surjective (barModuleMap S.g (op ⦋i⦌)) from
      (lmap_surjective _).2 fun σ => (e σ.src).moduleCat_surjective_g.comp_left

def conn {S : ShortComplex (GammaModule R)} (h : S.ShortExact) (i : ℕ) : (T R (i + 1)).obj S.X₃ ⟶ (T R i).obj S.X₁ :=
  (shortExact_barComplex h).δ (i + 1) i rfl

lemma mono_conn {S : ShortComplex (GammaModule R)} (h : S.ShortExact) (i : ℕ) (z : (T R (i + 1)).map S.g = 0) : Mono (conn h i) :=
  ((shortExact_barComplex h).homology_exact₃ (i + 1) i rfl).mono_g z

lemma conn_naturality {S S' : ShortComplex (GammaModule R)} (h : S.ShortExact) (h' : S'.ShortExact) (φ : S ⟶ S') (i : ℕ) :
    conn h i ≫ (T R i).map φ.τ₁ = (T R (i + 1)).map φ.τ₃ ≫ conn h' i :=
  HomologicalComplex.HomologySequence.δ_naturality ((cx R).mapShortComplex.map φ) (shortExact_barComplex h) (shortExact_barComplex h') (i + 1) i rfl

def cls (M : GammaModule R) : BarModule M (op ⦋0⦌) →ₗ[R] (T R 0).obj M :=
  (((cx R).obj M).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ _).inv).hom

lemma cls_surjective (M : GammaModule R) : Function.Surjective (cls M) :=
  (ModuleCat.epi_iff_surjective (((cx R).obj M).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ _).inv)).1 inferInstance

lemma map_cls {M N : GammaModule R} (f : M ⟶ N) (x) : (T R 0).map f (cls M x) = cls N (barModuleMap f _ x) := by
  have h {K L : ChainComplex (ModuleCat.{0} R) ℕ} (φ : K ⟶ L) : (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫
      HomologicalComplex.homologyMap φ 0 = φ.f 0 ≫ L.pOpcycles 0 ≫ L.isoHomologyι₀.inv := by simp
  exact ConcreteCategory.congr_hom (h ((cx R).map f)) x

lemma d_one (X : SimplicialObject (ModuleCat.{0} R)) : (AlternatingFaceMapComplex.obj X).d 1 0 = (X.δ 0 - X.δ 1 : X _⦋1⦌ ⟶ X _⦋0⦌) := by
  refine (AlternatingFaceMapComplex.obj_d_eq X 0).trans (?_ : ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • X.δ i = X.δ 0 - X.δ 1)
  simp [sub_eq_add_neg]

lemma cls_face (M : GammaModule R) (x : BarModule M (op ⦋1⦌)) :
    cls M (face M (SimplexCategory.δ 0).op x) = cls M (face M (SimplexCategory.δ 1).op x) := by
  have h : ((cx R).obj M).d 1 0 ≫ ((cx R).obj M).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ _).inv = 0 := by simp
  rw [show ((cx R).obj M).d 1 0 = _ from d_one ((simplicialBar R).obj M)] at h
  rw [← sub_eq_zero, ← map_sub]
  exact ConcreteCategory.congr_hom h x

lemma exists_desc (M : GammaModule R) {V : ModuleCat.{0} R} (l : BarModule M (op ⦋0⦌) →ₗ[R] V)
    (h : l ∘ₗ face M (SimplexCategory.δ 0).op = l ∘ₗ face M (SimplexCategory.δ 1).op) :
    ∃ u : (T R 0).obj M ⟶ V, ∀ x, u (cls M x) = l x := by
  have key (K : ChainComplex (ModuleCat.{0} R) ℕ) (l : K.X 0 ⟶ V) (h : K.d 1 0 ≫ l = 0) :
      ∃ u, (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫ u = l := ⟨K.isoHomologyι₀.hom ≫ K.descOpcycles l 1 (by simp) h, by simp⟩
  obtain ⟨u, hu⟩ := key ((cx R).obj M) (ModuleCat.ofHom l) <| by
    rw [show ((cx R).obj M).d 1 0 = _ from d_one ((simplicialBar R).obj M)]
    exact ModuleCat.hom_ext ((LinearMap.comp_sub _ _ l).trans (sub_eq_zero.2 h))
  exact ⟨u, fun x => ConcreteCategory.congr_hom hu x⟩

def cl (M : GammaModule R) (n : Gam) : (Gam.ι.obj n → M.obj (Gam.ι.obj n)) →ₗ[R] (T R 0).obj M :=
  cls M ∘ₗ gen M (n := op ⦋0⦌) (ComposableArrows.mk₀ n)

lemma map_cl {M N : GammaModule R} (f : M ⟶ N) (n v) : (T R 0).map f (cl M n v) = cl N n fun k => f.app _ (v k) :=
  (map_cls f _).trans (congrArg (cls N) (barMap_gen f _ _))

lemma cl_rel (M : GammaModule R) {n m : Gam} (f : Gam.ι.obj n ⟶ Gam.ι.obj m) (v) :
    cl M m (bimap M f (𝟙 _) v) = cl M n (bimap M (𝟙 _) f v) := by
  let σ : GammaChain (op ⦋1⦌) := ComposableArrows.mk₁ (InducedCategory.homMk f : n ⟶ m)
  have h (τ : GammaChain (op ⦋0⦌)) (w) : cls M (gen M τ w) = cl M (Functor.obj τ 0) w := by
    obtain ⟨n, rfl⟩ := ComposableArrows.mk₀_surjective τ
    rfl
  have h' (i : Fin 2) := (congrArg (cls M) (face_gen M (SimplexCategory.δ i).op σ v)).trans (h _ _)
  exact (h' 0).symm.trans ((cls_face M (gen M σ v)).trans (h' 1))

@[elab_as_elim] lemma cl_ind {M : GammaModule R} {P : (T R 0).obj M → Prop} (x) (zero : P 0) (of : ∀ n v, P (cl M n v))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨x, rfl⟩ := cls_surjective M x
  induction x using gen_ind with
  | zero => rwa [map_zero]
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | of σ v =>
    obtain ⟨n, rfl⟩ := ComposableArrows.mk₀_surjective σ
    exact of n v

variable (R)
def freeM : GammaSet₂ ⥤ GammaModule R := (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R)

def fm {X : GammaSet₂} {K : FinPt} (x : X.obj K) : ((freeM R).obj X).obj K := ModuleCat.freeMk x

@[simp] lemma freeGammaModule_map_generator {X : GammaSet₂} {K L : FinPt} (f : K ⟶ L) (x : X.obj K) : ((freeM R).obj X).map f (fm R x) = fm R (X.map f x) :=
  Finsupp.mapDomain_single

@[simp] lemma freeGammaModule_app_generator {X Y : GammaSet₂} {K : FinPt} (f : X ⟶ Y) (x : X.obj K) : ((freeM R).map f).app K (fm R x) = fm R (f.app K x) :=
  Finsupp.mapDomain_single

def freeModuleBasis (X : GammaSet₂) (K : FinPt) : Module.Basis (X.obj K) R (((freeM R).obj X).obj K) := Finsupp.basisSingleOne

variable {R} {X : GammaSet₂} {K : FinPt} {V : Type} [AddCommGroup V] [Module R V]

def freeModuleLift (f : X.obj K → V) : ((freeM R).obj X).obj K →ₗ[R] V := (freeModuleBasis R X K).constr R f

@[simp] lemma freeModuleLift_generator (f : X.obj K → V) (x) : freeModuleLift f (fm R x) = f x := (freeModuleBasis R X K).constr_basis R f x

lemma freeModule_hom_ext {f g : ((freeM R).obj X).obj K →ₗ[R] V} (h : ∀ x, f (fm R x) = g (fm R x)) : f = g := (freeModuleBasis R X K).ext h

@[elab_as_elim] lemma freeModule_induction_on {P : ((freeM R).obj X).obj K → Prop} (x) (zero : P 0) (of : ∀ x, P (fm R x))
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (r : R) x, P x → P (r • x)) : P x :=
  Submodule.span_induction (p := fun x _ => P x) (by rintro _ ⟨x, rfl⟩; exact of x) zero (fun x y _ _ => add x y)
    (fun r x _ => smul r x) ((freeModuleBasis R X K).mem_span x)

instance [Finite R] [Finite (X.obj K)] : Finite (((freeM R).obj X).obj K) := .of_equiv _ (freeModuleBasis R X K).equivFun.toEquiv.symm

end ArtinAllFields.GammaSpaceModel.Cross
