import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
import Gln.ArtinConjecture.AllFields.SphereSpectrum.StableLifts
open CategoryTheory AlgebraicTopology DirectSum
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

section
variable {R : Type} [CommRing R]

def Tot (C : ChainComplex (ModuleCat.{0} R) ℕ) : Type := ⨁ n, C.X n

namespace Tot
variable {C C' C'' : ChainComplex (ModuleCat.{0} R) ℕ} {M : Type} [AddCommGroup M] [Module R M]

instance instAddCommGroup : AddCommGroup (Tot C) := inferInstanceAs (AddCommGroup (⨁ n, C.X n))
instance instModule : Module R (Tot C) := inferInstanceAs (Module R (⨁ n, C.X n))

variable (C) in
def of (n : ℕ) : C.X n →ₗ[R] Tot C := lof R ℕ (fun n => C.X n) n
variable (C) in
def get (n : ℕ) : Tot C →ₗ[R] C.X n := component R ℕ (fun n => C.X n) n
def desc (f : ∀ n, C.X n →ₗ[R] M) : Tot C →ₗ[R] M := toModule R ℕ M f

@[simp] theorem desc_of (f : ∀ n, C.X n →ₗ[R] M) (n x) : desc f (of C n x) = f n x := toModule_lof R (φ := f) n x
@[simp] theorem get_of (n x) : get C n (of C n x) = x := component.lof_self R (M := fun n => C.X n) n x
theorem get_of_ne {m n} (h : m ≠ n) (x) : get C m (of C n x) = 0 := of_eq_of_ne (β := fun n => C.X n) n m x h
theorem ext {x y : Tot C} (h : ∀ n, get C n x = get C n y) : x = y := DirectSum.ext_component R (M := fun n => C.X n) h

@[elab_as_elim] theorem induct {P : Tot C → Prop} (x : Tot C) (of : ∀ n x, P (of C n x)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  DirectSum.induction_on (β := fun n => C.X n) (motive := P) x (by have := of 0 0; rwa [map_zero] at this) of add

instance : DifferentialGrading (Tot C) where
  d := (desc fun n => of C (n - 1) ∘ₗ (C.d n (n - 1)).hom).toAddMonoidHom
  X | .ofNat n => (of C n).toAddMonoidHom.range
    | .negSucc _ => ⊥

theorem d_of (n x) : d (of C n x) = of C (n - 1) (C.d n (n - 1) x) :=
  desc_of (fun n => of C (n - 1) ∘ₗ (C.d n (n - 1)).hom) n x
@[simp] theorem d_of_succ (n x) : d (of C (n + 1) x) = of C n (C.d (n + 1) n x) := d_of _ x
@[simp] theorem d_of_zero (x) : d (of C 0 x) = 0 := by rw [d_of, C.shape _ _ (by simp)]; simp
theorem of_mem (n : ℕ) (x) : of C n x ∈ DifferentialGrading.X (n : ℤ) := ⟨x, rfl⟩
theorem mem_nat {n : ℕ} {x : Tot C} : x ∈ DifferentialGrading.X (n : ℤ) ↔ ∃ y, of C n y = x := Iff.rfl
theorem mem_cases {n : ℤ} {x : Tot C} (h : x ∈ DifferentialGrading.X n) : x = 0 ∨ ∃ (k : ℕ) (y : _), n = k ∧ x = of C k y := by
  rcases n with n | n
  · obtain ⟨y, rfl⟩ := h
    exact .inr ⟨n, y, rfl, rfl⟩
  · exact .inl h

theorem internal : IsInternal (DifferentialGrading.X (M := Tot C)) := by
  let g : Tot C →+ ⨁ n, DifferentialGrading.X (M := Tot C) n := toAddMonoid (β := fun n => C.X n) fun n : ℕ =>
    (DirectSum.of (fun n => DifferentialGrading.X (M := Tot C) n) n).comp ((of C n).toAddMonoidHom.codRestrict _ (of_mem n))
  have hg (n x) : g (of C n x) = DirectSum.of (fun n => DifferentialGrading.X (M := Tot C) n) n ⟨_, of_mem n x⟩ := toAddMonoid_of (β := fun n => C.X n) _ n x
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun x => ?_, fun x => ?_⟩
  · induction x using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      obtain ⟨x, h⟩ := x
      rw [coeAddMonoidHom_of]
      obtain rfl | ⟨k, y, rfl, rfl⟩ := mem_cases h
      · exact (map_zero g).trans (map_zero _).symm
      · exact hg _ _
    | add x y a b => rw [map_add, map_add, a, b]
  · induction x using induct with
    | of n x => rw [hg, coeAddMonoidHom_of]
    | add x y a b => rw [map_add, map_add, a, b]

variable (C) in
theorem isDifferentialGraded_tot : IsDifferentialGraded R (Tot C) where
  d_smul r x := LinearMap.map_smul (desc _) r x
  smul_mem r n x h := by
    obtain rfl | ⟨k, y, rfl, rfl⟩ := mem_cases h
    · simp
    · rw [← map_smul]; exact of_mem _ _
  dd x := by
    induction x using induct with
    | of n x => rw [d_of, d_of, ← ModuleCat.comp_apply, C.d_comp_d]; simp
    | add x y a b => simp [a, b]
  d_mem h := by
    obtain rfl | ⟨_ | k, y, rfl, rfl⟩ := mem_cases h <;> simp [of_mem]
  internal := internal
  neg n h := by obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero h; rfl

def map (f : C ⟶ C') : Tot C →ₗ[R] Tot C' := desc fun n => of C' n ∘ₗ (f.f n).hom

@[simp] theorem map_of (f : C ⟶ C') (n x) : map f (of C n x) = of C' n (f.f n x) := desc_of _ n x
@[simp] theorem map_id (x : Tot C) : map (𝟙 C) x = x := by induction x using induct <;> simp [*]
theorem map_comp (f : C ⟶ C') (g : C' ⟶ C'') (x : Tot C) : map (f ≫ g) x = map g (map f x) := by induction x using induct <;> simp [*]

theorem isHom_map (f : C ⟶ C') : IsHom 0 (map f) where
  deg n x h := by obtain rfl | ⟨k, y, rfl, rfl⟩ := mem_cases h <;> simp [of_mem]
  comm x := by
    induction x using induct with
    | of n x => rw [map_of, d_of, d_of, map_of, ← ModuleCat.comp_apply, f.comm]; rfl
    | add x y a b => simp [a, b]

end Tot
end

variable {p : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J]

abbrev totalComplexDiagram (C : I ⥤ ChainComplex (ModuleCat.{0} (ZMod p)) ℕ) : Cx p I where
  M i := Tot (C.obj i)
  isDG _ := Tot.isDifferentialGraded_tot _
  map φ := (Tot.map (C.map φ)).toAddMonoidHom
  isHom _ := Tot.isHom_map _
  map_id _ _ := by simp
  map_comp _ _ _ := by simp [Tot.map_comp]

theorem isMap_tot_map {C C' : I ⥤ ChainComplex (ModuleCat.{0} (ZMod p)) ℕ} (f : C ⟶ C') :
    IsMap (𝟭 I) (totalComplexDiagram C) (totalComplexDiagram C') 0 fun i => Tot.map (f.app i) where
  add i := map_add (Tot.map (f.app i))
  deg i := (Tot.isHom_map (f.app i)).deg
  nat φ x := (Tot.map_comp _ _ x).symm.trans ((congrArg (Tot.map · x) (f.naturality φ)).trans (Tot.map_comp _ _ x))
  comm i := (Tot.isHom_map (f.app i)).comm

section
variable (p)
abbrev stableChainComplex (A : I ⥤ GSp) : Cx p I := totalComplexDiagram (A ⋙ ch (ZMod p))
abbrev underivedChainComplex (A : I ⥤ GSp) : Cx p I := totalComplexDiagram (A ⋙ underivedChains (ZMod p) ⋙ alternatingFaceMapComplex _)

abbrev chFn {A B : I ⥤ GSp} (φ : A ⟶ B) (i : I) : (stableChainComplex p A).M i → (stableChainComplex p B).M i := Tot.map ((ch (ZMod p)).map (φ.app i))
abbrev linFn {A B : I ⥤ GSp} (φ : A ⟶ B) (i : I) : (underivedChainComplex p A).M i → (underivedChainComplex p B).M i :=
  Tot.map ((alternatingFaceMapComplex _).map ((underivedChains (ZMod p)).map (φ.app i)))
abbrev toLinFn (A : I ⥤ GSp) (i : I) : (stableChainComplex p A).M i → (underivedChainComplex p A).M i :=
  Tot.map ((alternatingFaceMapComplex _).map ((resolvedToUnderivedChains (ZMod p)).app (A.obj i)))
end

structure IsDiagramQuasiIso (X Y : Cx p I) (f : ∀ i, X.M i → Y.M i) : Prop where
  isMap : IsMap (𝟭 I) X Y 0 f
  qis : ∀ i, IsQuasiIsomorphism (f i)

theorem IsDiagramQuasiIso.id (X : Cx p I) : IsDiagramQuasiIso X X fun _ x => x :=
  ⟨⟨⟨fun _ _ _ => rfl, fun _ _ _ h => by rwa [add_zero], fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun _ => ⟨fun _ y _ h => ⟨y, h⟩, fun y h => ⟨y, 0, h, by simp⟩⟩⟩

theorem IsDiagramQuasiIso.comap {X Y : Cx p J} {f} (h : IsDiagramQuasiIso X Y f) (u : I ⥤ J) : IsDiagramQuasiIso (X.comap u) (Y.comap u) fun i => f (u.obj i) :=
  ⟨⟨⟨fun _ => h.1.add _, fun _ => h.1.deg _, fun φ => h.1.nat (u.map φ)⟩, fun _ => h.1.comm _⟩, fun _ => h.2 _⟩

structure GammaLift (X : Cx p I) : Type 1 where
  sp : I ⥤ GSp
  mid : Cx p I
  toSp : ∀ i, mid.M i → (stableChainComplex p sp).M i
  toCx : ∀ i, mid.M i → X.M i
  quasiIso_toSpace : IsDiagramQuasiIso mid (stableChainComplex p sp) toSp
  quasiIso_toComplex : IsDiagramQuasiIso mid X toCx

namespace GammaLift

def comap {X : Cx p J} (a : GammaLift X) (u : I ⥤ J) : GammaLift (X.comap u) :=
  ⟨u ⋙ a.sp, a.mid.comap u, fun i => a.toSp (u.obj i), fun i => a.toCx (u.obj i), a.quasiIso_toSpace.comap u, a.quasiIso_toComplex.comap u⟩

variable (p) in
def self (A : I ⥤ GSp) : GammaLift (stableChainComplex p A) := ⟨A, stableChainComplex p A, _, _, .id _, .id _⟩

def onMid {X : Cx p I} (a : GammaLift X) : GammaLift a.mid := ⟨a.sp, a.mid, _, _, a.quasiIso_toSpace, .id _⟩

end GammaLift

structure Fills (X Y : Cx p I) (f h : ∀ i, X.M i → Y.M i) : Prop where
  isNat : IsNat (𝟭 I) X Y 1 h
  d_eq : ∀ i (n : ℤ), ∀ x ∈ DifferentialGrading.X n, d (h i x) = h i (d x) + n.negOnePow • f i x

variable (p) in
structure SuspSq (A E : I ⥤ GSp) where
  L : I ⥤ GSp
  R : I ⥤ GSp
  toL : A ⟶ L
  toR : A ⟶ R
  ofL : L ⟶ E
  ofR : R ⟶ E
  comm : toL ≫ ofL = toR ≫ ofR
  acyclicL : ∀ i, Acyclic (ZMod p) (L.obj i)
  acyclicR : ∀ i, Acyclic (ZMod p) (R.obj i)

inductive GSph : ∀ {X Y : Cx p I}, GammaLift X → GammaLift Y → ℤ → (∀ i, X.M i → Y.M i) → Prop
  | toCx {X : Cx p I} (a : GammaLift X) : GSph a.onMid a 0 a.toCx
  | toSp {X : Cx p I} (a : GammaLift X) : GSph a.onMid (.self p a.sp) 0 a.toSp
  | strict {A B : I ⥤ GSp} (φ : A ⟶ B) : GSph (.self p A) (.self p B) 0 (chFn p φ)
  | square {A E : I ⥤ GSp} (s : SuspSq p A E) {X : Cx p I} {a : GammaLift X} {f l r} : GSph a (.self p A) 0 f →
      Fills X (stableChainComplex p s.L) (fun i x => chFn p s.toL i (f i x)) l → Fills X (stableChainComplex p s.R) (fun i x => chFn p s.toR i (f i x)) r →
      GSph a (.self p E) 1 fun i x => chFn p s.ofL i (l i x) - chFn p s.ofR i (r i x)
  | htpy {X Y : Cx p I} {a : GammaLift X} {b : GammaLift Y} {e} {f g : ∀ i, X.M i → Y.M i} : GSph a b e f →
      Null (𝟭 I) X Y e (fun i x => g i x - f i x) → GSph a b e g
  | comp {X Y Z : Cx p I} {a : GammaLift X} {b : GammaLift Y} {c : GammaLift Z} {e e' f g} : GSph a b e f → GSph b c e' g →
      GSph a c (e + e') fun i x => g i (f i x)
  | cancel_target {X Y Z : Cx p I} {a : GammaLift X} {b : GammaLift Y} {c : GammaLift Z} {e e'} {f : ∀ i, X.M i → Y.M i} {g} : IsMap (𝟭 I) X Y e f →
      GSph b c e' g → (∀ i, IsQuasiIsomorphism (g i)) → GSph a c (e + e') (fun i x => g i (f i x)) → GSph a b e f
  | cancel_source {X Y Z : Cx p I} {a : GammaLift X} {b : GammaLift Y} {c : GammaLift Z} {e e' f} {g : ∀ i, Y.M i → Z.M i} : GSph a b e f →
      (∀ i, IsQuasiIsomorphism (f i)) → IsMap (𝟭 I) Y Z e' g → GSph a c (e + e') (fun i x => g i (f i x)) → GSph b c e' g

example (u : I ⥤ J) (A : J ⥤ GSp) : (GammaLift.self p A).comap u = .self p (u ⋙ A) := rfl
example (A : J ⥤ GSp) : stableChainComplex p A = underivedChainComplex p (A ⋙ flatResolution) := rfl
example {X : Cx p I} (a : GammaLift X) : a.comap (𝟭 I) = a := rfl

end ArtinAllFields.GammaSpaceModel
