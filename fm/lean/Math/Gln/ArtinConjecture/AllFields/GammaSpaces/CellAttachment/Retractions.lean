import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.TwistedChains
import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.MayerVietoris
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

variable {Γ A R : Type} [Group Γ] [CommGroup A] [CommRing R] (χ : A →* R) {X Y : SimplicialGSet (Γ × A)} {i d : ℕ}

def IntervalSimplex (n : SimplexCategory) := Fin (n.len + 1) →o Bool
instance (n) : Lattice (IntervalSimplex n) := inferInstanceAs (Lattice (_ →o _))
instance (n) : BoundedOrder (IntervalSimplex n) where
  bot := OrderHom.const _ false
  top := OrderHom.const _ true
  bot_le _ _ := Bool.false_le _
  le_top _ _ := Bool.le_true _
def IntervalSimplex.face {m n} (θ : m ⟶ n) (α : IntervalSimplex n) : IntervalSimplex m := α.comp θ.toOrderHom
@[simp] lemma IntervalSimplex.face_bot {m n} (θ : m ⟶ n) : IntervalSimplex.face θ ⊥ = ⊥ := rfl
@[simp] lemma IntervalSimplex.face_top {m n} (θ : m ⟶ n) : IntervalSimplex.face θ ⊤ = ⊤ := rfl
@[simp] lemma IntervalSimplex.face_inf {m n} (θ : m ⟶ n) (α β) : IntervalSimplex.face θ (α ⊓ β) = α.face θ ⊓ β.face θ := rfl
@[simp] lemma IntervalSimplex.face_id {n} (α) : IntervalSimplex.face (𝟙 n) α = α := rfl
@[simp] lemma IntervalSimplex.face_face {l m n} (θ : l ⟶ m) (η : m ⟶ n) (α) : IntervalSimplex.face θ (IntervalSimplex.face η α) = α.face (θ ≫ η) := rfl
instance (n) : Nontrivial (IntervalSimplex n) := ⟨⊥, ⊤, fun h => Bool.false_ne_true (congrArg (·.1 0) h)⟩

lemma quasiIso_of_retract' {X Y : Tr.Space A} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) (h : ∀ n, IntervalSimplex n.unop → X.V.obj n → X.V.obj n)
    (h₁ : ∀ n m (θ : n ⟶ m) α x, X.V.map θ (h n α x) = h m (α.face θ.unop) (X.V.map θ x)) (h₂ : ∀ n α (a : A) x, h n α (a • x) = a • h n α x)
    (h₃ : ∀ n x, h n ⊥ x = (f ≫ s).hom.app n x) (h₄ : ∀ n x, h n ⊤ x = x) : QuasiIso ((Tr.chains χ).map f) := by
  refine SimplicialObjectHomotopy.quasiIso ((Tr.linearize χ).map s) (by rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id]) (.inl ?_)
  rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  refine ⟨fun n α => ModuleCat.ofHom (Tr.TwistedCoefficientModule.map χ _ (h₂ n α)), fun {n m} θ (α : IntervalSimplex n.unop) => ?_, fun n => ?_, fun n => ?_⟩ <;>
    refine ModuleCat.hom_ext (Tr.TwistedCoefficientModule.hom_ext χ fun x => ?_)
  · show Tr.TwistedCoefficientModule.map χ _ (Tr.face_smul θ) (Tr.TwistedCoefficientModule.map χ _ (h₂ n α) _) = Tr.TwistedCoefficientModule.map χ _ (h₂ m (IntervalSimplex.face θ.unop α)) (Tr.TwistedCoefficientModule.map χ _ (Tr.face_smul θ) _)
    simp [h₁]
  · show Tr.TwistedCoefficientModule.map χ _ (h₂ n ⊥) _ = Tr.TwistedCoefficientModule.map χ _ (Tr.hom_smul (f ≫ s)) _
    simp only [Tr.TwistedCoefficientModule.map_of, h₃]
  · show Tr.TwistedCoefficientModule.map χ _ (h₂ n ⊤) _ = Tr.TwistedCoefficientModule.map χ _ (Tr.hom_smul (𝟙 X)) _
    simp only [Tr.TwistedCoefficientModule.map_of, h₄]; rfl

lemma quasiIso_of_retract (f : X ⟶ Y) (s : ∀ n, Y.S n → X.S n) (h : ∀ n, IntervalSimplex n → X.S n → X.S n)
    (s₁ : ∀ n x m (θ : m ⟶ n), s m (Y.face θ x) = X.face θ (s n x)) (s₂ : ∀ n x (a : A), s n (((1 : Γ), a) • x) = ((1 : Γ), a) • s n x)
    (s₃ : ∀ n x, f.f (s n x) = x) (h₁ : ∀ n x m (θ : m ⟶ n) α, X.face θ (h n α x) = h m (α.face θ) (X.face θ x))
    (h₂ : ∀ n x α (a : A), h n α (((1 : Γ), a) • x) = ((1 : Γ), a) • h n α x) (h₃ : ∀ n x, h n ⊥ x = s n (f.f x)) (h₄ : ∀ n x, h n ⊤ x = x) :
    QuasiIso ((C χ).map f) :=
  quasiIso_of_retract' χ (((spaces _).map (toK.map f)).app (.star Γ))
    (Tr.homMk (fun n => s n.unop) (fun θ x => s₁ _ x _ θ.unop) fun _ a x => s₂ _ x a) (Tr.hom_ext' fun n => s₃ n.unop) (fun n => h n.unop)
    (fun _ _ θ α x => h₁ _ x _ θ.unop α) (fun _ α a x => h₂ _ x α a) (fun n => h₃ n.unop) fun n => h₄ n.unop

lemma map_injective (u : X ⟶ Y) (hu : Function.Injective (u.f (n := ⦋i⦌))) : Function.Injective (((C χ).map u).f i) := by
  obtain ⟨r, hr⟩ := exists_lift χ Y (i := i) (Function.extend u.f (gen χ X) 0) fun a y => by
    by_cases h : ∃ x, u.f x = y
    · obtain ⟨x, rfl⟩ := h; rw [← u.smul, hu.extend_apply, hu.extend_apply, gen_smul]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => h ⟨_ • x, by rw [u.smul, hx]; exact inv_smul_smul _ _⟩]
      exact (smul_zero _).symm
  exact Function.LeftInverse.injective (g := r) (lin_eq (r ∘ₗ (((C χ).map u).f i).hom) .id (by simp [hr, hu.extend_apply]))

lemma map_surjective (u : X ⟶ Y) (hu : ∀ y : Y.S ⦋i⦌, gen χ Y y = 0 ∨ ∃ x, u.f x = y) : Function.Surjective (((C χ).map u).f i) :=
  lin_mem .id (LinearMap.range (((C χ).map u).f i).hom) fun y => by
    obtain h | ⟨x, rfl⟩ := hu y
    exacts [⟨0, by simp [h]⟩, ⟨gen χ X x, by simp⟩]

lemma isZero_of_cls {K : ChainComplex (ModuleCat.{0} R) ℕ} (H : ∀ (z : K.X i) h, Cls K z h → h = 0) : IsZero (K.homology i) :=
  ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun h => H _ h (exists_cycle h).choose_spec)

lemma isZero_twisted_homology_of_forall_dead [Nontriv χ] (h : ∀ x : X.S ⦋i⦌, IsScalarFixedSimplex X x) : IsZero (((C χ).obj X).homology i) :=
  isZero_of_cls fun z _ c => c.zero (lin_eq .id 0 (fun x => (h x).gen χ) z)

variable {χ} in
lemma Cls.P {z h} (c : Cls ((C χ).obj X) (i := i) z h) : Cls _ ((P χ X).f i z) h := by
  simpa [(homotopyP χ X).homologyMap_eq] using c.map (Cell.P χ X)

lemma Dim.isZero (h : Dim X d) (hi : d < i) : IsZero (((C χ).obj X).homology i) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := i) (by omega)
  exact isZero_of_cls fun z _ c => c.P.zero (lin_eq ((P χ X).f _).hom 0 (fun x => P_low χ ((h _ x).mono (by omega))) z)

lemma finDim_iff : Tr.FinDim X.sp ↔ ∃ d, Dim X d := by
  refine ⟨fun ⟨d, (_ : X.sset.HasDimensionLT d)⟩ => ⟨d, fun n x => ?_⟩, fun ⟨d, h⟩ => ⟨d + 1, ⟨fun n hn => Set.eq_univ_of_forall fun x => ?_⟩⟩⟩
  · obtain ⟨m, θ, -, y, h⟩ := X.sset.exists_nonDegenerate (n := n.len) x
    exact ⟨_, θ, y.1, (X.sset.dim_lt_of_nonDegenerate y d).le, h.symm⟩
  · obtain ⟨m, θ, y, h, e⟩ := h _ x
    exact ⟨m.len, by omega, θ, y, e⟩

structure RelFree (u : X ⟶ Y) : Prop where
  inj (n) : Function.Injective (u.f (n := n))
  free {n} (g : Γ × A) (y : Y.S n) : g.1 ≠ 1 → g • y = y → IsScalarFixedSimplex Y y ∨ ∃ x, u.f x = y

end ArtinAllFields.GammaSpaceModel.Cell
