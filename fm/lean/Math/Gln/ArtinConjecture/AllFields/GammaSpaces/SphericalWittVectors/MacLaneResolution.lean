import Mathlib
noncomputable section
open CategoryTheory
namespace ArtinAllFields.GammaSpaceModel.Witt

variable (k : Type) [CommRing k]

abbrev Fr (B H : Type) : Type := B →₀ MonoidAlgebra k H

section
variable {B H N : Type} [AddCommGroup N] [Module k N]

def gen (b : B) (v : H) : Fr k B H := .single b (.single v 1)

def ev (f : B → H → N) : Fr k B H →ₗ[k] N :=
  Finsupp.lsum k fun b => Finsupp.linearCombination k (f b) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] theorem ev_gen (f : B → H → N) (b v) : ev k f (gen k b v) = f b v := by simp [ev, gen]

variable {k}

@[elab_as_elim] theorem Fr.ind {Q : Fr k B H → Prop} (zero : Q 0) (add : ∀ x y, Q x → Q y → Q (x + y))
    (gen : ∀ (c : k) b v, Q (c • gen k b v)) (x) : Q x := by
  refine Finsupp.induction_linear x zero add fun b s => ?_
  induction s using MonoidAlgebra.induction_linear with
  | zero => simpa
  | add x y hx hy => simpa using add _ _ hx hy
  | single v c => simpa [Witt.gen] using gen c b v
end

variable {𝒯 : Type*} [Category.{0} 𝒯] {F E E' E'' : 𝒯} {B : Type} {k}

def fmap (f : E ⟶ E') : Fr k B (F ⟶ E) →ₗ[k] Fr k B (F ⟶ E') := ev k fun b v => gen k b (v ≫ f)

@[simp] theorem fmap_gen (f : E ⟶ E') (b : B) (v : F ⟶ E) : fmap f (gen k b v) = gen k b (v ≫ f) := ev_gen ..

@[simp] theorem fmap_fmap (f : E ⟶ E') (g : E' ⟶ E'') (x : Fr k B (F ⟶ E)) : fmap g (fmap f x) = fmap (f ≫ g) x := by
  induction x using Fr.ind <;> simp [*]

@[simp] theorem fmap_id (x : Fr k B (F ⟶ E)) : fmap (𝟙 E) x = x := by
  induction x using Fr.ind <;> simp [*]

theorem exists_support (x : Fr k B (F ⟶ E)) : ∃ s : Finset (F ⟶ E), ∀ e, (∀ v ∈ s, v ≫ e = v) → fmap e x = x := by
  classical
  induction x using Fr.ind with
  | zero => exact ⟨∅, by simp⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s ∪ t, fun e h => by rw [map_add, hs e fun v m => h v (by simp [m]), ht e fun v m => h v (by simp [m])]⟩
  | gen c b v => exact ⟨{v}, fun e h => by simp [h]⟩

variable (F) in
structure Res (T : 𝒯 ⥤ ModuleCat.{0} k) where
  B : ℕ → Type
  d : ∀ n E, Fr k (B (n + 1)) (F ⟶ E) →ₗ[k] Fr k (B n) (F ⟶ E)
  ε : ∀ E, Fr k (B 0) (F ⟶ E) →ₗ[k] T.obj E
  d_nat : ∀ n {E E'} (f : E ⟶ E') x, d n E' (fmap f x) = fmap f (d n E x)
  ε_nat : ∀ {E E'} (f : E ⟶ E') x, ε E' (fmap f x) = T.map f (ε E x)
  surj : ∀ E, Function.Surjective (ε E)
  exact₀ : ∀ E, Function.Exact (d 0 E) (ε E)
  exact : ∀ n E, Function.Exact (d (n + 1) E) (d n E)

variable (k F) in
structure Stage where
  B : Type
  Z : ∀ E, Submodule k (Fr k B (F ⟶ E))
  stable : ∀ {E E'} (f : E ⟶ E'), ∀ x ∈ Z E, fmap f x ∈ Z E'

namespace Stage
variable (S : Stage k F)

def d (E : 𝒯) : Fr k (S.Z F) (F ⟶ E) →ₗ[k] Fr k S.B (F ⟶ E) := ev k fun b v => fmap v b.1

theorem d_nat (f : E ⟶ E') (x) : S.d E' (fmap f x) = fmap f (S.d E x) := by
  induction x using Fr.ind with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | gen c b v => simp [d]

def next : Stage k F := ⟨S.Z F, fun E => LinearMap.ker (S.d E), fun f x h => by
  rw [LinearMap.mem_ker] at h ⊢; rw [d_nat, h, map_zero]⟩

def iter : ℕ → Stage k F
  | 0 => S
  | n + 1 => (iter n).next

theorem mem_iff (fin : ∀ s : Finset (F ⟶ E), ∃ (a : E ⟶ F) (b : F ⟶ E), ∀ v ∈ s, v ≫ a ≫ b = v) (x) :
    x ∈ S.Z E ↔ x ∈ Set.range (S.d E) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := exists_support x
    obtain ⟨a, b, e⟩ := fin s
    exact ⟨gen k ⟨_, S.stable a x h⟩ b, by simp [d, hs _ e]⟩
  · rintro ⟨y, rfl⟩
    induction y using Fr.ind with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | gen c b v => rw [map_smul, d, ev_gen]; exact Submodule.smul_mem _ _ (S.stable _ _ b.2)
end Stage

theorem nonempty_res (T : 𝒯 ⥤ ModuleCat.{0} k)
    (fin : ∀ E (s : Finset (F ⟶ E)), ∃ (a : E ⟶ F) (b : F ⟶ E), ∀ v ∈ s, v ≫ a ≫ b = v)
    (span : ∀ E (N : Submodule k (T.obj E)), (∀ (v : F ⟶ E) t, T.map v t ∈ N) → ∀ x, x ∈ N) : Nonempty (Res F T) := by
  let ε (E) : Fr k (T.obj F) (F ⟶ E) →ₗ[k] T.obj E := ev k fun t v => T.map v t
  have nat {E E'} (f : E ⟶ E') (x) : ε E' (fmap f x) = T.map f (ε E x) := by
    induction x using Fr.ind with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | gen c b v => simp [ε]
  let S : Stage k F := ⟨T.obj F, fun E => LinearMap.ker (ε E), fun f x h => by
    rw [LinearMap.mem_ker] at h ⊢; rw [nat, h, map_zero]⟩
  exact ⟨fun n => (S.iter n).B, fun n => (S.iter n).d, ε, fun n _ _ => (S.iter n).d_nat, nat,
    fun E => span E (LinearMap.range (ε E)) fun v t => ⟨gen k t v, ev_gen ..⟩,
    fun E => S.mem_iff (fin E), fun n E => (S.iter (n + 1)).mem_iff (fin E)⟩

end ArtinAllFields.GammaSpaceModel.Witt
