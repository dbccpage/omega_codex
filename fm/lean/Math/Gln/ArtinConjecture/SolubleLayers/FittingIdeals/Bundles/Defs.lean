import Mathlib

namespace ArtinSoluble.R

namespace Bundle

variable {R : Type} [CommRing R] (S : Type) [Semiring S] {I G : Type} [Group G]
variable {M M' : Type} [AddCommGroup M] [AddCommGroup M']

structure IsFn (N : Subgroup G) (Q : Finset I) (v : I → G → M) : Prop where
  supp : ∀ i ∉ Q, ∀ g, v i g = 0
  inv : ∀ i g, ∀ n ∈ N, v i (g * n) = v i g

def fn (N : Subgroup G) (Q : Finset I) (M : Type) [AddCommGroup M] [Module S M] :
    Submodule S (I → G → M) where
  carrier := {v | IsFn N Q v}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  add_mem' {a b} ha hb := ⟨fun i hi g => by simp [ha.supp i hi, hb.supp i hi],
    fun i g n hn => by simp [ha.inv i g n hn, hb.inv i g n hn]⟩
  smul_mem' r a ha := ⟨fun i hi g => by simp [ha.supp i hi], fun i g n hn => by simp [ha.inv i g n hn]⟩

def act (g : G) (v : I → G → M) : I → G → M := fun i h => v i (g⁻¹ * h)

def rep (I G M : Type) [Group G] [AddCommGroup M] [Module S M] : Representation S G (I → G → M) where
  toFun g := { toFun := act g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun v => funext₂ fun i h => congrArg (v i) (by simp)
  map_mul' a b := LinearMap.ext fun v => funext₂ fun i h => congrArg (v i) (by simp [mul_assoc])

def push (φ : M → M') (v : I → G → M) : I → G → M' := fun i g => φ (v i g)

def tens [Module R M] (w : I → G → R) (x : M) : I → G → M := fun i g => w i g • x

open Classical in
noncomputable def cut (Q : Finset I) (v : I → G → M) : I → G → M := fun i g => if i ∈ Q then v i g else 0

structure Lives (u : R) (m : ℕ) (T : Submonoid R) (M : Type) [AddCommGroup M] [Module R M] : Prop where
  kill : ∀ x : M, u ^ m • x = 0
  bij : ∀ t ∈ T, Function.Bijective fun x : M => t • x

end Bundle

open Bundle in
structure Bundle {R : Type} [CommRing R] (u : R) (P G : Type) [Group G] where
  lat : Finset P → ℕ → Submodule R (P ⊕ P → G → R)
  act_mem : ∀ Q m g, ∀ w ∈ lat Q m, act g w ∈ lat Q m
  anti : ∀ Q, Antitone (lat Q)
  pow_mem : ∀ Q m w, u ^ m • w ∈ lat Q m

namespace Bundle

variable {R : Type} [CommRing R] {u : R} {P G : Type} [Group G]

instance : Preorder (Bundle u P G) := Preorder.lift lat

inductive Mem (W : Bundle u P G) (N : Subgroup G) (Q : Finset P) {M : Type} [AddCommGroup M] [Module R M] :
    (P ⊕ P → G → M) → Prop
  | zero : Mem W N Q 0
  | add {a b} : Mem W N Q a → Mem W N Q b → Mem W N Q (a + b)
  | tens {m w} {x : M} : w ∈ W.lat Q m → IsFn N (Q.disjSum Q) w → u ^ m • x = 0 → Mem W N Q (tens w x)

theorem Mem.push {W : Bundle u P G} {N Q} {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] {v : P ⊕ P → G → M} (h : W.Mem N Q v) (φ : M →ₗ[R] M') : W.Mem N Q (push φ v) := by
  induction h with
  | zero => convert Mem.zero (W := W) (N := N) (Q := Q) (M := M'); funext i g; simp [Bundle.push]
  | add _ _ ha hb => convert ha.add hb; funext i g; simp [Bundle.push]
  | @tens m w x h1 h2 h3 =>
    convert Mem.tens (x := φ x) h1 h2 (by rw [← map_smul, h3, map_zero])
    funext i g; simp [Bundle.push, Bundle.tens]

variable (W : Bundle u P G)

def sec (S : Type) [Semiring S] (N : Subgroup G) (Q : Finset P) (M : Type) [AddCommGroup M] [Module R M]
    [Module S M] [SMulCommClass S R M] : Submodule S (P ⊕ P → G → M) where
  carrier := {v | W.Mem N Q v}
  zero_mem' := Mem.zero
  add_mem' := Mem.add
  smul_mem' s _ h := Mem.push h (DistribSMul.toLinearMap R M s)

structure IsProj (B N : Subgroup G) (Q : Finset P) (m : ℕ) (t : R)
    (E : Module.End R (P ⊕ P → G → R)) : Prop where
  isFn : ∀ w, IsFn N (Q.disjSum Q) (E w)
  mem : ∀ w, E w ∈ W.lat Q m
  equiv : ∀ w, IsFn N (Q.disjSum Q) w → ∀ g ∈ B, E (act g w) = act g (E w)
  fix : ∀ k ≤ m, ∀ w ∈ W.lat Q k, IsFn N (Q.disjSum Q) w → ∀ i g, u ^ k ∣ E w i g - t * w i g

structure SplitOn (B N : Subgroup G) (Q : Finset P) (T : Submonoid R) : Prop where
  finiteIndex : N.FiniteIndex
  out : ∀ m, ∃ t ∈ T, ∃ E, W.IsProj B N Q m t E

structure EnlargeOn (N : Subgroup G) (Q Q' : Finset P) (T : Submonoid R) : Prop where
  subset : Q ⊆ Q'
  split : W.SplitOn ⊥ N Q T
  onto : ∀ m (φ : P → G → R), IsFn N Q' φ → ∃ t ∈ T, ∃ w ∈ W.lat Q' m, IsFn N (Q'.disjSum Q') w ∧
    ∀ q ∉ Q, ∀ g, w (.inl q) g = t * φ q g
  lift : ∀ m, ∀ w ∈ W.lat Q m, IsFn N (Q.disjSum Q) w → ∃ t ∈ T, ∃ w' ∈ W.lat Q' m,
    IsFn N (Q'.disjSum Q') w' ∧ (∀ q ∉ Q, ∀ g, w' (.inl q) g = 0) ∧ cut (Q.disjSum Q) w' = t • w
  cut_mem : ∀ m, ∀ w ∈ W.lat Q' m, IsFn N (Q'.disjSum Q') w → (∀ q ∉ Q, ∀ g, w (.inl q) g = 0) →
    cut (Q.disjSum Q) w ∈ W.lat Q m
  inj : ∀ m, ∀ w ∈ W.lat Q' m, IsFn N (Q'.disjSum Q') w → (∀ q ∉ Q, ∀ g, w (.inl q) g = 0) →
    (∀ i ∈ Q.disjSum Q, ∀ g, u ^ m ∣ w i g) → ∀ i g, u ^ m ∣ w i g

end Bundle

end ArtinSoluble.R
