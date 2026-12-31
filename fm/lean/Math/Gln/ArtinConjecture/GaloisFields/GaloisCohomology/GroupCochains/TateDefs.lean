import Mathlib

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TTate
open Classical

section Coch
variable {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]

variable (G M) in
abbrev Coch (n : ℕ) : Type := (Fin n → G) → M

def face {n : ℕ} (g : Fin (n + 1) → G) (i : Fin n) : Fin n → G := fun j =>
  if j.val < i.val then g j.castSucc else if j.val = i.val then g j.castSucc * g j.succ else g j.succ

def d (n : ℕ) (f : Coch G M n) : Coch G M (n + 1) := fun g =>
  g 0 • f (fun j => g j.succ) + ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • f (face g i) +
    (-1 : ℤ) ^ (n + 1) • f (fun j => g j.castSucc)

def IsCocycle {n : ℕ} (f : Coch G M n) : Prop := d n f = 0

def IsCobound : {n : ℕ} → Coch G M n → Prop
  | 0, f => f = 0
  | n + 1, f => ∃ b : Coch G M n, d n b = f

def Cohom {n : ℕ} (f f' : Coch G M n) : Prop := IsCobound (f - f')

def res {H : Type} [Group H] (φ : H →* G) {n : ℕ} (f : Coch G M n) : (Fin n → H) → M := fun h => f (φ ∘ h)

def push {M' : Type} [AddCommGroup M'] [DistribMulAction G M'] (e : M →+ M') {n : ℕ} (f : Coch G M n) : Coch G M' n :=
  fun g => e (f g)

def cup {M' M'' : Type} [AddCommGroup M'] [DistribMulAction G M'] [AddCommGroup M''] [DistribMulAction G M'']
    (β : M →+ M' →+ M'') {a b : ℕ} (f : Coch G M a) (f' : Coch G M' b) : Coch G M'' (a + b) := fun g =>
  β (f fun j => g (Fin.castAdd b j)) ((List.ofFn fun j : Fin a => g (Fin.castAdd b j)).prod • f' fun j => g (Fin.natAdd a j))

def Equivariant {M' M'' : Type} [AddCommGroup M'] [DistribMulAction G M'] [AddCommGroup M''] [DistribMulAction G M'']
    (β : M →+ M' →+ M'') : Prop := ∀ (s : G) x y, β (s • x) (s • y) = s • β x y

end Coch

section Cyclic
variable {C : Type} [Group C]

def idx (c : C) (N : ℕ) (x : C) : ℕ := if h : ∃ a, a < N ∧ c ^ a = x then Nat.find h else 0

def carry (c : C) (N : ℕ) (x y : C) : ℤ := if N ≤ idx c N x + idx c N y then 1 else 0

variable {M : Type} [AddCommGroup M] [DistribMulAction C M]

def uPow (c : C) (N j : ℕ) (m : M) : Coch C M (2 * j) := fun a =>
  (∏ i : Fin j, carry c N (a ⟨2 * i.val, by omega⟩) (a ⟨2 * i.val + 1, by omega⟩)) • m

structure IsGen (c : C) (N : ℕ) : Prop where
  pos : 0 < N
  order : orderOf c = N
  gen : ∀ x : C, ∃ a, c ^ a = x

end Cyclic

section Profinite
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [DistribMulAction G M]

def Smooth (M : Type) [AddCommGroup M] [DistribMulAction G M] : Prop := ∀ m : M, IsOpen {s : G | s • m = m}

def IsCont {n : ℕ} (f : Coch G M n) : Prop := IsLocallyConstant f

def IsContCocycle {n : ℕ} (f : Coch G M n) : Prop := IsCont f ∧ IsCocycle f

def ContCohom : {n : ℕ} → Coch G M n → Coch G M n → Prop
  | 0, f, f' => f = f'
  | n + 1, f, f' => ∃ b : Coch G M n, IsCont b ∧ d n b = f - f'

end Profinite
end ArtinGalois.TTate
