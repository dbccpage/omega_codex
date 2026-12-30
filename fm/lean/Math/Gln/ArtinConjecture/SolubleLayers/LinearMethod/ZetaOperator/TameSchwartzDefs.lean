import Mathlib
noncomputable section
open Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
variable {k V A : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup A]

structure IsLattice (L : AddSubgroup V) : Prop where
  fg : L.FG
  full : ∀ x, ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ L

def away (m : ℕ) (L : AddSubgroup V) : AddSubgroup V where
  carrier := {x | ∃ n : ℕ, m ^ n • x ∈ L}
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, h⟩ => ⟨n, by simpa using h⟩
  add_mem' := fun ⟨n, h⟩ ⟨n', h'⟩ => ⟨n + n', by
    rw [smul_add, pow_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact nsmul_mem h _) (by rw [mul_smul]; exact nsmul_mem h' _)⟩

structure IsTame (m : ℕ) (φ : V → A) : Prop where
  supp : ∃ L, IsLattice L ∧ ∀ x, φ x ≠ 0 → x ∈ away m L
  per : ∃ L, IsLattice L ∧ ∀ a ∈ away m L, Function.Periodic φ a

def Miss (c : ℕ) (U : Submodule k V) (φ : V → A) : Prop := ∃ L, IsLattice L ∧ ∀ u ∈ U, ∀ a ∈ away c L, φ (u + a) = 0

def Kill (c : ℕ) (U : Submodule k V) (φ : V → A) : Prop := ∃ (r n : ℕ) (u : Fin n → V),
  (∀ i, u i ∈ U ∧ Function.Periodic φ (c ^ r • u i)) ∧ ∀ x, ∑ a : Fin n → Fin (c ^ r), φ (x + ∑ i, (a i : ℕ) • u i) = 0

structure Cut (p : ℕ) where
  (c d : ℕ)
  dvd : c ∣ d
  coprime : ¬ p ∣ d

instance {p : ℕ} : Preorder (Cut p) where
  le a b := a.c ∣ b.c ∧ b.d ∣ a.d
  le_refl _ := ⟨dvd_rfl, dvd_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩

structure Good {p : ℕ} (𝔠 : Cut p) (𝒰 : Set (Submodule k V)) (φ : V → A) : Prop where
  tame : IsTame p φ
  origin : Miss 𝔠.d (⊥ : Submodule k V) φ
  miss : ∀ U ∈ 𝒰, Miss 𝔠.d U φ
  kill : ∀ 𝒯 ⊆ 𝒰, sInf 𝒯 ≠ ⊥ → Kill 𝔠.c (sInf 𝒯) φ

def subs {I : Type} (U : I → Submodule k V) (t : List I) : Set (Submodule k V) := U '' {i | i ∈ t}

structure IsThetaAdmissible (m : ℕ) (𝒰 : Set (Submodule k V)) (φ : V → A) : Prop where
  tame : IsTame m φ
  origin : φ 0 = 0
  miss : ∀ U ∈ 𝒰, ∀ u ∈ U, φ u = 0
  kill : ∀ 𝒯 ⊆ 𝒰, sInf 𝒯 ≠ ⊥ → ∃ c ≠ 0, Kill c (sInf 𝒯) φ

abbrev IsDiv (m : ℕ) (φ : k → A) : Prop := IsThetaAdmissible m (∅ : Set (Submodule k k)) φ

def dil [NumberField k] (b : FiniteAdeleRing (𝓞 k) k) (φ : V → A) (x : V) : A :=
  Classical.epsilon fun a => ∀ᶠ y : k in (𝓝 b).comap (algebraMap k _), φ (y • x) = a

def extend {R : Type} [CommRing R] {p : ℕ} (𝔠 : Cut p) (𝒰 : Set (Submodule k V)) (f : (V → ℤ) → R) (φ : V → R) : R :=
  Classical.epsilon fun y => ∀ (n : ℕ) (ψ : Fin n → V → ℤ) (r : Fin n → R), (∀ i, Good 𝔠 𝒰 (ψ i)) →
    (∀ x, φ x = ∑ i, ψ i x * r i) → y = ∑ i, f (ψ i) * r i

end ArtinSoluble.L.Op
