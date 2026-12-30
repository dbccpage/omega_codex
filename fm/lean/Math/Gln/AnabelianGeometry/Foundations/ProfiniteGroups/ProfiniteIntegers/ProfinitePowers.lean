import Mathlib

namespace PadicSections
namespace G

def ProfiniteInteger : Type :=
  {a : ∀ n : ℕ+, ZMod n // ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (a n) = a m}

namespace ProfiniteInteger

def ofNat (k : ℕ) : ProfiniteInteger := ⟨fun n => (k : ZMod n), fun m n h => by simp⟩

def zero : ProfiniteInteger := ofNat 0

def one : ProfiniteInteger := ofNat 1

def add (a b : ProfiniteInteger) : ProfiniteInteger := ⟨fun n => a.1 n + b.1 n, fun m n h => by
  show ZMod.castHom h (ZMod m) (a.1 n + b.1 n) = _
  rw [map_add, a.2 m n h, b.2 m n h]⟩

def mul (a b : ProfiniteInteger) : ProfiniteInteger := ⟨fun n => a.1 n * b.1 n, fun m n h => by
  show ZMod.castHom h (ZMod m) (a.1 n * b.1 n) = _
  rw [map_mul, a.2 m n h, b.2 m n h]⟩

def res (a : ProfiniteInteger) (n : ℕ+) : ZMod n := a.1 n

end ProfiniteInteger

def IsOpenNormalSubgroup {G : Type} [Group G] [TopologicalSpace G] (N : Subgroup G) : Prop :=
  IsOpen (N : Set G) ∧ N.Normal

def IsProfinitePow {G : Type} [Group G] [TopologicalSpace G] (x : G) (a : ProfiniteInteger) (y : G) : Prop :=
  ∀ N : Subgroup G, IsOpenNormalSubgroup N → ∀ hN : 0 < N.index,
    ∃ k : ℕ, (k : ZMod N.index) = a.1 ⟨N.index, hN⟩ ∧ y⁻¹ * x ^ k ∈ N

end G
end PadicSections
