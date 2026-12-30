import Mathlib
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces

structure Cx (X A : Type) [AddCommGroup A] where
  d : A →+ A
  deg : ℤ → AddSubgroup A
  reg : X → AddSubgroup A
  null : X → AddSubgroup A
  cut : Set X → A →+ A

namespace Cx
variable {X Y A : Type} [TopologicalSpace X] [AddCommGroup A] (𝒞 : Cx X A)

structure IsSoft : Prop where
  d_d : ∀ a, 𝒞.d (𝒞.d a) = 0
  deg_neg : ∀ k < 0, 𝒞.deg k = ⊥
  d_deg : ∀ k, ∀ a ∈ 𝒞.deg k, 𝒞.d a ∈ 𝒞.deg (k + 1)
  d_reg : ∀ x, ∀ a ∈ 𝒞.reg x, 𝒞.d a ∈ 𝒞.reg x
  d_null : ∀ x, ∀ a ∈ 𝒞.null x, 𝒞.d a ∈ 𝒞.null x
  le : ∀ x, 𝒞.null x ≤ 𝒞.reg x
  isOpen_reg : ∀ k, ∀ a ∈ 𝒞.deg k, IsOpen {x | a ∈ 𝒞.reg x}
  isOpen_null : ∀ k, ∀ a ∈ 𝒞.deg k, IsOpen {x | a ∈ 𝒞.null x}
  cut_deg : ∀ S k, ∀ a ∈ 𝒞.deg k, 𝒞.cut S a ∈ 𝒞.deg k
  cut_reg : ∀ S x, ∀ a ∈ 𝒞.reg x, 𝒞.cut S a ∈ 𝒞.reg x
  cut_null : ∀ S x, ∀ a ∈ 𝒞.null x, 𝒞.cut S a ∈ 𝒞.null x
  cut_out : ∀ S x a, x ∉ closure S → 𝒞.cut S a ∈ 𝒞.null x
  cut_compl : ∀ S a, 𝒞.cut S a + 𝒞.cut Sᶜ a = a

def NullOn (Z : Set X) (a : A) : Prop := ∀ x ∈ Z, a ∈ 𝒞.null x

structure Chain (Z : Set X) (k : ℤ) (a : A) : Prop where
  deg : a ∈ 𝒞.deg k
  reg : ∀ x ∈ Z, a ∈ 𝒞.reg x
  supp : ∃ K ⊆ Z, IsCompact K ∧ 𝒞.NullOn (Z \ K) a

structure Closed (Z : Set X) (k : ℤ) (a : A) : Prop extends 𝒞.Chain Z k a where
  closed : 𝒞.NullOn Z (𝒞.d a)

structure Cocycle (Z : Set X) (k : ℤ) (a : A) : Prop where
  deg : a ∈ 𝒞.deg k
  reg : ∀ x ∈ Z, a ∈ 𝒞.reg x
  closed : 𝒞.NullOn Z (𝒞.d a)

structure Exact (Z : Set X) (k : ℤ) (a : A) : Prop where
  deg : a ∈ 𝒞.deg k
  prim : ∃ b, 𝒞.Chain Z (k - 1) b ∧ 𝒞.NullOn Z (a - 𝒞.d b)

def Vanishes (Z : Set X) (k : ℤ) : Prop := ∀ a, 𝒞.Closed Z k a → 𝒞.Exact Z k a

structure Bij {B : Type} [TopologicalSpace Y] [AddCommGroup B] (𝒟 : Cx Y B) (T : A → B) (Z : Set X) (k : ℤ) (Z' : Set Y) (k' : ℤ) : Prop where
  closed : ∀ a, 𝒞.Closed Z k a → 𝒟.Closed Z' k' (T a)
  exact : ∀ a, 𝒞.Closed Z k a → (𝒟.Exact Z' k' (T a) ↔ 𝒞.Exact Z k a)
  surj : ∀ b, 𝒟.Closed Z' k' b → ∃ a, 𝒞.Closed Z k a ∧ 𝒟.Exact Z' k' (b - T a)
end Cx
end ArtinSoluble.L.BerkovichSpaces
