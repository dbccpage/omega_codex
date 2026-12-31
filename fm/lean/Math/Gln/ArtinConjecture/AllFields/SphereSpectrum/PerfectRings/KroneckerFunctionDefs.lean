import Mathlib
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology

class Tate (U : Type) [AddCommGroup U] [TopologicalSpace U] : Prop extends IsTopologicalAddGroup U, T2Space U where
  small : ∀ N ∈ 𝓝 (0 : U), ∃ L : OpenAddSubgroup U, (L : Set U) ⊆ N
  large : ∀ C : Set U, IsCompact C → ∃ L : OpenAddSubgroup U, IsCompact (L : Set U) ∧ C ⊆ L

structure IsLine (p : ℕ) (E 𝔟 : Type) [Field E] [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [One 𝔟] : Prop where
  dense : DenseRange fun a : E => a • (1 : 𝔟)
  lattice : ∃ L : OpenAddSubgroup 𝔟, IsCompact (L : Set 𝔟) ∧ 1 ∈ L ∧ (∀ z ∈ L, p • z ≠ 1) ∧ ∀ y ∈ L, ∃ i : ℤ, ∃ z ∈ L, y = i • 1 + p • z
  fg : ∀ L : OpenAddSubgroup 𝔟, ∃ s : Finset 𝔟, (s : Set 𝔟) ⊆ (L : Set 𝔟) ∩ Set.range (fun a : E => a • (1 : 𝔟)) ∧ closure (AddSubgroup.closure (s : Set 𝔟) : Set 𝔟) ∈ 𝓝 0

section
variable {U k : Type} [AddCommGroup U] [TopologicalSpace U] [Field k] [TopologicalSpace k]

structure IsSch (φ : U → k) : Prop where
  cont : Continuous φ
  supp : HasCompactSupport φ

def dif (t : U) (φ : U → k) (y : U) : k := φ (y + t) - φ y

structure IsTrace {E : Type} [Field E] [Module E U] [One U] (β : E → (U → k) →ₗ[k] k) : Prop where
  add : ∀ a a' φ, IsSch φ → β (a + a') φ = β a φ + β a' fun y => φ (y + a • 1)
  ne : ∃ (a : E) (φ : _), IsSch φ ∧ dif (a • 1) φ = 0 ∧ β a φ ≠ 0
end

variable (p : ℕ) (E 𝔞 𝔟 k : Type) [Field E] [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [One 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [One 𝔟] [Field k] [TopologicalSpace k]

structure KernelData where
  μ : (𝔞 × 𝔟 → k) →ₗ[k] k
  α : E → (𝔞 → k) →ₗ[k] k
  β : E → (𝔟 → k) →ₗ[k] k

variable {E 𝔞 𝔟 k} in
def KernelData.Θ (D : KernelData E 𝔞 𝔟 k) (b a : E) (φ : 𝔞 × 𝔟 → k) : k :=
  D.μ (dif (b • 1, 0) (dif (0, a • 1) φ)) + D.α b (fun x => dif (0, a • 1) φ (x, 0)) + D.β a fun l => dif (b • 1, 0) φ (0, l)

structure Kernel extends KernelData E 𝔞 𝔟 k where
  line𝔞 : IsLine p E 𝔞
  line𝔟 : IsLine p E 𝔟
  trα : IsTrace α
  trβ : IsTrace β
  scal : ∀ γ : E, γ ≠ 0 → ∃ c : k, ∀ b a φ, IsSch φ →
    toKernelData.Θ b a (fun y => φ (γ⁻¹ • y.1, γ • y.2)) = c * toKernelData.Θ (γ⁻¹ * b) (γ * a) φ
  fay_identity : ∀ (a₁ a₂ a₃ : E) (φ : (𝔞 × 𝔟) × 𝔞 × 𝔟 → k), IsSch φ →
    (toKernelData.Θ 1 a₁ fun y => toKernelData.Θ 1 a₂ fun z => dif ((1, 0), -1, 0) (dif ((0, a₃ • 1), 0, a₃ • 1) φ) (y, z)) =
    (toKernelData.Θ 1 a₁ fun y => toKernelData.Θ 1 a₃ fun z => dif ((1, 0), 0) (dif (0, 0, a₂ • 1) φ) ((y.1, y.2 + z.2), z.1 - y.1, z.2)) +
    toKernelData.Θ 1 a₃ fun y => toKernelData.Θ (-1) a₂ fun z => dif (0, 1, 0) (dif ((0, a₁ • 1), 0) φ) ((y.1 - z.1, y.2), z.1, y.2 + z.2)

end ArtinAllFields.SphereSpectrum.PerfectRings
