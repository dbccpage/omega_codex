import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.Lefschetz
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' : (J → ℂ) → ℂ}

theorem IsPol.finite (h : IsPol L H) : FiniteDimensional ℂ (theta L H) := Th.finite h

theorem IsPol.finrank_smul (h : IsPol L H) {m : ℕ} (hm : m ≠ 0) :
    Module.finrank ℂ (theta L (m • H)) = m ^ Fintype.card J * Module.finrank ℂ (theta L H) := Th.finrank_smul h hm

theorem IsPol.ne_bot (h : IsPol L H) : theta L H ≠ ⊥ := Th.ne_bot h

theorem IsPol.irreducible (h : IsPol L H) {S : Submodule ℂ ((J → ℂ) → ℂ)} (hS : S ≤ theta L H) (h0 : S ≠ ⊥)
    (hs : ∀ a, (∀ b ∈ L, ∃ m : ℤ, (herm H a b).im = m) → ∀ θ ∈ S, shift H a θ ∈ S) : S = theta L H := 
  Th.irreducible h hS h0 fun a ha => hs a (Th.mem_dual.1 ha)

theorem IsPol.exists_ne_zero (h : IsPol L H) (z : J → ℂ) : ∃ θ ∈ theta L H, θ z ≠ 0 := Th.exists_ne_zero h z

theorem IsPol.mul_eq (h : IsPol L H) : theta L (4 • H) * theta L (4 • H) = theta L (8 • H) := by
  simpa only [smul_smul, Nat.reduceMul] using Th.mul_eq (h.nsmul two_ne_zero)

theorem IsPol.tensor (h : IsPol L H) : ∃ (r : ℕ) (x : Fin r → J → ℂ) (b : Fin r → (J → ℂ) → ℂ),
    (∀ i, (∃ e : ℕ, 2 ^ e • x i ∈ L) ∧ b i ∈ theta L H) ∧ (∀ i j, normalisedValue H (b i) (x j) = if i = j then 1 else 0) ∧
      ∀ θ ∈ theta L H, θ = ∑ i, normalisedValue H θ (x i) • b i := ⟨_, Th.tensor h (Th.dense_pow h.lat one_lt_two)⟩

theorem IsPol.separate (h : IsPol L H) {z w : J → ℂ} (hz : z - w ∉ L) :
    ∃ θ ∈ theta L (4 • H), θ z ≠ 0 ∧ θ w = 0 := by
  simpa only [smul_smul, Nat.reduceMul] using Th.separate (h.nsmul two_ne_zero) hz

theorem IsPol.tangent (h : IsPol L H) (z : J → ℂ) (l : (J → ℂ) →L[ℂ] ℂ) :
    ∃ θ ∈ theta L (4 • H), θ z = 0 ∧ fderiv ℂ θ z = l := Th.tangent h z l

end ArtinSoluble.Z.K
