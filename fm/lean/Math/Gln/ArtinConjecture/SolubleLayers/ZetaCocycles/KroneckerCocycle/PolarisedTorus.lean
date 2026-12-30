import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.LocalParameters
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' : (J → ℂ) → ℂ} {U U' : Set (J → ℂ)} {G : (J → ℂ) → ℂ}

theorem IsPol.isReg_iff (h : IsPol L H) (hθ : θ ∈ theta L H) :
    IsReg L {z | θ z ≠ 0} G ↔ ∃ m : ℕ, ∃ θ₁ ∈ theta L (m • H), ∀ z, θ z ≠ 0 → G z = θ₁ z / θ z ^ m :=
  Variety.isReg_iff h hθ

theorem IsPol.nullstellensatz (h : IsPol L H) (hθ : θ ∈ theta L H) {I : Type} (H' : I → Matrix J J ℂ)
    (θ' : I → (J → ℂ) → ℂ) (h' : ∀ i, IsPol L (H' i) ∧ θ' i ∈ theta L (H' i)) (hz : ∀ z, θ z ≠ 0 → ∃ i, θ' i z ≠ 0) :
    ∃ (m : ℕ) (s : Finset I) (g : I → (J → ℂ) → ℂ), (∀ i, g i ∈ theta L (m • H - H' i)) ∧
      θ ^ m = ∑ i ∈ s, g i * θ' i :=
  Variety.nullstellensatz h hθ H' θ' h' hz

theorem IsAff.finite_subcover {I : Type} {U : I → Set (J → ℂ)} (h : ∀ i, IsAff L (U i)) :
    ∃ s : Finset I, ⋃ i ∈ s, U i = ⋃ i, U i :=
  Variety.finite_subcover h

theorem IsAff.finiteType (h : IsAff L U) : Algebra.FiniteType ℂ (regRing L U) :=
  Variety.finiteType h

theorem IsAff.points (h : IsAff L U) (f : regRing L U →ₐ[ℂ] ℂ) : ∃ z : U, ∀ G, f G = G.1 z :=
  Variety.points h f

theorem IsPol.exists_aff (h : IsPol L H) (A B : Finset (J → ℂ)) (hAB : ∀ a ∈ A, ∀ b ∈ B, a - b ∉ L) :
    ∃ U, IsAff L U ∧ (∀ a ∈ A, a ∈ U) ∧ ∀ b ∈ B, b ∉ U :=
  Variety.exists_aff h A B hAB

theorem IsAff.jets (h : IsAff L U) (A : Finset (J → ℂ)) (hA : ∀ a ∈ A, a ∈ U) (hd : ∀ a ∈ A, ∀ b ∈ A, a - b ∈ L → a = b)
    (g : (J → ℂ) → (J → ℂ) → ℂ) (hg : ∀ a ∈ A, AnalyticAt ℂ (g a) a) (r : ℕ) :
    ∃ G, IsReg L U G ∧ ∀ a ∈ A, (G - g a) =O[𝓝 a] fun z => ‖z - a‖ ^ r :=
  Variety.jets h A hA hd g hg r

theorem IsAff.mem_pow (h : IsAff L U) (x : U) (r : ℕ) (g : regRing L U) (hg : ∀ z : U, g.1 z = G z)
    (ho : G =O[𝓝 x.1] fun z => ‖z - x‖ ^ r) :
    g ∈ RingHom.ker ((Pi.evalAlgHom ℂ _ x).comp (regRing L U).val) ^ r :=
  Variety.mem_pow h x r g hg ho

end ArtinSoluble.Z.K
