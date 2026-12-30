import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.TateConductor
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence

def PairMapSt : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (L : Lam x n) (σ₁ σ₂ : LocalCorrespondence.Irr x n) (T : σ₁.V →ₗ[ℂ] (x.G n → L.V))
  (B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ), 1 ≤ n → Function.Injective T → Set.range T = cIndSet L →
  (∀ g a h, T (σ₁.π g a) h = T a (h * g)) → B ≠ 0 → (∀ g a b, B (σ₁.π g a) (σ₂.π g b) = B a b) →
  ∃ T₂ : σ₂.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V), Function.Injective T₂ ∧
    (∀ g b h, T₂ (σ₂.π g b) h = T₂ b (h * g)) ∧
    (∀ b, ∀ k ∈ CenterMulIntegralPoints x n, ∀ g, T₂ b (k * g) = (T₂ b g).comp (L.ρ k⁻¹)) ∧
    (∀ b, ∃ (ϖ : x.Kˣ) (m : ℕ), RamanujanSelberg.Unif x.v ϖ ∧ ∀ (X : IntegralLocalMatrix x n) (h g : x.G n), InCongruenceSubgroup₂ ϖ m X h → T₂ b (g * h) = T₂ b g) ∧
    ∀ (a : σ₁.V) (b : σ₂.V) (C : Finset (x.G n)), (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) →
      (∀ g, T a g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) → B a b = ∑ c ∈ C, T₂ b c (T a c)
def CSuppSt : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (σ₁ : LocalCorrespondence.Irr x n) (T : σ₁.V →ₗ[ℂ] (x.G n → L.V))
  (lam : σ₁.V →ₗ[ℂ] ℂ) (m : ℕ), 1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β →
  Function.Injective T → Set.range T = cIndSet L → (∀ g a h, T (σ₁.π g a) h = T a (h * g)) →
  (∀ (X : IntegralLocalMatrix x n) (h : x.G n), InCongruenceSubgroup₂ ϖ m X h → ∀ a, lam (σ₁.π h a) = lam a) →
  ∃ C : Finset (x.G n), ∀ (g : x.G n) (a : σ₁.V), (∀ h, T a h ≠ 0 → h ∈ CenterMulIntegralPoints x n) → lam (σ₁.π g⁻¹ a) ≠ 0 →
    ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c
def IrrDSt : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (S : Set (x.G n → Module.Dual ℂ L.V)),
  1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β →
  S ⊆ cIndDSet L → (∃ f ∈ S, f ≠ 0) → (∀ f ∈ S, ∀ f' ∈ S, f + f' ∈ S) → (∀ (c : ℂ), ∀ f ∈ S, c • f ∈ S) →
  (∀ f ∈ S, ∀ h : x.G n, (fun g => f (g * h)) ∈ S) → S = cIndDSet L

def D4PairMap : Prop := PairMapSt
def CompactSupportOfMackey : Prop := OnlyCenterCompactIntertwines → MackeyCompactInductionSupercuspidal → CSuppSt
def D4IrrD : Prop := MackeyCompactInductionSupercuspidal → IrrDSt
def D4PairJoin : Prop := PairMapSt → CSuppSt → IrrDSt → PairCIndSt
end ArtinGalois.EllipticWhittakerLocal
