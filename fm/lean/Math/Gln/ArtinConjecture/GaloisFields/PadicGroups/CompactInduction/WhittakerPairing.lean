import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence

def cIndDSet {x : LocalCorrespondence.LF} {n : ℕ} (L : Lam x n) : Set (x.G n → Module.Dual ℂ L.V) :=
  {f | (∀ k ∈ CenterMulIntegralPoints x n, ∀ g, f (k * g) = (f g).comp (L.ρ k⁻¹)) ∧
    (∃ C : Finset (x.G n), ∀ g, f g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) ∧
    ∃ (ϖ : x.Kˣ) (m : ℕ), RamanujanSelberg.Unif x.v ϖ ∧ ∀ (X : IntegralLocalMatrix x n) (h : x.G n) (g : x.G n), InCongruenceSubgroup₂ ϖ m X h → f (g * h) = f g}
def IsUpperUnitriangularLocal {x : LocalCorrespondence.LF} {n : ℕ} (u : x.G n) : Prop := u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1
def superdiagonalCharacter {x : LocalCorrespondence.LF} {n : ℕ} (ψ : AddChar x.K Circle) (u : x.G n) : ℂ :=
  (ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0) : ℂ)

def PairCIndSt : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (σ₁ σ₂ : LocalCorrespondence.Irr x n) (T : σ₁.V →ₗ[ℂ] (x.G n → L.V))
  (B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ), 1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly →
  L.Has e ϖ ψ₀ β → Function.Injective T → Set.range T = cIndSet L → (∀ g a h, T (σ₁.π g a) h = T a (h * g)) →
  B ≠ 0 → (∀ g a b, B (σ₁.π g a) (σ₂.π g b) = B a b) →
  ∃ T₂ : σ₂.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V), Function.Injective T₂ ∧ Set.range T₂ = cIndDSet L ∧
    (∀ g b h, T₂ (σ₂.π g b) h = T₂ b (h * g)) ∧
    ∀ (a : σ₁.V) (b : σ₂.V) (C : Finset (x.G n)), (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) →
      (∀ g, T a g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) → B a b = ∑ c ∈ C, T₂ b c (T a c)

def CompactInductionWhittakerVector : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (σ : LocalCorrespondence.Irr x n) (T : σ.V →ₗ[ℂ] (x.G n → L.V)),
  1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β → PsiUnr D.ψ →
  Function.Injective T → Set.range T = cIndSet L → (∀ g a h, T (σ.π g a) h = T a (h * g)) →
  ∃ (t : x.G n) (Λ₁ : σ.V →ₗ[ℂ] ℂ) (v₁ : σ.V) (a : L.V) (P : Module.Dual ℂ L.V),
    (∃ d : Fin n → x.Kˣ, t.val = Matrix.diagonal (fun i => (d i : x.K)) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n), ‖((d i : x.K) / (d ⟨i.val + 1, hi⟩ : x.K))‖ = (x.q : ℝ) ^ e) ∧
    IsWhittakerFunctional D.ψ σ Λ₁ ∧ Λ₁ v₁ = 1 ∧ (∀ h, T v₁ h ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, h = k * t⁻¹) ∧ T v₁ t⁻¹ = a ∧ P a = 1 ∧
    (∀ u : x.G n, IsUpperUnitriangularLocal u → (∀ i j, ‖(t⁻¹ * u * t).val i j‖ ≤ 1) →
      L.ρ (t⁻¹ * u * t) a = superdiagonalCharacter D.ψ u • a ∧ ∀ v, P (L.ρ (t⁻¹ * u * t) v) = superdiagonalCharacter D.ψ u * P v) ∧
    ∀ (X : Matrix (Fin n) (Fin n) x.K) (g : x.G n), (∀ i j, ‖X i j‖ ≤ 1) →
      g.val = t.val * (1 + ((ϖ : x.K) ^ e) • X) * (t⁻¹).val → σ.π g v₁ = v₁
def DualCompactInductionWhittakerVector : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (σ₂ : LocalCorrespondence.Irr x n)
  (T₂ : σ₂.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V)) (t : x.G n) (a : L.V) (P : Module.Dual ℂ L.V),
  1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β → PsiUnr D.ψ →
  Function.Injective T₂ → Set.range T₂ = cIndDSet L → (∀ g b h, T₂ (σ₂.π g b) h = T₂ b (h * g)) → P a = 1 →
  (∀ u : x.G n, IsUpperUnitriangularLocal u → (∀ i j, ‖(t⁻¹ * u * t).val i j‖ ≤ 1) →
    L.ρ (t⁻¹ * u * t) a = superdiagonalCharacter D.ψ u • a ∧ ∀ v, P (L.ρ (t⁻¹ * u * t) v) = superdiagonalCharacter D.ψ u * P v) →
  ∃ (Λ₂ : σ₂.V →ₗ[ℂ] ℂ) (v₂ : σ₂.V) (c : ℂ), c ≠ 0 ∧ IsWhittakerFunctional D.ψ⁻¹ σ₂ Λ₂ ∧ Λ₂ v₂ = 1 ∧
    (∀ h, T₂ v₂ h ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, h = k * t⁻¹) ∧ T₂ v₂ t⁻¹ = c • P ∧
    ∀ (X : Matrix (Fin n) (Fin n) x.K) (g : x.G n), (∀ i j, ‖X i j‖ ≤ 1) →
      g.val = t.val * (1 + ((ϖ : x.K) ^ e) • X) * (t⁻¹).val → σ₂.π g v₂ = v₂

def D3W : Prop := MackeyDiagonalEigenvector → CompactInductionWhittakerVector
def D3Dual : Prop := DualCompactInductionWhittakerVector
def DeepMatrixCoefficientOfPairing : Prop := CompactInductionWhittakerVector → DualCompactInductionWhittakerVector → PairCIndSt → WhittakerFunctionalUnique → SupercuspidalWhittakerMirabolicSupport → EllipticLevelIsSupercuspidal → DeepMatrixCoefficient
end ArtinGalois.EllipticWhittakerLocal
