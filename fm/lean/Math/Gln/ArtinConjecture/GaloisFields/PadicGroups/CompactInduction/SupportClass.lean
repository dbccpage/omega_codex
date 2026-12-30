import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.FormalDegree
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence

def InCls {x : LocalCorrespondence.LF} {n : ℕ} (i : ℤ) (g : x.G n) : Prop := ∃ j : ℤ, ‖g.val.det‖ = (x.q : ℝ) ^ (i + (n : ℤ) * j)
def OnCls {x : LocalCorrespondence.LF} {n : ℕ} {V : Type} [Zero V] (i : ℤ) (f : x.G n → V) : Prop := ∀ g, f g ≠ 0 → InCls i g

def PerFormSt : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G) (m e : ℕ) (ϖ : Q.x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x) ℂ)
  (β : Matrix (Fin (m + 1)) (Fin (m + 1)) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x)) (L : Lam Q.x (m + 1)) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1))
  (Λ₁ : σ₁.V →ₗ[ℂ] ℂ) (Λ₂ : σ₂.V →ₗ[ℂ] ℂ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → 2 ≤ e → RamanujanSelberg.Unif Q.x.v ϖ → ψ₀ ≠ 1 →
  Irreducible β.charpoly → L.Has e ϖ ψ₀ β → IsCInd σ₁ L → σ₂.Generic → Q.Dist σ₁ σ₂ →
  IsWhittakerFunctional Q.D.ψ σ₁ Λ₁ → IsWhittakerFunctional Q.D.ψ⁻¹ σ₂ Λ₂ → Λ₁ ≠ 0 → Λ₂ ≠ 0 →
  ∃ B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ, B ≠ 0 ∧ (∀ g a b, B (σ₁.π g a) (σ₂.π g b) = B a b) ∧
    ∀ a b, (∀ g : Q.x.G (m + 1),
        Q.SplitTestFunctionOfWhittaker (fun h => Λ₁ (σ₁.π h a)) (fun h => Λ₂ (σ₂.π h b)) g.val = B a (σ₂.π g b)) ∧
      ∀ s, ¬ IsUnit s.det → Q.SplitTestFunctionOfWhittaker (fun h => Λ₁ (σ₁.π h a)) (fun h => Λ₂ (σ₂.π h b)) s = 0
def WhittakerSupportClassShift : Prop := ∀ (x : LocalCorrespondence.LF) (ψ : AddChar x.K Circle) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (σ : LocalCorrespondence.Irr x n) (T : σ.V →ₗ[ℂ] (x.G n → L.V))
  (Λ : σ.V →ₗ[ℂ] ℂ), 1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β →
  Continuous ψ → ψ ≠ 1 → Function.Injective T → Set.range T = cIndSet L → (∀ g a h, T (σ.π g a) h = T a (h * g)) →
  IsWhittakerFunctional ψ σ Λ → ∃ i₀ : ℤ, ∀ (i : ℤ) (a : σ.V) (g : x.G n), OnCls i (T a) → Λ (σ.π g a) ≠ 0 → InCls (i - i₀) g
def DualWhittakerSupportClassShift : Prop := ∀ (x : LocalCorrespondence.LF) (ψ : AddChar x.K Circle) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (σ : LocalCorrespondence.Irr x n) (T : σ.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V))
  (Λ : σ.V →ₗ[ℂ] ℂ), 1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β →
  Continuous ψ → ψ ≠ 1 → Function.Injective T → Set.range T = cIndDSet L → (∀ g a h, T (σ.π g a) h = T a (h * g)) →
  IsWhittakerFunctional ψ σ Λ → ∃ i₀ : ℤ, ∀ (i : ℤ) (a : σ.V) (g : x.G n), OnCls i (T a) → Λ (σ.π g a) ≠ 0 → InCls (i - i₀) g
def IndepSt : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (σ₁ σ₂ : LocalCorrespondence.Irr x n) (T : σ₁.V →ₗ[ℂ] (x.G n → L.V))
  (T₂ : σ₂.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V)) (B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ) (j : ℤ) (a : Fin n → σ₁.V)
  (b : Fin n → σ₂.V), 1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β →
  Function.Injective T → Set.range T = cIndSet L → (∀ g a h, T (σ₁.π g a) h = T a (h * g)) →
  Function.Injective T₂ → Set.range T₂ = cIndDSet L → (∀ g b h, T₂ (σ₂.π g b) h = T₂ b (h * g)) →
  (∀ (a : σ₁.V) (b : σ₂.V) (C : Finset (x.G n)), (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) →
      (∀ g, T a g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) → B a b = ∑ c ∈ C, T₂ b c (T a c)) →
  (∀ i : Fin n, OnCls (i : ℤ) (T (a i))) → (∀ i : Fin n, OnCls ((i : ℤ) + j) (T₂ (b i))) →
  (∀ s : x.G n, InCls j s → ∑ i, B (a i) (σ₂.π s (b i)) = 0) →
  ∀ (i : Fin n) (s : x.G n), InCls j s → B (a i) (σ₂.π s (b i)) = 0
def NondegSt : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (σ₁ σ₂ : LocalCorrespondence.Irr x n) (T : σ₁.V →ₗ[ℂ] (x.G n → L.V))
  (T₂ : σ₂.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V)) (B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ) (i j : ℤ) (a : σ₁.V) (b : σ₂.V),
  1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β →
  Function.Injective T → Set.range T = cIndSet L → (∀ g a h, T (σ₁.π g a) h = T a (h * g)) →
  Function.Injective T₂ → Set.range T₂ = cIndDSet L → (∀ g b h, T₂ (σ₂.π g b) h = T₂ b (h * g)) →
  (∀ (a : σ₁.V) (b : σ₂.V) (C : Finset (x.G n)), (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) →
      (∀ g, T a g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) → B a b = ∑ c ∈ C, T₂ b c (T a c)) →
  OnCls i (T a) → OnCls (i + j) (T₂ b) → (∀ s : x.G n, InCls j s → B a (σ₂.π s b) = 0) → a = 0 ∨ b = 0

def D6PerForm : Prop := EllipticLevelIsSupercuspidal → SupercuspidalWhittakerMirabolicSupport → KirillovContainsFiniteDoubleCosetSupport → WhittakerFunctionalUnique → PerFormSt
def SupportClassShiftOfUniqueness : Prop := WhittakerFunctionalUnique → ExplicitWhittakerVector → WhittakerSupportClassShift
def DualSupportClassShiftOfUniqueness : Prop := WhittakerFunctionalUnique → DualCompactInductionWhittakerVector → DualWhittakerSupportClassShift
def D6Indep : Prop := OnlyCenterCompactIntertwines → MackeyCompactInductionSupercuspidal → CSuppSt → IrrDSt → IndepSt
def D6Nondeg : Prop := OnlyCenterCompactIntertwines → MackeyCompactInductionSupercuspidal → CSuppSt → IrrDSt → NondegSt
def D6SuppJoin : Prop := PerFormSt → PairCIndSt → WhittakerSupportClassShift → DualWhittakerSupportClassShift → IndepSt → NondegSt → WhittakerFunctionalUnique → SuppClassSt
end ArtinGalois.EllipticWhittakerLocal
