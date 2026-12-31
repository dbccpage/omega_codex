import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.TypeData
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

abbrev IntegralLocalMatrix (x : LocalCorrespondence.LF) (n : ℕ) : Type := Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F)
def IntegralPointsGL (x : LocalCorrespondence.LF) (n : ℕ) : Set (x.G n) := {g | IsIntegralUnitDet g.val ∧ IsIntegralUnitDet (g⁻¹).val}
def CenterMulIntegralPoints (x : LocalCorrespondence.LF) (n : ℕ) : Set (x.G n) := {g | ∃ (z : x.Kˣ) (k : x.G n), k ∈ IntegralPointsGL x n ∧ g = RamanujanSelberg.blockScalarDiagonal n z * k}
def InCongruenceSubgroup₂ {x : LocalCorrespondence.LF} {n : ℕ} (ϖ : x.Kˣ) (m : ℕ) (X : IntegralLocalMatrix x n) (g : x.G n) : Prop :=
  g.val = 1 + ((ϖ : x.K) ^ m) • X.map (fun y => (y : x.K))
def thetaV {x : LocalCorrespondence.LF} {n : ℕ} (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (X : IntegralLocalMatrix x n) : ℂ :=
  ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _)))

def OnlyCenterCompactIntertwines : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β β' : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)),
  2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → Irreducible β'.charpoly → ∀ g : x.G n, g ∉ CenterMulIntegralPoints x n →
    ∃ (X Y : IntegralLocalMatrix x n) (h : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X h ∧ InCongruenceSubgroup₂ ϖ (e - 1) Y (g⁻¹ * h * g) ∧ thetaV ψ₀ β X ≠ thetaV ψ₀ β' Y

structure Lam (x : LocalCorrespondence.LF) (n : ℕ) where
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [mod : Module ℂ V]
  [fd : FiniteDimensional ℂ V]
  ρ : x.G n → V →ₗ[ℂ] V
  one : ρ 1 = LinearMap.id
  mul : ∀ g ∈ CenterMulIntegralPoints x n, ∀ h ∈ CenterMulIntegralPoints x n, ρ (g * h) = ρ g ∘ₗ ρ h
  smooth : ∃ (ϖ : x.Kˣ) (m : ℕ), RamanujanSelberg.Unif x.v ϖ ∧ ∀ (X : IntegralLocalMatrix x n) (g : x.G n), InCongruenceSubgroup₂ ϖ m X g → ρ g = LinearMap.id
  nontriv : Nontrivial V
  irr : ∀ S : Submodule ℂ V, (∀ g ∈ CenterMulIntegralPoints x n, ∀ a ∈ S, ρ g a ∈ S) → S = ⊥ ∨ S = ⊤
attribute [instance] Lam.addCommGroup₂ Lam.mod Lam.fd
def Lam.Has {x : LocalCorrespondence.LF} {n : ℕ} (L : Lam x n) (e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) : Prop :=
  ∃ a : L.V, a ≠ 0 ∧ ∀ (X : IntegralLocalMatrix x n) (g : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X g → L.ρ g a = thetaV ψ₀ β X • a
def cIndSet {x : LocalCorrespondence.LF} {n : ℕ} (L : Lam x n) : Set (x.G n → L.V) :=
  {f | (∀ k ∈ CenterMulIntegralPoints x n, ∀ g, f (k * g) = L.ρ k (f g)) ∧
    (∃ C : Finset (x.G n), ∀ g, f g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) ∧
    ∃ (ϖ : x.Kˣ) (m : ℕ), RamanujanSelberg.Unif x.v ϖ ∧ ∀ (X : IntegralLocalMatrix x n) (h : x.G n) (g : x.G n), InCongruenceSubgroup₂ ϖ m X h → f (g * h) = f g}
def IsCInd {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (L : Lam x n) : Prop :=
  ∃ T : σ.V →ₗ[ℂ] (x.G n → L.V), Function.Injective T ∧ Set.range T = cIndSet L ∧
    ∀ g a h, T (σ.π g a) h = T a (h * g)

def MackeyCompactInductionSupercuspidal : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x))
  (L : Lam x n), 1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β →
    ∃ σ : LocalCorrespondence.Irr x n, σ.SC ∧ IsCInd σ L
def EllipticIsCompactInduction : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x))
  (σ : LocalCorrespondence.Irr x n) (a : σ.V), 1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → a ≠ 0 →
    ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β σ a → ∃ L : Lam x n, L.Has e ϖ ψ₀ β ∧ IsCInd σ L
def CliffordInducingTypeDimensionBound : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ), 1 ≤ n → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (e : ℕ) (ϖ : x.Kˣ)
  (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n), 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 →
    Irreducible β.charpoly → L.Has e ϖ ψ₀ β →
    c * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ) ≤ Module.finrank ℂ L.V ∧
      (Module.finrank ℂ L.V : ℝ) ≤ C * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ)
def IsotypicMultiplicityBound : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ), 1 ≤ n → ∃ c : ℝ, 0 < c ∧ ∀ (e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β β' : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (σ : LocalCorrespondence.Irr x n), 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 →
    Irreducible β.charpoly → Irreducible β'.charpoly → L.Has e ϖ ψ₀ β → IsCInd σ L →
    ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β' σ = 0 ∨
      (c * Module.finrank ℂ L.V ≤ ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β' σ ∧ ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β' σ ≤ Module.finrank ℂ L.V)
def CompactInductionCount : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ), 1 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (ϖ : x.Kˣ) (z : ℂˣ) (m : ℕ)
  (τ : Fin m → LocalCorrespondence.Irr x n) (ω : Fin m → (x.Kˣ →* ℂˣ)), RamanujanSelberg.Unif x.v ϖ →
    (∀ i, ArtinGalois.EllipticPrimeRank.Ell e (τ i) ∧ (τ i).IsCentralCharacter (ω i) ∧ ω i ϖ = z) → (∀ i j, (τ i).Iso (τ j) → i = j) →
      (m : ℝ) ≤ C * (x.q : ℝ) ^ (e * n)
def EllipticInductionAssembly : Prop := EllipticLevelIsSupercuspidal → OnlyCenterCompactIntertwines → MackeyCompactInductionSupercuspidal → EllipticIsCompactInduction → CliffordInducingTypeDimensionBound → IsotypicMultiplicityBound → CompactInductionCount → ArtinGalois.EllipticPrimeRank.E1
def E1a : Prop := OnlyCenterCompactIntertwines
def E1d : Prop := CliffordInducingTypeDimensionBound
def E1b : Prop := OnlyCenterCompactIntertwines → EllipticLevelIsSupercuspidal → MackeyCompactInductionSupercuspidal
def E1c : Prop := MackeyCompactInductionSupercuspidal → EllipticIsCompactInduction
def E1e : Prop := OnlyCenterCompactIntertwines → IsotypicMultiplicityBound
def E1f : Prop := EllipticIsCompactInduction → CliffordInducingTypeDimensionBound → CompactInductionCount
end ArtinGalois.EllipticWhittakerLocal
