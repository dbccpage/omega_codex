import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.HeatFlow
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Statements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Homomorphisms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Matrix ProP.Family
open ProP.Count (Mat IsInertial IsFull Summand Compares decomposition firstKind tate)
open Two.Comparison (act classes)

variable {g : ℕ} (ι : ℂ ≃+* ℂ_[2])

structure IsCrystalline (σ : ℂ ≃+* ℂ) (Ω Ω' : Mat g ℂ) (B : Mat (g + g) ℂ) : Prop where
  source : IsPeriodMatrix Ω
  target : IsPeriodMatrix Ω'
  isInertial : IsInertial ι σ
  isConjugate : IsConjugate σ Ω Ω'
  integrals : ∀ (M : Model ι Ω) (M' : Model ι Ω'), M.Conjugates σ M' →
    classes M'.integrals = act (B.map ι) (classes M.integrals) ∧
      classes M.integrals = act ((Varieties.rosati B).map ι) (classes M'.integrals)

namespace Comparison

def Horizontal : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ) (M : Model ι Ω), 0 < g → ∃ ε > (0 : ℝ), ∀ Ω' (t : Transport ι ε Ω Ω')
    (M' : Model ι Ω'), M'.r = Model.recentre Ω' M.r →
      classes M'.integrals = act (t.deRham.map ι) (classes M.integrals)

def CompositesAreCrystalline : Prop :=
  ∀ (n : ℕ) (X : Mat n ℂ), 0 < n → IsPeriodMatrix X → GoodReduction (ι : ℂ →+* ℂ_[2]) X → ∃ ε₀ > (0 : ℝ),
    ∀ ε ≤ ε₀, ∀ (Y : Mat n ℂ) (t : Transport ι ε X Y) (g l : ℕ) [Fact l.Prime] (Ω Ω' : Mat g ℂ)
      (σ : ℂ ≃+* ℂ) (γ : Mat (g + g) ℤ_[l]) (B : Mat (g + g) ℂ) (s : ℤ) ψ χ, l ≠ 2 → s ≠ 0 →
      IsPeriodMatrix Ω → IsPeriodMatrix Ω' → IsInertial ι σ → IsConjugate σ Ω Ω' → IsTateMatrix σ Ω Ω' γ →
      IsHom Ω Y ψ → IsHom X Ω' χ →
      χ.map (Int.cast : ℤ → ℤ_[l]) * (t.tate l)⁻¹ * ψ.map (Int.cast : ℤ → ℤ_[l]) = s • γ →
      χ.map (Int.cast : ℤ → ℂ) * t.deRham⁻¹ * ψ.map (Int.cast : ℤ → ℂ) = s • B → IsCrystalline ι σ Ω Ω' B

structure CrystallineLaws : Prop where
  one : ∀ {g} {Ω : Mat g ℂ}, IsPeriodMatrix Ω → IsCrystalline ι 1 Ω Ω 1
  mul : ∀ {g} {Ω Ω' Ω'' : Mat g ℂ} {σ σ' B B'}, IsCrystalline ι σ' Ω' Ω'' B' → IsCrystalline ι σ Ω Ω' B →
    IsCrystalline ι (σ' * σ) Ω Ω'' (B' * B)
  inv : ∀ {g} {Ω Ω' : Mat g ℂ} {σ B}, IsCrystalline ι σ Ω Ω' B → IsCrystalline ι σ⁻¹ Ω' Ω (Varieties.rosati B)

def CrystallineIsUnique : Prop :=
  ∀ (g r : ℕ) (Ω Ω' : Mat g ℂ) (R : Summand Ω r) σ B B', GoodReduction (ι : ℂ →+* ℂ_[2]) Ω →
    (∀ β β', IsAlgebraic ℚ_[2] (ι (null Ω β / null Ω β'))) → 2 ≤ r → IsFull (decomposition ι) (R.rep ι) →
    IsCrystalline ι σ Ω Ω' B → IsCrystalline ι σ Ω Ω' B' → B * R.incl = B' * R.incl

def CrystallineCompares : Prop :=
  ∀ (g n : ℕ) (Ω : Mat g ℂ) (τ : ℂ ≃+* ℂ) (Ω' : ℕ → Mat g ℂ) (B f : ℕ → Mat (g + g) ℂ),
    GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → (∀ β β', IsAlgebraic ℚ_[2] (ι (null Ω β / null Ω β'))) →
    IsInertial ι τ → (∀ i ≤ n, IsCrystalline ι (τ ^ i) Ω (Ω' i) (B i)) →
    (∀ i ≤ n, ∀ (r : ℕ) (R : Summand Ω r), 2 ≤ r → IsFull (decomposition ι) (R.rep ι) →
      ∃ L : Mat g ℂ, IsUnit L ∧ firstKind (f i) * R.incl = L * periods (Ω' i) * B i * R.incl) →
    Compares ι Ω τ n f

def TateRespectsStructure : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ) (σ : ℂ ≃+* ℂ), IsPeriodMatrix Ω → IsConjugate σ Ω Ω →
    (∃ c : ℤ_[2], IsUnit c ∧ (tate 2 Ω σ)ᵀ * riemannForm ℤ_[2] g * tate 2 Ω σ = c • riemannForm ℤ_[2] g) ∧
    ∀ φ, IsHom Ω Ω φ → Commute (tate 2 Ω σ) (φ.map (Int.cast : ℤ → ℤ_[2]))

end Comparison
end MainClauses.AnabelianReciprocity.ProP.Two
