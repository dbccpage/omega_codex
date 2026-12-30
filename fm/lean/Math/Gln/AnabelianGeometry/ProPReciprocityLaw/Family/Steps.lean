import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Nulls
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix MumfordTateTateForms.LG

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] (Φ : Raw K₀ n g) (ι : ℂ →+* ℂ_[p])

structure IsIntegralPoint (z : Fin n → ℂ) : Prop where
  mem : z ∈ Φ.T
  not_dvd : ¬p ∣ Φ.b
  norm_y : ∀ i, ‖ι (Φ.y z i)‖ ≤ 1
  norm_d : ‖ι (MvPolynomial.aeval (Φ.y z) Φ.d)‖ = 1

def InDisc (z w : Fin n → ℂ) : Prop := w ∈ Φ.T ∧ ∀ f ∈ Φ.Reg, ‖ι (f w - f z)‖ < 1

structure IsParameterSystem (r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b) : Prop where
  value : ∀ y ∈ Φ.T, ∀ j, ∑ i, (r j i : ℂ) * Φ.θ i y 0 = if j = none then 1 else 0
  deriv : ∀ y ∈ Φ.T, ∀ j k, ∑ i, (r j i : ℂ) * MumfordTateTateForms.pd k (Φ.θ i y) 0 = if j = some k then 1 else 0
  quadric : ∀ i, ∃ (c : Φ.ι × Φ.ι → Φ.Reg) (m : Option (Fin g) → Φ.Reg), ∀ y ∈ Φ.T,
    (∀ u, ∑ s, (c s).1 y * (Φ.θ s.1 y u * Φ.θ s.2 y u) = 0) ∧ ∀ v : Φ.ι → ℂ,
      v i = ∑ s, (c s).1 y * (Φ.θ s.1 y 0 * v s.2 + v s.1 * Φ.θ s.2 y 0) +
        ∑ j, (m j).1 y * ∑ i', (r j i' : ℂ) * v i'

def DiscExists : Prop :=
  ∀ (g p l : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (Ω : Matrix (Fin g) (Fin g) ℂ), g ≠ 0 → p ≠ 2 →
    l.Prime → l ≠ 2 → l ≠ p → IsPeriodMatrix Ω → HasGoodReduction ι.toRingHom Ω →
    ∃ (K₀ : IntermediateField ℚ ℂ) (n : ℕ) (Φ : Raw K₀ n g) (Z : LevelRing.Lin n g) (z : Fin n → ℂ),
      LevelRing.Std Φ Z 0 ∧ Φ.Fam l ∧ (∀ ζ : ℂ, ζ ^ 32 = 1 → ζ ∈ K₀) ∧ (∃ r, IsParameterSystem Φ r) ∧
      Z z = Ω ∧ IsIntegralPoint Φ ι.toRingHom z ∧ ∀ w, InDisc Φ ι.toRingHom z w ↔
        IsPeriodMatrix (Z w) ∧ SameReduction ι.toRingHom (null Ω) (null (Z w))

section
variable {R : Subring ℂ} (C : Chart g R) (θ : Level g 16 → ℂ)

def Chart.scale : ℂ := (R.subtype ∘ C.e) ⬝ᵥ θ

def Chart.normalise : Level g 16 → ℂ := (C.scale θ)⁻¹ • θ

def Chart.y (j : Fin (siegelDim g)) : ℂ := MvPolynomial.aeval (C.normalise θ) (C.t j)

def Chart.domain : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {Ω | IsPeriodMatrix Ω ∧ C.scale (thetaSeries 16 Ω 0) ≠ 0 ∧
    MvPolynomial.aeval (C.y (thetaSeries 16 Ω 0)) C.d ≠ 0}

end

def ChartExists : Prop :=
  ∀ (g p b : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (K : IntermediateField ℚ ℂ) (θ : Level g 16 → ℂ),
    p ≠ 2 → ¬p ∣ b → FiniteDimensional ℚ K → IsNull θ → (∀ a, ‖ι (θ a)‖ ≤ 1) →
    (∀ c χ, ∃ a, ‖ι (classPart θ c χ a)‖ = 1) →
    ∃ K₀ ≥ K, FiniteDimensional ℚ K₀ ∧ ∃ C : Chart g (IntegersAwayFrom₂ K₀ b),
      ‖ι (C.scale θ)‖ = 1 ∧ ‖ι (MvPolynomial.aeval (C.y θ) C.d)‖ = 1

def FamilyOfChart : Prop :=
  ∀ (g l b : ℕ) (K₀ : IntermediateField ℚ ℂ) (C : Chart g (IntegersAwayFrom₂ K₀ b)), g ≠ 0 → l.Prime → l ≠ 2 →
    b ≠ 0 → 2 * l ∣ b → FiniteDimensional ℚ K₀ → (∀ ζ : ℂ, ζ ^ (32 * l) = 1 → ζ ∈ K₀) →
    C.domain.Nonempty → ∃ (Φ : Raw K₀ (siegelDim g) g) (Z : LevelRing.Lin (siegelDim g) g),
      LevelRing.Std Φ Z 0 ∧ Φ.Fam l ∧ (∃ r, IsParameterSystem Φ r) ∧ Φ.b = b ∧ Φ.T = Z ⁻¹' C.domain ∧
      (∀ y : Fin (siegelDim g) → ℂ, MvPolynomial.aeval y Φ.d = MvPolynomial.aeval y C.d) ∧
      ∀ w ∈ Φ.T, Φ.y w = C.y (thetaSeries 16 (Z w) 0) ∧
        Φ.a w = MvPolynomial.aeval (C.normalise (thetaSeries 16 (Z w) 0)) C.a

end MainClauses.AnabelianReciprocity.ProP.Family
