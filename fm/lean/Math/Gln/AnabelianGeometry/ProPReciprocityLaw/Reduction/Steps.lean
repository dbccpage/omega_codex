import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Matrix Family

section
variable {d : ℕ} (μ : (Fin d → ℚ) → ℝ)

structure IsFlat : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  map_zero : μ 0 = 0
  periodic : ∀ x (n : Fin d → ℤ), μ (x + Int.cast ∘ n) = μ x
  parallelogram_le : ∀ x y, μ (x + y) + μ (x - y) ≤ 2 * (μ x + μ y)
  exists_parallelogram : ∀ x y, ∃ n : Fin d → ℤ, μ (x + y) + μ (x - y) =
    2 * (μ (x + (2⁻¹ : ℚ) • (Int.cast ∘ n)) + μ (y + (2⁻¹ : ℚ) • (Int.cast ∘ n)))

def IsLipschitz {d' : ℕ} (μ' : (Fin d' → ℚ) → ℝ) (φ : Matrix (Fin d') (Fin d) ℤ) : Prop :=
  ∃ C : ℝ, ∀ x, μ' (φ.map Int.cast *ᵥ x) ≤ C * μ x

def IsDivisible (N : ℕ) : Prop :=
  ∃ C : ℝ, ∀ x, ∃ n : Fin d → ℤ, μ ((N⁻¹ : ℚ) • (x + Int.cast ∘ n)) ≤ C * μ x

def IsIsometry {l : ℕ} [Fact l.Prime] (γ : Matrix (Fin d) (Fin d) ℤ_[l]) : Prop :=
  ∀ (a : ℕ) (m m' : Fin d → ℤ),
    (fun i => (m' i : ZMod (l ^ a))) =
      γ.map (PadicInt.toZModPow a) *ᵥ (fun i => (m i : ZMod (l ^ a))) →
    μ (fun i => m' i / l ^ a) = μ fun i => m i / l ^ a

end

section
variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ)

def halfNorms (x : Fin (g + g) → ℚ) : Set ℝ :=
  Set.range fun n : Fin (g + g) → ℤ => ‖ι (theta Ω fun i => (x i + n i) / 2)‖

def tropicalTheta (x : Fin (g + g) → ℚ) : ℝ :=
  Real.log (sSup (halfNorms ι Ω 0)) - Real.log (sSup (halfNorms ι Ω x))

def localTateMatrices (a : ℕ) : Set (Matrix (Fin (g + g)) (Fin (g + g)) ℤ_[p]) :=
  {γ | γ.map (PadicInt.toZModPow a) = 1 ∧
    ∃ σ : ℂ ≃+* ℂ, (∀ z, ‖ι (σ z)‖ = ‖ι z‖) ∧ IsTateMatrix σ Ω Ω γ}

end

def Parallelogram : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (Ω : Matrix (Fin g) (Fin g) ℂ), p ≠ 2 →
    IsPeriodMatrix Ω → IsFlat (tropicalTheta ι Ω) ∧
      ∃ c > 0, ∀ x, IsGreatest (halfNorms ι Ω x) (c * Real.exp (-tropicalTheta ι Ω x))

def Invariance : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (Ω : Matrix (Fin g) (Fin g) ℂ), p ≠ 2 →
    IsPeriodMatrix Ω → (HasGoodReduction ι Ω ↔ tropicalTheta ι Ω = 0) ∧
      ∀ a, ∀ γ ∈ localTateMatrices ι Ω a, IsIsometry (tropicalTheta ι Ω) γ

def Functoriality : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (Ω : Matrix (Fin g) (Fin g) ℂ), p ≠ 2 →
    IsPeriodMatrix Ω → (∀ N ≠ 0, IsDivisible (tropicalTheta ι Ω) N) ∧
      ∀ (g' : ℕ) (Ω' : Matrix (Fin g') (Fin g') ℂ) φ, IsPeriodMatrix Ω' → IsHom Ω Ω' φ →
        IsLipschitz (tropicalTheta ι Ω) (tropicalTheta ι Ω') φ

def PeriodLattice : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (μ : (Fin d → ℚ) → ℝ), p ≠ 2 → IsFlat μ → μ ≠ 0 → IsDivisible μ p →
    ∃ (r a : ℕ) (C : Matrix (Fin r) (Fin d) ℚ_[p]), 0 < r ∧ C.mulVec.Surjective ∧
      (∀ φ, IsLipschitz μ μ φ → ∃ ψ : Matrix (Fin r) (Fin r) ℚ,
        C * φ.map (Int.cast : ℤ → ℚ_[p]) = ψ.map (Rat.cast : ℚ → ℚ_[p]) * C) ∧
      ∀ γ : Matrix (Fin d) (Fin d) ℤ_[p], IsIsometry μ γ → γ.map (PadicInt.toZModPow a) = 1 →
        C * γ.map ((↑) : ℤ_[p] → ℚ_[p]) = C

def ToricQuotient : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (Ω : Matrix (Fin g) (Fin g) ℂ), p ≠ 2 →
    IsPeriodMatrix Ω → ¬ HasGoodReduction ι Ω →
    ∃ (r a : ℕ) (C : Matrix (Fin r) (Fin (g + g)) ℚ_[p]), 0 < r ∧ C.mulVec.Surjective ∧
      (∀ φ, IsHom Ω Ω φ → ∃ ψ : Matrix (Fin r) (Fin r) ℚ,
        C * φ.map (Int.cast : ℤ → ℚ_[p]) = ψ.map (Rat.cast : ℚ → ℚ_[p]) * C) ∧
      ∀ γ ∈ localTateMatrices ι Ω a, C * γ.map ((↑) : ℤ_[p] → ℚ_[p]) = C

def GoodReductionCriterion : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (Ω : Matrix (Fin g) (Fin g) ℂ) φ (P : Polynomial ℚ)
    (E : Type) [Field E] [CharZero E] [Algebra ℚ_[p] E] (θ : E), p ≠ 2 → IsPeriodMatrix Ω →
    IsHom Ω Ω φ → Irreducible P → P.aeval (φ.map (Int.cast : ℤ → ℚ)) = 0 → P.aeval θ = 0 →
    (∀ (a : ℕ) (w : Fin (g + g) → E), w ᵥ* φ.map Int.cast = θ • w →
      (∀ γ ∈ localTateMatrices ι Ω a, w ᵥ* γ.map (fun c : ℤ_[p] => algebraMap ℚ_[p] E c) = w) →
      w = 0) →
    HasGoodReduction ι Ω

def GoodReductionOfQuotient : Prop :=
  ∀ (p g g' : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (Ω' : Matrix (Fin g') (Fin g') ℂ) φ, p ≠ 2 → IsPeriodMatrix Ω → IsPeriodMatrix Ω' →
    IsHom Ω Ω' φ → (φ.map (Int.cast : ℤ → ℚ)).mulVec.Surjective → HasGoodReduction ι Ω →
    HasGoodReduction ι Ω'

end MainClauses.AnabelianReciprocity.ProP.Reduction
