import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix Complex

variable {g g' : ℕ}

def IsPeriodMatrix (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

def periods (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin (g + g)) ℂ :=
  of fun i => Fin.append (Ω i) (Pi.single i 1)

def riemannForm (R : Type) [Ring R] (g : ℕ) : Matrix (Fin (g + g)) (Fin (g + g)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 1 (-1) 0)

def IsHom (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin g') (Fin g') ℂ)
    (φ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ) : Prop :=
  ∃ A : Matrix (Fin g') (Fin g) ℂ, periods Ω' * φ.map (Int.cast : ℤ → ℂ) = A * periods Ω

def theta (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℝ) : ℂ :=
  ∑' m : Fin g → ℤ,
    letI k : Fin g → ℂ := fun i => m i
    letI a : Fin g → ℂ := fun i => x (Fin.castAdd g i)
    letI b : Fin g → ℂ := fun i => x (Fin.natAdd g i)
    exp (Real.pi * I * ((k + a) ⬝ᵥ Ω *ᵥ (k + a) + ((2 : ℂ) • k + a) ⬝ᵥ b))

abbrev Quarter (g : ℕ) := Fin (g + g) → Fin 4

def coord (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℝ) (β : Quarter g) : ℂ :=
  letI b : Fin (g + g) → ℝ := fun i => ((β i : ℕ) : ℝ) / 4
  exp (Real.pi * I * (b ⬝ᵥ riemannForm ℝ g *ᵥ x : ℝ)) * theta Ω (x + b)

def null (Ω : Matrix (Fin g) (Fin g) ℂ) : Quarter g → ℂ := coord Ω 0

def torsionPoint (Ω : Matrix (Fin g) (Fin g) ℂ) (N : ℕ) (m : Fin (g + g) → ℤ) : Quarter g → ℂ :=
  coord Ω fun i => 8 * m i / N

def moduliField (Ω : Matrix (Fin g) (Fin g) ℂ) : IntermediateField ℚ ℂ :=
  .adjoin ℚ ({ζ | ζ ^ 32 = 1} ∪ {x | ∃ β β', x = null Ω β / null Ω β'})

def IsConjugate (σ : ℂ ≃+* ℂ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∀ ζ : ℂ, ζ ^ 32 = 1 → σ ζ = ζ) ∧ ∃ c : ℂ, σ ∘ null Ω = c • null Ω'

def IsTateMatrix {l : ℕ} [Fact l.Prime] (σ : ℂ ≃+* ℂ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ)
    (γ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ_[l]) : Prop :=
  ∀ (a : ℕ) (m m' : Fin (g + g) → ℤ),
    (fun i => (m' i : ZMod (l ^ a))) =
      γ.map (PadicInt.toZModPow a) *ᵥ (fun i => (m i : ZMod (l ^ a))) →
    ∃ c : ℂ, σ ∘ torsionPoint Ω (l ^ a) m = c • torsionPoint Ω' (l ^ a) m'

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

def HasGoodReduction (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∀ β β' : Quarter g, ∃ δ : Quarter g, ‖ι (null Ω β')‖ ≤ ‖ι (null Ω (β + δ + δ))‖

def SameReduction {κ : Type} [Fintype κ] (u v : κ → ℂ) : Prop :=
  ∃ c : ℂ, ‖ι ∘ (u - c • v)‖ < ‖ι ∘ u‖

def IsSpecialisationMatrix {l : ℕ} [Fact l.Prime] (Ω Ω' : Matrix (Fin g) (Fin g) ℂ)
    (γ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ_[l]) : Prop :=
  ∀ (a : ℕ) (m m' : Fin (g + g) → ℤ),
    (fun i => (m' i : ZMod (l ^ a))) =
      γ.map (PadicInt.toZModPow a) *ᵥ (fun i => (m i : ZMod (l ^ a))) →
    SameReduction ι (torsionPoint Ω (l ^ a) m) (torsionPoint Ω' (l ^ a) m')

end MainClauses.AnabelianReciprocity.ProP.Family
