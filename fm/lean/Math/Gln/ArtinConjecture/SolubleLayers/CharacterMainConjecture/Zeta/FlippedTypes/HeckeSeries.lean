import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TestFunctions

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip
variable {K : Type} [Field K] [NumberField K] (Cn : Set (Pl K)) {d : ℕ} (Φ : Fin d → K →+* ℂ) (e e' : Fin d → ℕ)

def transform (φ : K × UnitsAt Cn → ℂ) (x : K) : ℂ := vol Cn * mean fun y : UnitsAt Cn => φ (x, y) * psi Cn (x / y.1)

def invMon (x : K) : ℂ := ∏ i, star (Φ i x) ^ e' i / Φ i x ^ (e i + 1)

def IsHecke (φ : K × UnitsAt Cn → ℂ) (z : ℂ) : Prop :=
  ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ Λ 0 = z ∧ ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    HasSum (fun x : Kˣ ⧸ UnitsAt (Set.univ : Set (Pl K)) =>
      transform Cn φ x.out * invMon Φ e e' x.out * ((|Algebra.norm ℚ (x.out : K)| : ℚ) : ℂ) ^ (-s)) (Λ s)

structure IsCts {R : Type} [NormedField R] (Po Et : Set (Pl K)) (f : K × K → R) : Prop where
  supp : ∃ M : ℕ, 0 < M ∧ ∀ x y, f (x, y) ≠ 0 →
    Near Cnᶜ 1 (M * x) 0 ∧ (∀ v ∈ Et, v.valuation K x = 1) ∧ ∀ v ∈ Po, v.valuation K y = 1
  cont : ∀ ε > 0, ∃ M : ℕ, 0 < M ∧ ∀ x x' y y', Near Cnᶜ M x x' → Near Po M y y' → ‖f (x, y) - f (x', y')‖ ≤ ε

end ArtinSoluble.C.Zeta.Flip
