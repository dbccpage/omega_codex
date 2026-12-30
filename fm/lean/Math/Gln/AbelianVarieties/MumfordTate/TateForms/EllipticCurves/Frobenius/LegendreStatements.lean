import Mathlib

open Polynomial Matrix
noncomputable section
namespace MumfordTateTateForms.GP
variable {p : ℕ} [Fact p.Prime]
abbrev M2 (S : Type) := Matrix (Fin 2) (Fin 2) S

def leg (l : ℚ_[p]) : ℚ_[p][X] := X * (X - 1) * (X - C l)
def Reduces (Q : ℚ_[p][X]) (n : ℕ) (R : ℚ_[p][X]) (t : Fin 2 → ℚ_[p]) : Prop := ∃ S : ℚ_[p][X],
  R = (C (t 0) + C (t 1) * X) * Q ^ n + derivative S * Q - C ((n : ℚ_[p]) - 1 / 2) * S * derivative Q
def IsFrob (Q : ℚ_[p][X]) (T : M2 ℚ_[p]) : Prop :=
  ∃ t : ℕ → M2 ℚ_[p], (∀ k a, Reduces Q (p * k + p / 2)
    (C ((p * Ring.choose (-1 / 2 : ℚ) k : ℚ) : ℚ_[p]) * X ^ (p * a.1 + (p - 1)) * (expand ℚ_[p] p Q - Q ^ p) ^ k) (t k a)) ∧
    ∀ a b, HasSum (fun k => t k a b) (T a b)
def Two (l : ℚ_[p]) (T : M2 ℚ_[p]) : Prop :=
  2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert l (Set.range (Function.uncurry T))))
def FrobAt (l : ℚ_[p]) : Prop := (∃! T, IsFrob (leg l) T) ∧ ∀ T, IsFrob (leg l) T → Two l T

def co : ℕ → M2 ℚ × M2 ℚ
  | 0 => (0, 1)
  | i + 1 => ((co i).2, (4 * (i + 1) : ℚ)⁻¹ • (!![1, 1; 1, -1] * (co i).2 + !![-1, 0; -1, 1] * (co i).1 +
      (6 * i : ℚ) • (co i).2 - (2 * (i - 1) : ℚ) • (co i).1))
def IsTrans (l : ℚ_[p]) (J : M2 ℚ_[p]) : Prop :=
  ∀ a b, HasSum (fun i => (((co i).2 a b : ℚ) : ℚ_[p]) * (l + 1) ^ i) (J a b)

def Transport : Prop := ∀ (p : ℕ) [Fact p.Prime] (l : ℚ_[p]), 5 ≤ p → ‖l + 1‖ < 1 → Transcendental ℚ l →
  ∃ J, IsTrans l J ∧ J.det = 1 ∧ Two l (J * !![1, 0; 0, -1] * J.adjugate)
def FrobDisc : Prop := ∀ (p : ℕ) [Fact p.Prime] (l : ℚ_[p]), p % 4 = 1 → ‖l + 1‖ < 1 → Transcendental ℚ l → FrobAt l
def FrobAll : Prop := ∀ (p : ℕ) [Fact p.Prime] (l : ℚ_[p]), 5 ≤ p → ‖l‖ = 1 → ‖l - 1‖ = 1 → Transcendental ℚ l → FrobAt l

def Head : Prop := Transport ∧ FrobDisc

end MumfordTateTateForms.GP
