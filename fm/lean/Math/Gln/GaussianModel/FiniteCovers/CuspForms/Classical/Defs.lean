import Mathlib

noncomputable section
namespace FiniteCoverTheory.Rational
open CongruenceSubgroup
open scoped MatrixGroups

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def toReal : Matrix (Fin 2) (Fin 2) ℤ →+* Mat := (Int.castRingHom ℝ).mapMatrix

@[simp] theorem toReal_apply (A i j) : toReal A i j = A i j := rfl

@[simp] theorem det_toReal (A) : (toReal A).det = A.det := ((Int.castRingHom ℝ).map_det A).symm

def der (i j : Fin 2) (Φ : Mat → ℂ) (g : Mat) : ℂ := deriv (fun t : ℝ => Φ (g * (1 + t • Matrix.single i j 1))) 0

def coset {p : ℕ} (x : Option (ZMod p)) : Matrix (Fin 2) (Fin 2) ℤ := x.elim !![p, 0; 0, 1] fun b => !![1, b.val; 0, p]

@[simp] theorem det_coset {p : ℕ} (x : Option (ZMod p)) : (coset x).det = p := by cases x <;> simp [coset]

structure OnGroup {N : ℕ} (χ : DirichletCharacter ℂ N) (Φ : Mat → ℂ) (s : ℂ) (a : ℕ → ℂ) : Prop where
  smooth {g : Fin 2 → Fin 2 → ℝ} : 0 < (Matrix.of g).det → ContDiffAt ℝ 2 (fun A => Φ (.of A)) g
  casimir {g : Mat} : 0 < g.det → ∑ i, ∑ j, der i j (der j i Φ) g = (2 * s ^ 2 - 1 / 2) * Φ g
  central {g : Mat} {t : ℝ} : 0 < g.det → 0 < t → Φ (t • g) = Φ g
  modular {γ : SL(2, ℤ)} {g : Mat} : γ ∈ Gamma0 N → 0 < g.det → Φ (toReal γ * g) = χ (γ 1 1) * Φ g
  ne_zero : ∃ g : Mat, 0 < g.det ∧ Φ g ≠ 0
  bounded : ∃ C, ∀ g : Mat, 0 < g.det → ‖Φ g‖ ≤ C
  cuspidal (γ : SL(2, ℤ)) {g : Mat} : 0 < g.det → ∫ t in (0 : ℝ)..N, Φ (toReal γ * (!![1, t; 0, 1] * g)) = 0
  hecke (p : ℕ) [Fact p.Prime] {g : Mat} : ¬p ∣ N → 0 < g.det →
    ∑ x : Option (ZMod p), x.elim (χ p) 1 * Φ (toReal (coset x) * g) = √p * a p * Φ g

end FiniteCoverTheory.Rational
