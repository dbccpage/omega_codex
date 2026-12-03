import GR002.ExactRat

/-!
# Finite Algebraic Regge Action over `GR002.ExactRat`

Reconstructed from `lean4/ReggeFiniteAction.lean` (lines 1-55) at Git revisions
`27f89173efe4a2d98ce0ec48a618f0800595de30` (source scan) and
`a32f21cbe0aaa85cac3c776878ae75093d5aef25` (`origin/main`), ported off `Mathlib`
(`Finset`, `Ring`) onto Core Lean `4.33.0` and `GR002.ExactRat.Q` (`sumOver`,
`sumFin`, `rat_ring`).

Terms:
- `hinges : List ι` enumerates the declared hinges.
- `area deficit : ι → Q` supply declared exact rational areas and deficit angles.
- `fullTurn : Q` supplies a symbolic full turn.

Scope boundary: finite algebraic Regge sums with a symbolic full turn and
declared areas/angles. No geometric realizability or continuum-convergence
theorem is supplied.
AuthorityEffect: None.
-/

namespace GR002.ReggeFiniteAction

open GR002.ExactRat

def action {ι : Type} (hinges : List ι) (area deficit : ι → Q) : Q :=
  sumOver hinges (fun h => area h * deficit h)

def actionFin {n : Nat} (area deficit : Fin n → Q) : Q :=
  sumFin (fun h => area h * deficit h)

theorem actionFin_eq_action {n : Nat} (area deficit : Fin n → Q) :
    actionFin area deficit = action (List.finRange n) area deficit :=
  rfl

theorem deficit_expansion {ι κ : Type} (hinges : List ι) (around : ι → List κ)
    (area : ι → Q) (angle : ι → κ → Q) (fullTurn : Q) :
    action hinges area (fun h => fullTurn - sumOver (around h) (angle h)) =
      fullTurn * sumOver hinges area -
        sumOver hinges (fun h => area h * sumOver (around h) (angle h)) := by
  dsimp [action]
  have hfun :
      (fun h => area h * (fullTurn - sumOver (around h) (angle h))) =
        (fun h => area h * fullTurn - area h * sumOver (around h) (angle h)) := by
    funext h
    exact Q.mul_sub (area h) fullTurn (sumOver (around h) (angle h))
  rw [hfun, sumOver_sub, sumOver_mul_const, Q.mul_comm (sumOver hinges area) fullTurn]

theorem area_linearity {ι : Type} (hinges : List ι) (area other deficit : ι → Q)
    (a b : Q) :
    action hinges (fun h => a * area h + b * other h) deficit =
      a * action hinges area deficit + b * action hinges other deficit := by
  dsimp [action]
  have hfun :
      (fun h => (a * area h + b * other h) * deficit h) =
        (fun h => a * (area h * deficit h) + b * (other h * deficit h)) := by
    funext h
    rat_ring
  rw [hfun, sumOver_add, sumOver_const_mul, sumOver_const_mul]

theorem flat_deficits_give_zero {ι : Type} (hinges : List ι) (area deficit : ι → Q)
    (flat : ∀ h ∈ hinges, deficit h = 0) :
    action hinges area deficit = 0 := by
  dsimp [action]
  apply sumOver_eq_zero_of_all_zero
  intro h hh
  rw [flat h hh, Q.mul_zero]

theorem same_deficit_area_split (area₁ area₂ deficit : Q) :
    area₁ * deficit + area₂ * deficit = (area₁ + area₂) * deficit := by
  rat_ring

theorem zero_action_does_not_imply_flat :
    action ([0, 1] : List Nat) (fun _ => (1 : Q))
        (fun h => if h = 0 then (1 : Q) else -1) = 0 ∧
      (1 : Q) ≠ 0 := by
  decide

theorem declared_areas_change_action :
    action ([0] : List Nat) (fun _ => (1 : Q)) (fun _ => (1 : Q)) = 1 ∧
    action ([0] : List Nat) (fun _ => (2 : Q)) (fun _ => (1 : Q)) = 2 ∧
    (1 : Q) ≠ 2 := by
  decide

end GR002.ReggeFiniteAction
