/- ANA-051 slice 3: finite examples/negative controls, standalone mirrors
(coordinator adds integration imports); rfl/decide, exact integers.
Mined: OmegaEngine.curl/l1Nat/sieve/Budget, NormalForms.signedVal/
walkHolonomy, GrammarRewriting.missingRefuses. -/
namespace Ana051.Examples
example : 2 + (-1) + 4 = (5 : Int) := rfl
example : 1 + 2 + (-3) = (0 : Int) := rfl
example : ¬ (0 + 0 + 1 = (0 : Int)) := by decide
example : (0 : Int).natAbs + (0 : Int).natAbs + (5 : Int).natAbs = 5 := rfl
example : (-7 : Int).natAbs = 7 ∧ (7 : Int).natAbs = 7 := ⟨rfl, rfl⟩
example : ¬ ((-7 : Int).natAbs = 6) := by decide
example : [3, -1, 2].foldl (· + ·) (0 : Int) = 4 := rfl
example : [-2, 1, -3].foldl (· + ·) (0 : Int) = -4 := rfl
example : [5, -5].foldl (· + ·) (0 : Int) = 0 := rfl
example : ¬ ([5, -4].foldl (· + ·) (0 : Int) = 0) := by decide
example : (if 3 ≤ 10 then some (10 - 3) else none) = some 7 := rfl
example : (if 11 ≤ 10 then some (10 - 11) else (none : Option Nat)) = none := rfl
example : (false && true) = false := rfl
example : (true && true) = true := rfl
example : (true && false) = false ∧ (true && true) = true := ⟨rfl, rfl⟩
example : [1, 2].foldl (fun acc d => acc * 31 + d) 0 = 33 := rfl
example : ¬ ([1, 2].foldl (fun acc d => acc * 31 + d) 0 = 34) := by decide
example : (0 < 1 ∧ 1 < 2) ∧ ¬ (2 < 0) := by decide
example : (3 : Int) + (-4) + 1 = 0 := rfl
example : (9 ≤ 9) ∧ ¬ (9 ≤ 8) := by decide
example : [(-3 : Int), 4].map Int.natAbs = [3, 4] := rfl
end Ana051.Examples
