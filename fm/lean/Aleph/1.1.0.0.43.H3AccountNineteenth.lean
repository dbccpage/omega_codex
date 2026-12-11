/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountNineteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Nineteenth seed: one chosen assertion does not erase a term

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/nineteenth/paper.md` (§2, `performPartial_terms`, `side_partial_eq`,
`side_not_identify`, `PStep.card_ge`, `oneTerm_unreachable`),
`lean4/Nineteenth/Partial.lean`.

Task: reach a one-term state from a state of at least two terms.
Comparison class: add a term, add an assertion, remove an assertion, and rewrite
one chosen assertion. None of them lowers the number of terms.
Cost measure: the number of changes.
No length attains the one-term state. On three terms and the assertion `0 r 2`,
writing `1` for `0` in that pair yields `1 r 2` and still three terms.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountNineteenth

structure PSt where
  n : Nat
  pair : Option (Nat × Nat)
  deriving DecidableEq, Repr

inductive Kind where
  | addTerm
  | addAssertion (x y : Nat)
  | remove
  | rewriteOne (old survivor : Nat)
  deriving DecidableEq, Repr

def rewrite (old survivor t : Nat) : Nat :=
  if t = old then survivor else t

def apply (s : PSt) : Kind → PSt
  | .addTerm => { s with n := s.n + 1 }
  | .addAssertion x y => { s with pair := some (x, y) }
  | .remove => { s with pair := none }
  | .rewriteOne old survivor =>
    match s.pair with
    | none => s
    | some p => { s with pair := some (rewrite old survivor p.1, rewrite old survivor p.2) }

def run (s : PSt) : List Kind → PSt
  | [] => s
  | k :: ks => run (apply s k) ks

theorem apply_card (s : PSt) (k : Kind) : s.n ≤ (apply s k).n := by
  cases k with
  | addTerm => simp [apply]
  | addAssertion _ _ => simp [apply]
  | remove => simp [apply]
  | rewriteOne _ _ =>
    cases hp : s.pair with
    | none => simp [apply, hp]
    | some _ => simp [apply, hp]

theorem run_card : ∀ (ks : List Kind) (s : PSt), s.n ≤ (run s ks).n
  | [], s => Nat.le_refl s.n
  | k :: ks, s => Nat.le_trans (apply_card s k) (run_card ks (apply s k))

def start3 : PSt := ⟨3, some (0, 2)⟩

theorem side_partial_eq :
    apply start3 (.rewriteOne 0 1) = ⟨3, some (1, 2)⟩ := by
  simp [apply, start3, rewrite]

theorem side_not_identify :
    (apply start3 (.rewriteOne 0 1)).n = 3 := by
  simp [side_partial_eq]

theorem one_term_unreachable (s : PSt) (ks : List Kind) (hs : 2 ≤ s.n) :
    (run s ks).n ≠ 1 := by
  have h := run_card ks s
  omega

end WitnessedDifference.H3AccountNineteenth
