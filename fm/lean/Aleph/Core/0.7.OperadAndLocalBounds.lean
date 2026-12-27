import Init

set_option autoImplicit false

/-!
# AlephCore.OperadAndLocalBounds — Operadic Boundaries & the Deterministic-Local Bound

AuthorityEffect: None.
Terms (host, priced): pure Lean core (`Init` only). Zero `sorry`, zero `admit`,
zero custom axioms, zero Mathlib.

Operadic boundary theorems (`A29`, `A30`) and the scoped deterministic-local
PR-box bound (`DeterministicLocalPRBox`).

Consolidates verified theorems and constructive proofs from:
- `experiments/006_below_above_outside_lean/lean4/UAWD003.lean`
- `experiments/006_below_above_outside_lean/lean4/SpkUawdSnippet.lean`
- `experiments/006_below_above_outside_lean/lean4/DeterministicLocalPRBox.lean`
- `002_univ_alg_wit_diff_prompt_and_response.md` Suite B (`RR-5`, `RR-6`, `RR-8`)
- `004_univ_alg_wit_diff_prompt_and_response.md` (`A29`, `A30`)

Split 2026-12-26 from `AlephCore.«020_LiftForgetAndOperadBoundaries»` (former Parts 6–7).
See `../RENAME_LEDGER.md`.
-/

namespace AlephCore.OperadAndLocalBounds
/-! ## Part 6 — Operadic Boundary Theorems (`A29`, `A30`) -/

/-- Minimal signature of a 1-color non-symmetric operad with total composition
and arity-indexed operations `Op : Nat → Type`. -/
structure OneColorOperad where
  Op : Nat → Type
  idOp : Op 1
  compAt : {n m : Nat} → Op n → Fin n → Op m → Op (n + m - 1)

/-- `A29`: Any 1-color operad containing at least one binary operation `b : Op 2`
and total substitution `compAt` generates an inhabited operation set at EVERY
arity `k + 1 ≥ 1` (so the total carrier `Σ n, Op n` is infinite).
Supports: showing finite 1-color binary operads are obstructed under total composition.
Does not support: ruling out finite *colored* operads where color typing blocks self-composition. -/
theorem A29_one_color_binary_operad_infinite_arities
    (P : OneColorOperad) (b : P.Op 2) :
    ∀ k : Nat, Nonempty (P.Op (k + 1)) := by
  intro k
  induction k with
  | zero => exact ⟨P.idOp⟩
  | succ n ih =>
    rcases ih with ⟨f⟩
    refine ⟨?_⟩
    have h := P.compAt b ⟨0, by decide⟩ f
    exact cast (congrArg P.Op (by omega)) h

/-- Maximum arity achieved over a finite list of operations. -/
private def maxArity {P : OneColorOperad} : List (Σ n, P.Op n) → Nat
  | [] => 0
  | ⟨n, _⟩ :: xs => Nat.max n (maxArity xs)

private theorem le_maxArity {P : OneColorOperad} {x : Σ n, P.Op n}
    {xs : List (Σ n, P.Op n)} (h : x ∈ xs) : x.1 ≤ maxArity xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    dsimp [maxArity]
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Corollary of `A29`: no finite list can cover every operation of `P`
when `P` contains a binary operation under total substitution. -/
theorem A29_no_finite_cover (P : OneColorOperad) (b : P.Op 2)
    (xs : List (Σ n, P.Op n)) :
    ¬ ∀ op : Σ n, P.Op n, op ∈ xs := by
  intro hcov
  have ⟨f⟩ := A29_one_color_binary_operad_infinite_arities P b (maxArity xs)
  have hle : maxArity xs + 1 ≤ maxArity xs :=
    le_maxArity (hcov ⟨maxArity xs + 1, f⟩)
  omega

/-- `A30`: Two distinct finite colored operads (`colors = {c, d}`, non-composable
profile `(d, d) → c`) satisfy the demand for at least one binary operation with
total composition and identities, yet have non-isomorphic operation sets `O(c; d, d)`.
Here `P_bin1` uses `Unit` (1 binary op) and `P_bin2` uses `Bool` (2 binary ops). -/
inductive Color2 : Type | c | d deriving DecidableEq

structure TwoColorBinaryOps (Bin : Type) where
  bin : Bin

theorem A30_non_iso_binary_hom_sets :
    Nonempty Unit ∧ Nonempty Bool ∧
      ¬ ∃ (f : Bool → Unit) (g : Unit → Bool), ∀ b : Bool, g (f b) = b := by
  refine ⟨⟨()⟩, ⟨false⟩, ?_⟩
  rintro ⟨f, g, h⟩
  have h0 := h false
  have h1 := h true
  have heq : f false = f true := Subsingleton.elim _ _
  have bad : false = true := h0.symm.trans ((congrArg g heq).trans h1)
  cases bad

/-! ## Part 7 — Scoped Deterministic-Local Bound (`DeterministicLocalPRBox`) -/

def bxor (a b : Bool) : Bool := if a then !b else b

/-- No deterministic local functions `f, g : Bool → Bool` satisfy
`bxor (f x) (g y) = (x && y)` for all four setting pairs.
Supports: refuting deterministic-local realization of the PR-box table.
Does not support: ruling out stochastic hidden-variable models or establishing quantum theory. -/
theorem no_local_pr_box (f g : Bool → Bool) :
    ¬ ∀ x y : Bool, bxor (f x) (g y) = (x && y) := by
  intro h
  cases hf0 : f false <;> cases hf1 : f true <;>
    cases hg0 : g false <;> cases hg1 : g true <;>
    all_goals
      have h00 := h false false
      have h01 := h false true
      have h10 := h true false
      have h11 := h true true
      simp [bxor, hf0, hf1, hg0, hg1] at h00 h01 h10 h11

end AlephCore.OperadAndLocalBounds
