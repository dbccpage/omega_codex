/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedSixth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Sixth seed: nothing forbidden, loops allowed, fifth cost fails on a merged loop

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources (read-only pin): `paper/sixth/paper.md` (findings 1 and 5; D3, D4, D8),
`paper/sixth/claim_ledger.md` (D3, D4, D8, R14), `lean4/Sixth/Step.lean`
(`Step6`, `Try5`, `try5_iff_step6`), `lean4/Sixth/Cost.lean` (`lostA6`, `costA6`,
`costA5`, `fifth_potential_fails`, `cost_loopState`), `lean4/Sixth/Compare.lean`
(`nothing_obstructed`, `cost_fails_names_merged`), `lean4/Fifth/Step.lean` (`Step5`),
`lean4/Fifth/Answers.lean` (`Try5`), `code/sixth/changes.py`, `code/sixth/cost.py`,
`code/fifth/cost.py` (`lost`).

Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
Terms are written `0 … n − 1`. A new term is the next index. Identification is
the ordered map of the pin (`u < v`, the survivor written `u`). An assertion
list records multiplicity by repetition; cost reads the length and the counts,
not the list order. Rewriting-sameness is not quotiented here.

Each derived claim carries one layer, named in its docstring.
The count and length equations are calculation steps.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedSixth

/-- Counted state: `n` terms, assertion list, names `a` and `b`. -/
structure St where
  n : Nat
  atoms : List (Nat × Nat)
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- One of the four kinds of change. `identify` is stored with `u < v`. -/
inductive Kind where
  | addTerm
  | addAssertion (x y : Nat)
  | remove (x y : Nat)
  | identify (u v : Nat)
  deriving DecidableEq, Repr

def count : List (Nat × Nat) → Nat × Nat → Nat
  | [], _ => 0
  | p :: ps, q => (if p = q then 1 else 0) + count ps q

def erase1 : List (Nat × Nat) → Nat × Nat → List (Nat × Nat)
  | [], _ => []
  | p :: ps, q => if p = q then ps else p :: erase1 ps q

/-- `0` stays, `v` becomes `u`, and every index above `v` drops by one. -/
def merge (u v t : Nat) : Nat :=
  if t = v then u else if v < t then t - 1 else t

def mapAtoms (u v : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => (merge u v p.1, merge u v p.2) :: mapAtoms u v ps

/-- `k` copies of the loop `(0, 0)`. -/
def rep : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => (0, 0) :: rep k

def St.addTerm (s : St) : St := { s with n := s.n + 1 }

def St.addAssertion (s : St) (x y : Nat) : St :=
  { s with atoms := (x, y) :: s.atoms }

def St.remove (s : St) (x y : Nat) : St :=
  { s with atoms := erase1 s.atoms (x, y) }

def St.identify (s : St) (u v : Nat) : St where
  n := s.n - 1
  atoms := mapAtoms u v s.atoms
  a := merge u v s.a
  b := merge u v s.b

def perform (s : St) : Kind → St
  | .addTerm => s.addTerm
  | .addAssertion x y => s.addAssertion x y
  | .remove x y => s.remove x y
  | .identify u v => s.identify u v

/-- Sixth-seed change: the four kinds, loops included, related terms included. -/
def isStep6 (s : St) : Kind → Prop
  | .addTerm => True
  | .addAssertion x y => x < s.n ∧ y < s.n
  | .remove x y => count s.atoms (x, y) ≠ 0
  | .identify u v => u < v ∧ v < s.n

/-- Fifth-seed attempt. The pin's `Try5` has the same guards as `Step6`. -/
def isTry5 (s : St) : Kind → Prop
  | .addTerm => True
  | .addAssertion x y => x < s.n ∧ y < s.n
  | .remove x y => count s.atoms (x, y) ≠ 0
  | .identify u v => u < v ∧ v < s.n

/-- Fifth-seed performed change: no added loop, and no identification of a related pair. -/
def isStep5 (s : St) : Kind → Prop
  | .addTerm => True
  | .addAssertion x y => x < s.n ∧ y < s.n ∧ x ≠ y
  | .remove x y => count s.atoms (x, y) ≠ 0
  | .identify u v =>
      u < v ∧ v < s.n ∧ count s.atoms (u, v) = 0 ∧ count s.atoms (v, u) = 0

def size (s : St) : Nat := s.n + s.atoms.length

/-- Fifth destroyed-givens, beginning without `bra` (`m0 = 1`): `2` once the names are one term. -/
def lost5 (s : St) : Nat :=
  if s.a = s.b then 2 else if count s.atoms (s.a, s.b) = 0 then 1 else 0

/-- Sixth destroyed-givens, same beginning: `2 - min(M(c,c), 1)` when the names are one term `c`. -/
def lost6 (s : St) : Nat :=
  if s.a = s.b then
    if count s.atoms (s.a, s.a) = 0 then 2 else 1
  else if count s.atoms (s.a, s.b) = 0 then 1 else 0

def cost5 (s : St) : Nat := size s + 2 * lost5 s

def cost6 (s : St) : Nat := size s + 2 * lost6 s

/-- What is given without `bra`: terms `a`, `b` and `arb` once. -/
def givenA : St where
  n := 2
  atoms := [(0, 1)]
  a := 0
  b := 1

/-- One term, both names on it, loop `(0, 0)` asserted `k` times. -/
def loopState (k : Nat) : St where
  n := 1
  atoms := rep k
  a := 0
  b := 0

inductive Reach : St → St → Nat → Prop
  | refl (s : St) : Reach s s 0
  | step {s u : St} {n : Nat} (k : Kind) (hk : isStep6 u k) (h : Reach s u n) :
      Reach s (perform u k) (n + 1)

theorem Reach.zero_eq {s t : St} (h : Reach s t 0) : s = t := by
  cases h with
  | refl => rfl

theorem count_cons_self (p : Nat × Nat) (ps : List (Nat × Nat)) :
    count (p :: ps) p = count ps p + 1 := by
  show (if p = p then 1 else 0) + count ps p = count ps p + 1
  rw [if_pos rfl]
  exact Nat.add_comm 1 (count ps p)

theorem count_rep (k : Nat) : count (rep k) (0, 0) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show rep (k + 1) = (0, 0) :: rep k from rfl, count_cons_self, ih]

theorem count_nil (q : Nat × Nat) : count [] q = 0 := rfl

theorem count_cons (p q : Nat × Nat) (ps : List (Nat × Nat)) :
    count (p :: ps) q = (if p = q then 1 else 0) + count ps q := rfl

theorem length_rep (k : Nat) : (rep k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show rep (k + 1) = (0, 0) :: rep k from rfl]
      show (rep k).length + 1 = k + 1
      rw [ih]

theorem givenA_only {x y : Nat} (h : count givenA.atoms (x, y) ≠ 0) : x = 0 ∧ y = 1 := by
  have hg : givenA.atoms = (0, 1) :: [] := rfl
  rw [hg, count_cons, count_nil] at h
  by_cases hxy : (0, 1) = (x, y)
  · exact ⟨(congrArg Prod.fst hxy).symm, (congrArg Prod.snd hxy).symm⟩
  · exfalso
    rw [if_neg hxy] at h
    omega

theorem identify_perform_eq : perform givenA (.identify 0 1) = loopState 1 := rfl

theorem cost5_given : cost5 givenA = 3 := rfl

theorem cost6_given : cost6 givenA = 3 := rfl

theorem cost5_loop1 : cost5 (loopState 1) = 6 := rfl

theorem cost6_loop1 : cost6 (loopState 1) = 4 := rfl

/-- Layer: formal distinction.
    Pin (`paper/sixth/paper.md`, D3): the attempts of the fifth seed are exactly
    the changes of the sixth (`try5_iff_step6`). -/
theorem try5_iff_step6 (s : St) (k : Kind) : isTry5 s k ↔ isStep6 s k := by
  cases k <;> exact Iff.rfl

/-- Layer: formal distinction.
    Pin (`lean4/Sixth/Step.lean`): every performed change of the fifth seed is a
    change of the sixth (`Step5.toStep6`). -/
theorem step5_to_step6 {s : St} {k : Kind} (h : isStep5 s k) : isStep6 s k := by
  cases k with
  | addTerm => trivial
  | addAssertion x y => exact ⟨h.1, h.2.1⟩
  | remove x y => exact h
  | identify u v => exact ⟨h.1, h.2.1⟩

/-- Layer: performed witnessing.
    Pin (`paper/sixth/paper.md`, D4): adding `xrx` is performed; the outcome asserts
    that loop. The fifth's performed change refuses it (`Step5.addAssertion` needs `x ≠ y`). -/
theorem loops_allowed (s : St) (x : Nat) (hx : x < s.n) :
    isStep6 s (.addAssertion x x) ∧ ¬ isStep5 s (.addAssertion x x) ∧
      count (perform s (.addAssertion x x)).atoms (x, x) = count s.atoms (x, x) + 1 := by
  refine ⟨⟨hx, hx⟩, ?_, ?_⟩
  · intro h
    exact h.2.2 rfl
  · unfold perform St.addAssertion
    exact count_cons_self (x, x) s.atoms

/-- Layer: performed witnessing.
    Pin (`lean4/Sixth/Reach.lean`, `xrx_is_a_result`): `ara` added to what is given
    is one change away, and that outcome asserts a loop. -/
theorem xrx_is_a_result :
    Reach givenA (perform givenA (.addAssertion 0 0)) 1 ∧
      count (perform givenA (.addAssertion 0 0)).atoms (0, 0) ≠ 0 := by
  refine ⟨Reach.step (.addAssertion 0 0) ⟨by decide, by decide⟩ (Reach.refl _), ?_⟩
  decide

/-- Layer: formal distinction.
    Pin (`paper/sixth/paper.md`, D8, "what survives"): with the names apart the fifth
    cost survives, loop or not. Adding `ara` to what is given keeps the names apart. -/
theorem apart_loop_costs_agree :
    (perform givenA (.addAssertion 0 0)).a ≠ (perform givenA (.addAssertion 0 0)).b ∧
      count (perform givenA (.addAssertion 0 0)).atoms (0, 0) ≠ 0 ∧
      cost5 (perform givenA (.addAssertion 0 0)) =
        cost6 (perform givenA (.addAssertion 0 0)) := by
  decide

/-- Layer: formal distinction.
    Pin (`paper/sixth/paper.md`, D8): the fifth destroyed-givens differ on a merged
    name only once `crc` is asserted. The one-term state with no loop still agrees. -/
theorem merged_without_loop_costs_agree :
    count (loopState 0).atoms (0, 0) = 0 ∧
      (loopState 0).a = (loopState 0).b ∧
      cost5 (loopState 0) = cost6 (loopState 0) := by
  decide

/-- Layer: operational specification.
    Pin (`lean4/Sixth/Cost.lean`, `cost_loopState`): for `k ≥ 1`, the sixth potential
    of the one-term state asserting `ara` `k` times is `k + 3` (fewest changes `k`
    above `cost6 givenA = 3`). -/
theorem cost_loopState (k : Nat) (hk : 1 ≤ k) : cost6 (loopState k) = k + 3 := by
  have hc : count (loopState k).atoms (0, 0) = k := by
    unfold loopState
    exact count_rep k
  have hk0 : k ≠ 0 := by
    intro hz
    subst hz
    exact Nat.not_succ_le_zero 0 hk
  have hl : lost6 (loopState k) = 1 := by
    unfold lost6
    rw [if_pos (by rfl : (loopState k).a = (loopState k).b)]
    rw [show (loopState k).a = 0 from rfl, hc]
    rw [if_neg hk0]
  have hs : size (loopState k) = k + 1 := by
    unfold size loopState
    rw [length_rep]
    exact Nat.add_comm 1 k
  unfold cost6
  rw [hl, hs]

/-- Layer: operational specification.
    The fifth potential on that same state is `k + 5` (fewest changes `k + 2` above
    `cost5 givenA = 3`), which is what `cost_loopState`'s docstring calls the fifth's `k + 2`. -/
theorem cost5_loopState (k : Nat) : cost5 (loopState k) = k + 5 := by
  have hl : lost5 (loopState k) = 2 := by
    unfold lost5
    rw [if_pos (by rfl : (loopState k).a = (loopState k).b)]
  have hs : size (loopState k) = k + 1 := by
    unfold size loopState
    rw [length_rep]
    exact Nat.add_comm 1 k
  unfold cost5
  rw [hl, hs]

/-- Layer: operational specification.
    Pin (`paper/sixth/paper.md`, D8): once `k ≥ 1`, the fifth figure is the sixth figure plus 2. -/
theorem loop_cost_gap (k : Nat) (hk : 1 ≤ k) :
    cost5 (loopState k) = cost6 (loopState k) + 2 ∧
      cost5 (loopState k) - cost5 givenA = k + 2 ∧
      cost6 (loopState k) - cost6 givenA = k := by
  have h6 := cost_loopState k hk
  have h5 := cost5_loopState k
  rw [h5, h6, cost5_given, cost6_given]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Layer: operational specification.
    Pin (`lean4/Sixth/Cost.lean`, `Step6.costA_le`, at the given state): every sixth-seed
    change on what is given raises `cost6` by at most one. -/
theorem given_step_cost6_le (k : Kind) (hk : isStep6 givenA k) :
    cost6 (perform givenA k) ≤ cost6 givenA + 1 := by
  cases k with
  | addTerm => decide
  | addAssertion x y =>
      dsimp [isStep6] at hk
      rcases hk with ⟨hx, hy⟩
      have hx2 : x < 2 := by simpa [givenA] using hx
      have hy2 : y < 2 := by simpa [givenA] using hy
      have hx01 : x = 0 ∨ x = 1 := by omega
      have hy01 : y = 0 ∨ y = 1 := by omega
      rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl <;> decide
  | remove x y =>
      have hxy := givenA_only hk
      rcases hxy with ⟨rfl, rfl⟩
      decide
  | identify u v =>
      dsimp [isStep6] at hk
      rcases hk with ⟨huv, hv⟩
      have hv2 : v < 2 := by simpa [givenA] using hv
      have hu0 : u = 0 := by omega
      have hv1 : v = 1 := by omega
      subst hu0
      subst hv1
      decide

/-- Layer: performed witnessing.
    Pin (`lean4/Sixth/Cost.lean`, `fifth_potential_fails`): identifying `a` and `b`
    in what is given is one change, to the one-term state asserting `ara` once. -/
theorem reach_merged : Reach givenA (loopState 1) 1 := by
  have hk : isStep6 givenA (.identify 0 1) := ⟨by decide, by decide⟩
  have h : Reach givenA (perform givenA (.identify 0 1)) 1 :=
    Reach.step (.identify 0 1) hk (Reach.refl _)
  rwa [identify_perform_eq] at h

/-- Task: reach `loopState 1` (one term, both names on it, `ara` once) from `givenA`
    (terms `a` and `b`, `arb` once, names apart).
    Comparison class: sequences `Reach givenA (loopState 1) n` of the four sixth-seed
    changes (add a term, add an assertion including a loop, remove an asserted pair,
    identify two present terms `u < v`).
    Cost measure: the number of changes `n`.
    Lower bound: `1`, equal to `cost6 (loopState 1) - cost6 givenA`, and attained.
    The fifth potential's difference on this task is `3`, which is not a lower bound
    (`fifth_potential_not_lower_bound`).

    Layer: operational specification. -/
theorem merged_loop_minimum :
    cost6 (loopState 1) = cost6 givenA + 1 ∧
      Reach givenA (loopState 1) 1 ∧
      ∀ n, Reach givenA (loopState 1) n → 1 ≤ n := by
  refine ⟨?_, reach_merged, ?_⟩
  · rw [cost6_loop1, cost6_given]
  · intro n h
    cases n with
    | zero =>
        have heq : givenA = loopState 1 := Reach.zero_eq h
        exact absurd heq (by decide)
    | succ m =>
        exact Nat.succ_le_succ (Nat.zero_le m)

/-- Layer: structural obstruction.
    Pin (`lean4/Sixth/Cost.lean`, `fifth_potential_fails`): identifying `a` and `b` in
    what is given is one change, the outcome asserts a loop, the fifth potential is `6`
    and the sixth potential is `4`. -/
theorem fifth_potential_fails :
    isStep6 givenA (.identify 0 1) ∧ ¬ isStep5 givenA (.identify 0 1) ∧
      Reach givenA (loopState 1) 1 ∧
      count (loopState 1).atoms (0, 0) ≠ 0 ∧
      cost5 (loopState 1) = 6 ∧ cost6 (loopState 1) = 4 ∧
      cost5 givenA = 3 ∧ cost6 givenA = 3 := by
  refine ⟨⟨by decide, by decide⟩, ?_, reach_merged, by decide, cost5_loop1, cost6_loop1,
    cost5_given, cost6_given⟩
  intro h
  have hc : count givenA.atoms (0, 1) = 1 := by decide
  have hz : count givenA.atoms (0, 1) = 0 := h.2.2.1
  omega

/-- Layer: structural obstruction.
    Pin (`paper/sixth/claim_ledger.md`, R14): the fifth potential is not a lower bound
    on every result. On `loopState 1` it would require every reaching sequence to have
    length at least `3`; a sequence of length `1` exists. -/
theorem fifth_potential_not_lower_bound :
    ¬ ∀ n, Reach givenA (loopState 1) n → cost5 (loopState 1) ≤ cost5 givenA + n := by
  intro h
  have hle := h 1 reach_merged
  rw [cost5_loop1, cost5_given] at hle
  exact absurd hle (by decide)

end WitnessedDifference.H3SeedSixth
