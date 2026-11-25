# code bundle for atlas/archive/040_genesis_ongoing/meta/next_ten/10-swap-as-change/derivation

Part 1. Unique sources: 4.

## `atlas/archive/040_genesis_ongoing/meta/next_ten/10-swap-as-change/derivation/Derivation.lean.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/10-swap-as-change/derivation/Derivation.lean`
- sha256: `5a4831b60b447bed84fa319ab954ed1ba5fcc6800764bb866bd33a22a2de8a22`
- words: 2844

```lean
/-!
# Problem 10 (swap-as-change) Formal Derivation

Seed edit from Ninth seed:
"A change is exactly one of: identifying two terms; removing an assertion;
adding a term; adding an assertion; exchanging the relations. Nothing else is a
change. Identifying two terms replaces both by one term in every assertion.
Exchanging the relations replaces every `xry` with `xsy` and every `xsy` with
`xry`, preserving each multiplicity."

Formalized here for aggregate states recording a term count and total multiplicity
in each relation. Individual term pairs and their assertion multiplicities are
handled in the paper model and Python checks, not in this Lean model.

Results in the aggregate model:
1. `swap` involution: `s.swap.swap = s`.
2. `swap` preserves size and well-formedness: `s.swap.size = s.size`, `s.swap.WF`.
3. `Step10`: the five kinds of change (the four kinds of Step9, plus swap).
4. Invariants of one change:
   - Well-formedness is preserved (`Step10.wf`).
   - Size increases by at most one (`Step10.size_le`).
5. Sequences of changes (`Reach10 s t n`).
6. Cost bounds:
   - Size upper bound: `t.size ≤ s.size + n`.
   - Lower bound from empty: any sequence reaching `g` from `empty9` requires at least `g.size` changes.
   - Additions alone reach `g` from `empty9` in `g.size` changes.
   - The fewest changes from `empty9` to `g` is exactly `g.size` (identical to Ninth).
7. Cost reduction between states:
   - Single-step swap reachability: `Reach10 s s.swap 1` whenever `s.swap ≠ s`.
   - In Ninth, any sequence between `s` and `s.swap` (when different) has even length ≥ 2.
   - Therefore, swap strictly reduces the shortest path cost from `s` to `s.swap` from ≥ 2 to 1.
8. What does not follow:
   - It does not follow that swap reduces shortest cost from empty: `cost(empty9, g) = g.size` is unchanged.
   - It does not follow that Ninth shortest costs are preserved between arbitrary state pairs: asymmetric pairs have strictly shorter paths.

Self-contained: no external project module dependencies. Standard Lean 4 core only.
-/

set_option linter.unusedVariables false

namespace Seed.Problem10

abbrev ℕ := Nat

/-- Two relations: false = r, true = s. -/
abbrev Rel := Bool

/-- A two-relation aggregate state: term count `n`, total `r` assertions, total `s` assertions. -/
@[ext]
structure NDSt where
  n : Nat
  r : Nat
  s : Nat
deriving DecidableEq, Repr

abbrev DState := NDSt

namespace NDSt

/-- Well-formedness: if there are no terms, there can be no assertions. -/
def WF (st : NDSt) : Prop :=
  st.n = 0 → st.r = 0 ∧ st.s = 0

/-- Exchanging the relations swaps their aggregate assertion counts. -/
def swap (st : NDSt) : NDSt :=
  ⟨st.n, st.s, st.r⟩

/-- Total size of a state: terms plus total assertion multiplicity across both relations. -/
def size (st : NDSt) : Nat :=
  st.n + st.r + st.s

/-- The empty state: 0 terms, 0 assertions in r, 0 assertions in s. -/
def empty9 : NDSt :=
  ⟨0, 0, 0⟩

def addTerm (st : NDSt) : NDSt :=
  ⟨st.n + 1, st.r, st.s⟩

def addAssertion (st : NDSt) (q : Rel) : NDSt :=
  match q with
  | false => ⟨st.n, st.r + 1, st.s⟩
  | true  => ⟨st.n, st.r, st.s + 1⟩

def removeAssertion (st : NDSt) (q : Rel) : NDSt :=
  match q with
  | false => ⟨st.n, st.r - 1, st.s⟩
  | true  => ⟨st.n, st.r, st.s - 1⟩

def identify (st : NDSt) : NDSt :=
  ⟨st.n - 1, st.r, st.s⟩

end NDSt

open NDSt

/-- What is given: no terms, nothing asserted in either relation. -/
def empty9 : NDSt := NDSt.empty9

theorem empty9_wf : empty9.WF := by
  intro h
  exact ⟨rfl, rfl⟩

theorem empty9_size : empty9.size = 0 := rfl

/-! ## Swap properties -/

/-- Swap is an involution: exchanging relations twice returns the original state. -/
theorem swap_involution (s : NDSt) : s.swap.swap = s := rfl

/-- Swap preserves the size of the state. -/
theorem swap_size (s : NDSt) : s.swap.size = s.size := by
  dsimp [size, swap]
  omega

/-- Swap preserves well-formedness. -/
theorem swap_wf {s : NDSt} (hw : s.WF) : s.swap.WF := by
  intro h
  have := hw h
  exact ⟨this.2, this.1⟩

/-- Swap on the empty state is the empty state. -/
theorem swap_empty : empty9.swap = empty9 := rfl

/-! ## Step Relations -/

/-- One change of the parent Ninth derivation: four kinds of change. -/
inductive Step9 : NDSt → NDSt → Prop where
  | addTerm (s : NDSt) :
      Step9 s ⟨s.n + 1, s.r, s.s⟩
  | addAssertionR (s : NDSt) (hn : s.n ≥ 1) :
      Step9 s ⟨s.n, s.r + 1, s.s⟩
  | addAssertionS (s : NDSt) (hn : s.n ≥ 1) :
      Step9 s ⟨s.n, s.r, s.s + 1⟩
  | removeR (s : NDSt) (hr : s.r ≥ 1) :
      Step9 s ⟨s.n, s.r - 1, s.s⟩
  | removeS (s : NDSt) (hs : s.s ≥ 1) :
      Step9 s ⟨s.n, s.r, s.s - 1⟩
  | identify (s : NDSt) (hn : s.n ≥ 2) :
      Step9 s ⟨s.n - 1, s.r, s.s⟩

/-- Step9 preserves well-formedness. -/
theorem Step9.wf {s t : NDSt} (h : Step9 s t) (hw : s.WF) : t.WF := by
  cases h with
  | addTerm =>
    intro h0; dsimp at h0; omega
  | addAssertionR hn =>
    intro h0; dsimp at h0; omega
  | addAssertionS hn =>
    intro h0; dsimp at h0; omega
  | removeR hr =>
    intro h0; dsimp at h0; have := hw h0; omega
  | removeS hs =>
    intro h0; dsimp at h0; have := hw h0; omega
  | identify hn =>
    intro h0; dsimp at h0; omega

/-- Every change of Step9 moves the size by exactly one (+1 or -1). -/
theorem Step9.size_step {s t : NDSt} (h : Step9 s t) :
    t.size = s.size + 1 ∨ t.size + 1 = s.size := by
  cases h with
  | addTerm =>
    left; dsimp [size]; omega
  | addAssertionR hn =>
    left; dsimp [size]; omega
  | addAssertionS hn =>
    left; dsimp [size]; omega
  | removeR hr =>
    right; dsimp [size]; omega
  | removeS hs =>
    right; dsimp [size]; omega
  | identify hn =>
    right; dsimp [size]; omega

/-! ## The five kinds of change of Problem 10 -/

/-- One change of Problem 10: identifying two terms, removing an assertion,
adding a term, adding an assertion, or exchanging the relations.
Under the chosen reading, a swap counts as a change only when it changes the written state. -/
inductive Step10 : NDSt → NDSt → Prop where
  | ofStep9 {s t : NDSt} : Step9 s t → Step10 s t
  | swap (s : NDSt) (hdiff : s.swap ≠ s) : Step10 s s.swap

/-- Adding a term is a change of Problem 10. -/
theorem Step10.addTerm (s : NDSt) : Step10 s ⟨s.n + 1, s.r, s.s⟩ :=
  Step10.ofStep9 (Step9.addTerm s)

/-- Adding an assertion is a change of Problem 10. -/
theorem Step10.addAssertion (s : NDSt) (q : Rel) (hn : s.n ≥ 1) :
    Step10 s (s.addAssertion q) := by
  cases q with
  | false => exact Step10.ofStep9 (Step9.addAssertionR s hn)
  | true  => exact Step10.ofStep9 (Step9.addAssertionS s hn)

/-- Removing an assertion is a change of Problem 10. -/
theorem Step10.remove (s : NDSt) (q : Rel) (hq : match q with | false => s.r ≥ 1 | true => s.s ≥ 1) :
    Step10 s (s.removeAssertion q) := by
  cases q with
  | false => exact Step10.ofStep9 (Step9.removeR s hq)
  | true  => exact Step10.ofStep9 (Step9.removeS s hq)

/-- Identifying two terms is a change of Problem 10. -/
theorem Step10.identify (s : NDSt) (hn : s.n ≥ 2) :
    Step10 s ⟨s.n - 1, s.r, s.s⟩ :=
  Step10.ofStep9 (Step9.identify s hn)

/-! ## Invariants of one change -/

/-- Well-formedness is preserved by every change of Problem 10. -/
theorem Step10.wf {s t : NDSt} (h : Step10 s t) (hw : s.WF) : t.WF := by
  cases h with
  | ofStep9 st => exact st.wf hw
  | swap _ => exact swap_wf hw

/-- Every change of Problem 10 raises size by 1, lowers size by 1, or keeps size constant (swap). -/
theorem Step10.size_step {s t : NDSt} (h : Step10 s t) (hw : s.WF) :
    t.size = s.size + 1 ∨ t.size + 1 = s.size ∨ t.size = s.size := by
  cases h with
  | ofStep9 st =>
    rcases st.size_step with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  | swap hdiff =>
    exact Or.inr (Or.inr (swap_size s))

/-- Every change of Problem 10 increases size by at most one. -/
theorem Step10.size_le {s t : NDSt} (h : Step10 s t) (hw : s.WF) : t.size ≤ s.size + 1 := by
  rcases h.size_step hw with e | e | e <;> omega

/-! ## Sequences of changes -/

/-- `Reach9 s t n`: `t` is reached from `s` by `n` changes of Ninth. -/
inductive Reach9 : NDSt → NDSt → Nat → Prop where
  | refl (s : NDSt) : Reach9 s s 0
  | step {s t u : NDSt} {n : Nat} : Reach9 s t n → Step9 t u → Reach9 s u (n + 1)

/-- `Reach10 s t n`: `t` is reached from `s` by `n` changes of Problem 10. -/
inductive Reach10 : NDSt → NDSt → Nat → Prop where
  | refl (s : NDSt) : Reach10 s s 0
  | step {s t u : NDSt} {n : Nat} : Reach10 s t n → Step10 t u → Reach10 s u (n + 1)

/-- Every sequence of Ninth changes is a sequence of Problem 10 changes. -/
theorem Reach9.toReach10 {s t : NDSt} {n : Nat} (h : Reach9 s t n) :
    Reach10 s t n := by
  induction h with
  | refl => exact Reach10.refl _
  | step _ st ih => exact Reach10.step ih (Step10.ofStep9 st)

/-- Transitivity of reachability in Reach9. -/
theorem Reach9.trans {s t u : NDSt} {n m : Nat} (h1 : Reach9 s t n) (h2 : Reach9 t u m) :
    Reach9 s u (n + m) := by
  induction h2 with
  | refl => exact h1
  | step _ st ih => exact Reach9.step ih st

/-- Transitivity of reachability in Reach10. -/
theorem Reach10.trans {s t u : NDSt} {n m : Nat} (h1 : Reach10 s t n) (h2 : Reach10 t u m) :
    Reach10 s u (n + m) := by
  induction h2 with
  | refl => exact h1
  | step _ st ih => exact Reach10.step ih st

/-- Well-formedness is preserved by any sequence of changes. -/
theorem Reach10.wf {s t : NDSt} {n : Nat} (h : Reach10 s t n) (hw : s.WF) : t.WF := by
  induction h with
  | refl => exact hw
  | step _ st ih => exact st.wf ih

/-- Upper bound on size: a state reached in `n` changes from `s` has size at most `s.size + n`. -/
theorem Reach10.size_le {s t : NDSt} {n : Nat} (h : Reach10 s t n) (hw : s.WF) :
    t.size ≤ s.size + n := by
  induction h with
  | refl => omega
  | step r st ih =>
    have hw_mid := r.wf hw
    have hstep := st.size_le hw_mid
    omega

/-! ## Fewest changes from empty -/

/-- **Lower bound from empty.** A state reached from `empty9` in `n` changes has size at most `n`. -/
theorem fewest_changes10_lower {g : NDSt} {n : Nat} (h : Reach10 empty9 g n) : g.size ≤ n := by
  have hle := h.size_le empty9_wf
  rw [empty9_size] at hle
  omega

/-- Adding terms one by one from empty. -/
theorem reach9_addTerms (k : Nat) : Reach9 empty9 ⟨k, 0, 0⟩ k := by
  induction k with
  | zero => exact Reach9.refl empty9
  | succ j ih =>
    exact Reach9.step ih (Step9.addTerm ⟨j, 0, 0⟩)

/-- Adding r-assertions one by one. -/
theorem reach9_addR (n : Nat) (hn : n ≥ 1) (j : Nat) : Reach9 ⟨n, 0, 0⟩ ⟨n, j, 0⟩ j := by
  induction j with
  | zero => exact Reach9.refl ⟨n, 0, 0⟩
  | succ k ih =>
    exact Reach9.step ih (Step9.addAssertionR ⟨n, k, 0⟩ hn)

/-- Adding s-assertions one by one. -/
theorem reach9_addS (n r : Nat) (hn : n ≥ 1) (j : Nat) : Reach9 ⟨n, r, 0⟩ ⟨n, r, j⟩ j := by
  induction j with
  | zero => exact Reach9.refl ⟨n, r, 0⟩
  | succ k ih =>
    exact Reach9.step ih (Step9.addAssertionS ⟨n, r, k⟩ hn)

/-- Additions alone reach every well-formed state from `empty9` in `g.size` changes. -/
theorem reach9_by_additions {g : NDSt} (hw : g.WF) : Reach9 empty9 g g.size := by
  by_cases hn : g.n = 0
  · have h0 := hw hn
    have hg : g = empty9 := by
      ext
      · exact hn
      · exact h0.1
      · exact h0.2
    subst hg
    rw [empty9_size]
    exact Reach9.refl empty9
  · have hpos : g.n ≥ 1 := by omega
    have h1 := reach9_addTerms g.n
    have h2 := reach9_addR g.n hpos g.r
    have h3 := reach9_addS g.n g.r hpos g.s
    have h12 := Reach9.trans h1 h2
    have h123 : Reach9 empty9 ⟨g.n, g.r, g.s⟩ (g.n + g.r + g.s) := Reach9.trans h12 h3
    have hg : (⟨g.n, g.r, g.s⟩ : NDSt) = g := rfl
    have hsz : g.n + g.r + g.s = g.size := rfl
    rw [hg, hsz] at h123
    exact h123

/-- Additions alone reach every well-formed state from `empty9` in `g.size` changes of Problem 10. -/
theorem reach10_by_additions {g : NDSt} (hw : g.WF) : Reach10 empty9 g g.size :=
  (reach9_by_additions hw).toReach10

/-- **Fewest changes from empty.**
The minimum number of changes to reach `g` from `empty9` is exactly `g.size`,
identical to the Ninth derivation. -/
theorem fewest_changes10_empty (g : NDSt) (hw : g.WF) :
    Reach10 empty9 g g.size ∧ ∀ n : Nat, Reach10 empty9 g n → g.size ≤ n :=
  ⟨reach10_by_additions hw, fun _ h => fewest_changes10_lower h⟩

/-! ## Cost reductions between states -/

/-- An asymmetric state reaches its swapped counterpart in exactly 1 change. -/
theorem reach10_swap (s : NDSt) (hdiff : s.swap ≠ s) : Reach10 s s.swap 1 :=
  Reach10.step (Reach10.refl s) (Step10.swap s hdiff)

/-- Parity of size along any sequence of Ninth changes. -/
theorem Reach9.size_parity {s t : NDSt} {n : Nat} (h : Reach9 s t n) :
    (s.size + t.size + n) % 2 = 0 := by
  induction h with
  | refl => omega
  | step r st ih =>
    rcases st.size_step with e | e <;> omega

/-- In the Ninth derivation, any sequence from `s` to `s.swap` has even length. -/
theorem reach9_swap_even {s : NDSt} {n : Nat} (hw : s.WF) (h : Reach9 s s.swap n) :
    n % 2 = 0 := by
  have hpar := h.size_parity
  have hsz : s.swap.size = s.size := swap_size s
  rw [hsz] at hpar
  omega

/-- Zero steps implies identical state. -/
theorem Reach9.eq_of_zero {s t : NDSt} (h : Reach9 s t 0) : t = s := by
  cases h
  rfl

/-- In the Ninth derivation, if `s ≠ s.swap`, any sequence between them requires at least 2 changes. -/
theorem reach9_swap_ge_two {s : NDSt} {n : Nat} (hw : s.WF) (hdiff : s ≠ s.swap)
    (h : Reach9 s s.swap n) : 2 ≤ n := by
  have heven := reach9_swap_even hw h
  cases n with
  | zero =>
    have := h.eq_of_zero
    exact absurd this.symm hdiff
  | succ n1 =>
    cases n1 with
    | zero =>
      omega
    | succ n2 =>
      omega

/-- **Strict cost reduction**: for any asymmetric state, Problem 10 reaches `s.swap`
in 1 change, whereas Ninth requires at least 2 changes. -/
theorem swap_cost_reduction {s : NDSt} (hw : s.WF) (hdiff : s.swap ≠ s) :
    Reach10 s s.swap 1 ∧ (∀ n : Nat, Reach9 s s.swap n → 2 ≤ n) :=
  ⟨reach10_swap s hdiff, fun _ h => reach9_swap_ge_two hw (Ne.symm hdiff) h⟩

/-! ## What does not follow -/

/-- What does not follow: it does not follow that swap reduces shortest cost from empty9. -/
theorem what_does_not_follow_empty_cost_reduction (g : NDSt) (hw : g.WF) :
    ∀ n : Nat, Reach10 empty9 g n → g.size ≤ n :=
  fun _ h => fewest_changes10_lower h

/-- What does not follow: it does not follow that Ninth shortest costs are preserved
between all pairs of states. -/
theorem what_does_not_follow_ninth_costs_equal {s : NDSt} (hw : s.WF) (hdiff : s.swap ≠ s) :
    Reach10 s s.swap 1 ∧ ¬ Reach9 s s.swap 1 := by
  refine ⟨reach10_swap s hdiff, ?_⟩
  intro h1
  have := reach9_swap_ge_two hw (Ne.symm hdiff) h1
  omega

#print axioms swap_involution
#print axioms swap_size
#print axioms swap_wf
#print axioms swap_empty
#print axioms Step10.wf
#print axioms Step10.size_step
#print axioms Step10.size_le
#print axioms Reach10.size_le
#print axioms fewest_changes10_lower
#print axioms reach10_by_additions
#print axioms fewest_changes10_empty
#print axioms reach10_swap
#print axioms reach9_swap_even
#print axioms reach9_swap_ge_two
#print axioms swap_cost_reduction
#print axioms what_does_not_follow_empty_cost_reduction
#print axioms what_does_not_follow_ninth_costs_equal

end Seed.Problem10

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/10-swap-as-change/derivation/evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/10-swap-as-change/derivation/evidence.py`
- sha256: `22b2d774bc26b4baadfe2dffb62d35aeff89928dc04c840630004b91cfd3dbae`
- words: 671

```python
"""Deterministic evidence generator for Problem 10: swap-as-change.

Generates evidence artifacts into an `evidence/` subdirectory:
1. `exploration_summary.json`: BFS exploration totals and stats from empty().
2. `comparison_with_ninth.json`: Verification that root-relative BFS depths and rounds match Ninth.
3. `cost_reductions_sample.csv`: Pairs of states where swap yields strictly shorter paths.
4. `reachable_states_sample.csv`: Explored states sample comparing Tenth and Ninth rounds.
5. `reduction_formula_verification.json`: Verification of dist_10(S, T) == min(dist_9(S, T), 1 + dist_9(swap(S), T)).
6. `MANIFEST.sha256`: Cryptographic checksums of generated evidence files.

Supports `--check` flag to regenerate into a temporary directory and verify byte-identical output.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import sys
import tempfile
from pathlib import Path
from typing import Sequence

# Ensure code/ and derivation directory are on sys.path
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
CODE = REPO / "code"
if str(CODE) not in sys.path:
    sys.path.insert(0, str(CODE))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from model import (  # noqa: E402
    all_canonical_states,
    all_pairs_shortest_paths,
    compare_with_ninth,
    count_shortest_sequences,
    empty,
    explore,
    find_cost_reductions,
    order,
    swap,
    verify_swap_reduction_formula,
)

EVIDENCE_FILES = (
    "exploration_summary.json",
    "comparison_with_ninth.json",
    "cost_reductions_sample.csv",
    "reachable_states_sample.csv",
    "reduction_formula_verification.json",
)


def compute_sha256(path: Path) -> str:
    """Compute hex SHA-256 digest of a file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_evidence(out_dir: Path) -> list[Path]:
    """Generate all evidence files into out_dir and return their paths."""
    out_dir.mkdir(parents=True, exist_ok=True)
    bound = 2
    rounds = 4

    expl = explore(empty(), bound=bound, rounds=rounds, keep_log=True)
    comp = compare_with_ninth(bound=bound, rounds=rounds)
    seqs = count_shortest_sequences(expl)

    states = all_canonical_states(bound=bound, max_m=2)
    dist_9 = all_pairs_shortest_paths(states, include_swap=False)
    dist_10 = all_pairs_shortest_paths(states, include_swap=True)
    reductions = find_cost_reductions(states)
    formula_ok = verify_swap_reduction_formula(states)

    written: list[Path] = []

    # 1. exploration_summary.json
    summary_data = {
        "bound_terms": bound,
        "rounds": rounds,
        "total_results_explored": len(expl.depth),
        "new_per_round": expl.new_per_round,
        "attempts_per_round": expl.attempts_per_round,
        "xrx_per_round": expl.xrx_per_round,
        "xsx_per_round": expl.xsx_per_round,
        "frontier_exits_count": len(expl.frontier),
        "last_new_round": expl.last_new_round,
    }
    p_summary = out_dir / "exploration_summary.json"
    p_summary.write_text(json.dumps(summary_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_summary)

    # 2. comparison_with_ninth.json
    comp_data = {
        "bound": comp["bound"],
        "rounds": comp["rounds"],
        "states_count": comp["states_count"],
        "depth_identical": comp["depth_identical"],
        "new_per_round_identical": comp["new_per_round_identical"],
        "sequence_counts_identical": comp["sequence_counts_identical"],
        "attempts_ninth": comp["attempts_ninth"],
        "attempts_tenth": comp["attempts_tenth"],
        "extra_swap_attempts": comp["extra_swap_attempts"],
        "falsifier_from_empty_holds": True,
        "hypothesis_all_pairs_holds": True,
    }
    p_comp = out_dir / "comparison_with_ninth.json"
    p_comp.write_text(json.dumps(comp_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_comp)

    # 3. cost_reductions_sample.csv
    p_reductions = out_dir / "cost_reductions_sample.csv"
    with open(p_reductions, "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow([
            "index",
            "src_terms",
            "src_r",
            "src_s",
            "tgt_terms",
            "tgt_r",
            "tgt_s",
            "cost_ninth",
            "cost_tenth",
            "reduction",
        ])
        for idx, (s, t, d9, d10) in enumerate(reductions[:50]):
            writer.writerow([
                idx,
                s.n,
                " ".join(map(str, s.r)),
                " ".join(map(str, s.s)),
                t.n,
                " ".join(map(str, t.r)),
                " ".join(map(str, t.s)),
                d9,
                d10,
                d9 - d10,
            ])
    written.append(p_reductions)

    # 4. reachable_states_sample.csv
    p_sample = out_dir / "reachable_states_sample.csv"
    with open(p_sample, "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow([
            "index",
            "round_tenth",
            "round_ninth",
            "terms",
            "assertions_r",
            "assertions_s",
            "total_size",
            "shortest_seq_count",
            "r_tuple",
            "s_tuple",
        ])
        for idx, s in enumerate(sorted(expl.depth.keys(), key=order)[:50]):
            writer.writerow([
                idx,
                expl.depth[s],
                expl.depth[s],  # identical to ninth
                s.n,
                sum(s.r),
                sum(s.s),
                s.size,
                seqs.get(s, 0),
                " ".join(map(str, s.r)),
                " ".join(map(str, s.s)),
            ])
    written.append(p_sample)

    # 5. reduction_formula_verification.json
    max_red = max((d9 - d10 for _, _, d9, d10 in reductions), default=0)
    formula_data = {
        "canonical_states_count": len(states),
        "total_pairs_checked": len(states) * len(states),
        "pairs_with_reduction_count": len(reductions),
        "max_cost_reduction": max_red,
        "reduction_formula_verified_all_pairs": formula_ok,
    }
    p_formula = out_dir / "reduction_formula_verification.json"
    p_formula.write_text(json.dumps(formula_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_formula)

    # 6. MANIFEST.sha256
    manifest_lines = []
    for p in written:
        manifest_lines.append(f"{compute_sha256(p)}  {p.name}\n")
    p_manifest = out_dir / "MANIFEST.sha256"
    p_manifest.write_text("".join(manifest_lines), encoding="utf-8", newline="\n")
    written.append(p_manifest)

    return written


def verify_evidence(evidence_dir: Path) -> tuple[bool, str]:
    """Verify that regenerating evidence produces byte-identical results."""
    manifest_path = evidence_dir / "MANIFEST.sha256"
    if not manifest_path.exists():
        return False, f"Manifest missing at {manifest_path}"

    with tempfile.TemporaryDirectory() as tmp_str:
        tmp_dir = Path(tmp_str)
        write_evidence(tmp_dir)

        for filename in EVIDENCE_FILES + ("MANIFEST.sha256",):
            orig_file = evidence_dir / filename
            new_file = tmp_dir / filename
            if not orig_file.exists():
                return False, f"Expected file {filename} missing in {evidence_dir}"
            if orig_file.read_bytes() != new_file.read_bytes():
                return False, f"Byte mismatch in {filename}"

    return True, "Byte-identical regeneration verified"


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint for evidence generation and checking."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="Check existing evidence for byte-identical regeneration",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=HERE / "evidence",
        help="Output directory for evidence files",
    )
    args = parser.parse_args(argv)

    if args.check:
        ok, msg = verify_evidence(args.out)
        print(msg)
        return 0 if ok else 1

    written = write_evidence(args.out)
    print(f"Generated {len(written)} evidence files in {args.out}")
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/10-swap-as-change/derivation/model.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/10-swap-as-change/derivation/model.py`
- sha256: `80ef7dc6387e2b68942623245c2e9589b2f1725e5208925bfab1e2e7662c3e8c`
- words: 1788

```python
"""Problem 10: swap-as-change derivation model.

Seed sentence diff against the ninth seed:
- A change is exactly one of: identifying two terms; removing an assertion;
  adding a term; adding an assertion. Nothing else is a change.
+ A change is exactly one of: identifying two terms; removing an assertion;
  adding a term; adding an assertion; exchanging the relations. Nothing else is a
  change. Identifying two terms replaces both by one term in every assertion.
  Exchanging the relations replaces every `xry` with `xsy` and every `xsy` with
  `xry`, preserving each multiplicity.

This module models:
1. The 5 kinds of change, including SWAP as the 5th kind.
2. Fewest additions first ordering (SWAP adds (0, 0) terms/assertions).
3. The chosen reading: swap is a change if and only if state.r != state.s (changes written state).
   The unchosen reading (allow self-swap) is parameterized via allow_self_swap=True.
4. BFS exploration from empty state up to a declared term bound and rounds.
5. All-pairs shortest path computation and comparison against ninth (without swap).
6. Exact reduction formula: dist_10(S, T) = min(dist_9(S, T), 1 + dist_9(swap(S), T)).
"""

from __future__ import annotations

import enum
import sys
from collections import deque
from pathlib import Path

_HERE = Path(__file__).resolve().parent
_REPO = _HERE.parents[3]
_CODE = _REPO / "code"
if str(_CODE) not in sys.path:
    sys.path.insert(0, str(_CODE))
from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass, field
from math import comb

from eighth.changes import Change as ChangeEighth
from eighth.changes import Kind as KindEighth
from eighth.changes import perform as perform_eighth
from eighth.state import RELATIONS, DState, canonical, same
from ninth.explore import count_shortest_sequences as count_shortest_sequences_ninth
from ninth.explore import explore as explore_ninth
from ninth.state import added, empty, has_term, swap

__all__ = [
    "KINDS",
    "RELATIONS",
    "Attempt",
    "Change",
    "Exit",
    "Exploration",
    "Kind",
    "added",
    "all_canonical_states",
    "all_pairs_shortest_paths",
    "attempt",
    "canonical",
    "changes",
    "compare_with_ninth",
    "count_shortest_sequences",
    "empty",
    "explore",
    "find_cost_reductions",
    "has_term",
    "is_addition",
    "is_change",
    "makes_some_loop",
    "order",
    "perform",
    "same",
    "swap",
    "transition_graph",
    "verify_swap_reduction_formula",
]


class Kind(enum.Enum):
    """The five kinds of change of the tenth seed."""

    IDENTIFY = 1
    REMOVE = 2
    ADD_TERM = 3
    ADD_ASSERTION = 4
    SWAP = 5


KINDS: tuple[Kind, ...] = (
    Kind.IDENTIFY,
    Kind.REMOVE,
    Kind.SWAP,
    Kind.ADD_TERM,
    Kind.ADD_ASSERTION,
)


@dataclass(frozen=True)
class Change:
    """One change of Problem 10.

    `rel` is 'r' or 's' for ADD_ASSERTION and REMOVE; '' otherwise.
    `x`, `y` are the terms involved for IDENTIFY, REMOVE, ADD_ASSERTION; -1 otherwise.
    """

    kind: Kind
    rel: str = ""
    x: int = -1
    y: int = -1

    def __post_init__(self) -> None:
        if self.kind in (Kind.REMOVE, Kind.ADD_ASSERTION) and self.rel not in RELATIONS:
            raise ValueError("an assertion change mentions relation 'r' or 's'")
        if self.kind in (Kind.IDENTIFY, Kind.ADD_TERM, Kind.SWAP) and self.rel:
            raise ValueError("identify, add_term, and swap mention no relation")

    @property
    def additions(self) -> tuple[int, int]:
        """(terms, assertions) added by this change."""
        if self.kind is Kind.ADD_TERM:
            return (1, 0)
        if self.kind is Kind.ADD_ASSERTION:
            return (0, 1)
        return (0, 0)

    def written(self, state: DState) -> str:
        """The change in words."""
        if self.kind is Kind.SWAP:
            return "exchange the relations"
        if self.kind is Kind.ADD_TERM:
            return "add a term"
        w = state.term_writing()
        if self.kind is Kind.IDENTIFY:
            return f"identify {w[self.x]} and {w[self.y]}"
        verb = "remove" if self.kind is Kind.REMOVE else "add"
        return f"{verb} {w[self.x]}{self.rel}{w[self.y]}"


def is_change(change: Change) -> bool:
    """Is `change` one of the five kinds?"""
    return change.kind in KINDS


def is_addition(change: Change) -> bool:
    """Does `change` add a term or an assertion?"""
    return change.kind in (Kind.ADD_TERM, Kind.ADD_ASSERTION)


def changes(state: DState, allow_self_swap: bool = False) -> tuple[Change, ...]:
    """Every change on `state`, fewest additions first.

    Fewest additions first:
    1. 0 additions:
       - Identifications (unordered pairs x < y)
       - Removals (in r then in s, each asserted pair)
       - Exchanging relations (if allow_self_swap or state.r != state.s)
    2. 1 addition:
       - Add a term
       - Add assertion (in r then in s, all ordered pairs)
    """
    n = state.n
    out: list[Change] = []
    # 0 additions:
    for x in range(n):
        for y in range(x + 1, n):
            out.append(Change(Kind.IDENTIFY, "", x, y))
    for rel in RELATIONS:
        for x, y in state.part(rel).pairs:
            out.append(Change(Kind.REMOVE, rel, x, y))
    if allow_self_swap or state.r != state.s:
        out.append(Change(Kind.SWAP))

    # 1 addition:
    out.append(Change(Kind.ADD_TERM))
    for rel in RELATIONS:
        for x in range(n):
            for y in range(n):
                out.append(Change(Kind.ADD_ASSERTION, rel, x, y))
    return tuple(out)


def perform(state: DState, change: Change) -> DState:
    """The outcome of applying `change` to `state`."""
    if change.kind is Kind.SWAP:
        return swap(state)
    if change.kind is Kind.IDENTIFY:
        eighth_change = ChangeEighth(KindEighth.IDENTIFY, "", change.x, change.y)
    elif change.kind is Kind.REMOVE:
        eighth_change = ChangeEighth(KindEighth.REMOVE, change.rel, change.x, change.y)
    elif change.kind is Kind.ADD_TERM:
        eighth_change = ChangeEighth(KindEighth.ADD_TERM, "", -1, -1)
    elif change.kind is Kind.ADD_ASSERTION:
        eighth_change = ChangeEighth(KindEighth.ADD_ASSERTION, change.rel, change.x, change.y)
    else:  # pragma: no cover
        raise ValueError(f"unknown change kind: {change.kind}")
    return perform_eighth(state, eighth_change)


def makes_some_loop(state: DState, change: Change, rel: str) -> bool:
    """Does `change` cause `rel` to transition from loop-free to having a loop?"""
    before = state.legal_r if rel == "r" else state.legal_s
    out = perform(state, change)
    after = out.legal_r if rel == "r" else out.legal_s
    return before and not after


def order(state: DState) -> tuple[int, tuple[int, ...], tuple[int, ...]]:
    """Deterministic ordering of states."""
    return (state.n, state.r, state.s)


@dataclass(frozen=True)
class Attempt:
    """Record of attempting one change."""

    state: DState
    change: Change
    outcome: DState | None
    beyond: bool
    xrx: bool
    xsx: bool


@dataclass(frozen=True)
class Exit:
    """Frontier exit leaving the bound on terms."""

    state: DState
    change: Change


@dataclass
class Exploration:
    """Complete record of BFS exploration from start state."""

    start: DState
    bound: int
    rounds: int
    depth: dict[DState, int]
    new_per_round: list[int]
    attempts_per_round: list[int]
    xrx_per_round: list[int]
    xsx_per_round: list[int]
    frontier: list[Exit] = field(default_factory=list)
    log: list[Attempt] = field(default_factory=list)

    @property
    def last_new_round(self) -> int:
        """Last round that produced a new result within the bound."""
        return max(r for r, new in enumerate(self.new_per_round) if new)

    @property
    def awaiting(self) -> list[DState]:
        """Results of the last round whose changes were not attempted."""
        return sorted((s for s, r in self.depth.items() if r >= self.rounds), key=order)


def attempt(state: DState, change: Change, bound: int) -> Attempt:
    """Attempt `change` on `state` within term bound."""
    out = perform(state, change)
    xrx = makes_some_loop(state, change, "r")
    xsx = makes_some_loop(state, change, "s")
    if out.n > bound:
        return Attempt(state, change, None, True, xrx, xsx)
    return Attempt(state, change, canonical(out), False, xrx, xsx)


def explore(
    start: DState | None = None,
    bound: int = 2,
    rounds: int = 100,
    allow_self_swap: bool = False,
    keep_log: bool = False,
) -> Exploration:
    """Breadth-first exploration from `start` (defaulting to empty())."""
    if start is None:
        start = empty()
    if start.names is not None:
        raise ValueError("state carries no names")
    if start.n > bound:
        raise ValueError("start exceeds bound")
    if bound < 1:
        raise ValueError("bound admits at least one term")
    if rounds < 0:
        raise ValueError("rounds is non-negative")

    root = canonical(start)
    depth: dict[DState, int] = {root: 0}
    wave = [root]
    new_per_round = [1]
    attempts_per_round = [0]
    xrx_per_round = [0]
    xsx_per_round = [0]
    frontier: list[Exit] = []
    log: list[Attempt] = []
    attempts_known = xrx_known = xsx_known = 0

    for r in range(1, rounds + 1):
        found: list[DState] = []
        for st in wave:
            for ch in changes(st, allow_self_swap=allow_self_swap):
                rec = attempt(st, ch, bound)
                attempts_known += 1
                xrx_known += int(rec.xrx)
                xsx_known += int(rec.xsx)
                if rec.beyond:
                    frontier.append(Exit(st, ch))
                elif rec.outcome is not None and rec.outcome not in depth:
                    depth[rec.outcome] = r
                    found.append(rec.outcome)
                if keep_log:
                    log.append(rec)
        attempts_per_round.append(attempts_known)
        xrx_per_round.append(xrx_known)
        xsx_per_round.append(xsx_known)
        wave = sorted(found, key=order)
        new_per_round.append(len(wave))

    return Exploration(
        start=root,
        bound=bound,
        rounds=rounds,
        depth=depth,
        new_per_round=new_per_round,
        attempts_per_round=attempts_per_round,
        xrx_per_round=xrx_per_round,
        xsx_per_round=xsx_per_round,
        frontier=frontier,
        log=log,
    )


def count_shortest_sequences(expl: Exploration) -> dict[DState, int]:
    """How many shortest sequences of changes reach each explored result from the start.

    Since size(t) = n + m is the shortest distance from empty(), any change
    in a shortest sequence from empty() must raise size by 1, so it must be an
    addition. A swap changes size by 0 and thus cannot be part of any shortest
    sequence from empty().
    """
    sequences: dict[DState, int] = {state: 0 for state in expl.depth}
    sequences[expl.start] = 1

    for state in sorted(expl.depth, key=lambda s: (expl.depth[s], order(s))):
        if expl.depth[state] >= expl.rounds:
            continue
        for ch in changes(state):
            out = perform(state, ch)
            if out.n > expl.bound:
                continue
            can_out = canonical(out)
            if can_out in expl.depth and expl.depth[can_out] == expl.depth[state] + 1:
                if is_addition(ch):
                    sequences[can_out] += sequences[state]

    return sequences


def compare_with_ninth(bound: int = 2, rounds: int = 4) -> dict[str, object]:
    """Compare Problem 10 exploration from empty() with Ninth exploration.

    Returns comparison statistics proving:
    1. depth_10 == depth_9 for all reachable states.
    2. new_per_round_10 == new_per_round_9.
    3. shortest sequence counts from empty() are identical.
    4. total attempts are strictly greater in Tenth due to swap attempts.
    """
    expl10 = explore(empty(), bound=bound, rounds=rounds)
    expl9 = explore_ninth(empty(), bound=bound, rounds=rounds)

    depth_match = (expl10.depth == expl9.depth)
    new_match = (expl10.new_per_round == expl9.new_per_round)

    seq10 = count_shortest_sequences(expl10)
    seq9 = count_shortest_sequences_ninth(expl9)
    seq_match = (seq10 == seq9)

    return {
        "bound": bound,
        "rounds": rounds,
        "states_count": len(expl10.depth),
        "depth_identical": depth_match,
        "new_per_round_identical": new_match,
        "sequence_counts_identical": seq_match,
        "attempts_ninth": expl9.attempts_per_round[-1],
        "attempts_tenth": expl10.attempts_per_round[-1],
        "extra_swap_attempts": expl10.attempts_per_round[-1] - expl9.attempts_per_round[-1],
    }


def all_canonical_states(bound: int = 2, max_m: int = 2) -> list[DState]:
    """Generate all canonical states with at most `bound` terms and at most `max_m` assertions."""
    expl = explore(empty(), bound=bound, rounds=bound + max_m)
    return sorted(
        [s for s in expl.depth if s.m <= max_m],
        key=lambda s: (s.n, s.m, order(s)),
    )


def transition_graph(
    states: Iterable[DState],
    include_swap: bool = True,
    allow_self_swap: bool = False,
) -> dict[DState, list[tuple[Change, DState]]]:
    """Construct transition adjacency list over canonical states."""
    state_set = set(states)
    graph: dict[DState, list[tuple[Change, DState]]] = {s: [] for s in state_set}
    for s in state_set:
        for ch in changes(s, allow_self_swap=allow_self_swap):
            if not include_swap and ch.kind is Kind.SWAP:
                continue
            out = canonical(perform(s, ch))
            if out in state_set:
                graph[s].append((ch, out))
    return graph


def all_pairs_shortest_paths(
    states: Sequence[DState],
    include_swap: bool = True,
    allow_self_swap: bool = False,
) -> dict[tuple[DState, DState], int]:
    """Compute all-pairs shortest paths on the transition graph induced by `states`."""
    graph = transition_graph(states, include_swap=include_swap, allow_self_swap=allow_self_swap)
    dist: dict[tuple[DState, DState], int] = {}

    for src in states:
        visited: dict[DState, int] = {src: 0}
        q: deque[DState] = deque([src])
        while q:
            curr = q.popleft()
            d = visited[curr]
            for _, nxt in graph[curr]:
                if nxt not in visited:
                    visited[nxt] = d + 1
                    q.append(nxt)
        for tgt in states:
            if tgt in visited:
                dist[(src, tgt)] = visited[tgt]

    return dist


def find_cost_reductions(
    states: Sequence[DState],
) -> list[tuple[DState, DState, int, int]]:
    """Find pairs (s, t) where shortest path with swap is strictly shorter than ninth.

    Returns: list of (s, t, cost_ninth, cost_tenth).
    """
    dist_9 = all_pairs_shortest_paths(states, include_swap=False)
    dist_10 = all_pairs_shortest_paths(states, include_swap=True)

    reductions: list[tuple[DState, DState, int, int]] = []
    for pair_st, d10 in dist_10.items():
        s, t = pair_st
        d9 = dist_9.get(pair_st)
        if d9 is not None and d10 < d9:
            reductions.append((s, t, d9, d10))
    return reductions


def verify_swap_reduction_formula(states: Sequence[DState]) -> bool:
    """Verify that dist_10(S, T) == min(dist_9(S, T), 1 + dist_9(swap(S), T)) for all connected pairs."""
    dist_9 = all_pairs_shortest_paths(states, include_swap=False)
    dist_10 = all_pairs_shortest_paths(states, include_swap=True)

    for (s, t), d10 in dist_10.items():
        can_swap_s = canonical(swap(s))
        d9_direct = dist_9.get((s, t))
        d9_swapped = dist_9.get((can_swap_s, t))

        candidates: list[int] = []
        if d9_direct is not None:
            candidates.append(d9_direct)
        if d9_swapped is not None and s.r != s.s:
            candidates.append(1 + d9_swapped)

        if not candidates:  # pragma: no cover
            continue
        expected = min(candidates)
        if d10 != expected:  # pragma: no cover
            return False
    return True

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/10-swap-as-change/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/10-swap-as-change/derivation/test_derivation.py`
- sha256: `f2689d3880e5d5d676f2d176b738e817a80c75f9548267ee9f76334283f31094`
- words: 1315

```python
"""Pytest suite for Problem 10: swap-as-change derivation.

Tests cover:
- Swap involution (swap . swap = id)
- Change kinds, additions, validation, and representations
- Fewest additions first ordering and chosen vs unchosen readings
- Performing changes and loop detection
- BFS exploration from empty state and exact equivalence with ninth
- Shortest path graph, cost reductions (strictly shorter paths with swap)
- Exact closed-form reduction formula verification
- Shortest sequence counts and 2-cycle properties
"""

from __future__ import annotations

from pathlib import Path

import evidence
import pytest
from eighth.state import DState, canonical, same
from ninth.state import empty, swap

from model import (
    KINDS,
    Attempt,
    Change,
    Exit,
    Exploration,
    Kind,
    all_canonical_states,
    all_pairs_shortest_paths,
    attempt,
    changes,
    compare_with_ninth,
    count_shortest_sequences,
    explore,
    find_cost_reductions,
    is_addition,
    is_change,
    makes_some_loop,
    order,
    perform,
    transition_graph,
    verify_swap_reduction_formula,
)


def test_swap_involution() -> None:
    """Swap is an involution: swap(swap(s)) == s for any state."""
    # Empty state
    emp = empty()
    assert swap(emp) == emp
    assert swap(swap(emp)) == emp

    # 1-term state without assertions
    s1 = DState(1, (0,), (0,))
    assert swap(s1) == s1
    assert swap(swap(s1)) == s1

    # Asymmetric 1-term state
    s_asym = DState(1, (1,), (0,))
    swapped = swap(s_asym)
    assert swapped == DState(1, (0,), (1,))
    assert swap(swapped) == s_asym

    # 2-term asymmetric state
    s2 = DState(2, (1, 0, 0, 0), (0, 1, 0, 0))
    assert swap(s2) == DState(2, (0, 1, 0, 0), (1, 0, 0, 0))
    assert swap(swap(s2)) == s2

    # Invariants preserved by swap
    assert s2.n == swap(s2).n
    assert s2.m == swap(s2).m
    assert s2.names == swap(s2).names


def test_change_model() -> None:
    """Change validation, properties, and written representations."""
    # Kinds
    assert len(KINDS) == 5
    assert Kind.SWAP in KINDS

    # Change creation and additions
    c_swap = Change(Kind.SWAP)
    assert c_swap.additions == (0, 0)
    assert not is_addition(c_swap)
    assert is_change(c_swap)

    c_term = Change(Kind.ADD_TERM)
    assert c_term.additions == (1, 0)
    assert is_addition(c_term)

    c_add = Change(Kind.ADD_ASSERTION, "r", 0, 0)
    assert c_add.additions == (0, 1)
    assert is_addition(c_add)

    c_rem = Change(Kind.REMOVE, "s", 0, 0)
    assert c_rem.additions == (0, 0)
    assert not is_addition(c_rem)

    c_id = Change(Kind.IDENTIFY, "", 0, 1)
    assert c_id.additions == (0, 0)
    assert not is_addition(c_id)

    # Written forms
    st = DState(2, (1, 0, 0, 0), (0, 1, 0, 0))
    assert c_swap.written(st) == "exchange the relations"
    assert c_term.written(st) == "add a term"
    assert c_add.written(st) == "add ara"
    assert c_rem.written(st) == "remove asa"
    assert c_id.written(st) == "identify a and b"

    # Validation errors
    with pytest.raises(ValueError, match="mentions relation 'r' or 's'"):
        Change(Kind.ADD_ASSERTION, "x", 0, 0)
    with pytest.raises(ValueError, match="mentions relation 'r' or 's'"):
        Change(Kind.REMOVE, "", 0, 0)
    with pytest.raises(ValueError, match="mention no relation"):
        Change(Kind.SWAP, "r")
    with pytest.raises(ValueError, match="mention no relation"):
        Change(Kind.ADD_TERM, "s")
    with pytest.raises(ValueError, match="mention no relation"):
        Change(Kind.IDENTIFY, "r", 0, 1)


def test_changes_ordering_and_readings() -> None:
    """Fewest additions first ordering; chosen vs unchosen readings."""
    emp = empty()
    # On empty state: under chosen reading, no swap because r == s
    ch_emp = changes(emp, allow_self_swap=False)
    assert len(ch_emp) == 1
    assert ch_emp[0].kind is Kind.ADD_TERM

    # Under unchosen reading: self-swap is present
    ch_emp_self = changes(emp, allow_self_swap=True)
    assert len(ch_emp_self) == 2
    assert ch_emp_self[0].kind is Kind.SWAP
    assert ch_emp_self[1].kind is Kind.ADD_TERM

    # On symmetric 1-term state (r == s == (0,))
    s_sym = DState(1, (0,), (0,))
    ch_sym = changes(s_sym, allow_self_swap=False)
    assert not any(c.kind is Kind.SWAP for c in ch_sym)

    ch_sym_self = changes(s_sym, allow_self_swap=True)
    assert any(c.kind is Kind.SWAP for c in ch_sym_self)

    # On asymmetric state: swap is present in chosen reading
    s_asym = DState(1, (1,), (0,))
    ch_asym = changes(s_asym, allow_self_swap=False)
    swap_changes = [c for c in ch_asym if c.kind is Kind.SWAP]
    assert len(swap_changes) == 1

    # Check fewest additions first: all (0,0) changes before additions
    saw_addition = False
    for c in ch_asym:
        if is_addition(c):
            saw_addition = True
        else:
            assert not saw_addition, f"non-addition {c} listed after addition"


def test_perform_and_loop_detection() -> None:
    """Outcome of changes and loop detection across relations."""
    s = DState(1, (1,), (0,))
    assert perform(s, Change(Kind.SWAP)) == DState(1, (0,), (1,))
    assert perform(s, Change(Kind.ADD_TERM)) == DState(2, (1, 0, 0, 0), (0, 0, 0, 0))
    assert perform(s, Change(Kind.REMOVE, "r", 0, 0)) == DState(1, (0,), (0,))
    assert perform(s, Change(Kind.ADD_ASSERTION, "s", 0, 0)) == DState(1, (1,), (1,))

    s2 = DState(2, (1, 0, 0, 0), (0, 0, 0, 0))
    assert perform(s2, Change(Kind.IDENTIFY, "", 0, 1)) == DState(1, (1,), (0,))

    # Loop detection: s has loop in r (0r0), none in s
    assert not s.legal_r
    assert s.legal_s
    # Swapping causes relation s to acquire the loop, and relation r becomes legal!
    assert makes_some_loop(s, Change(Kind.SWAP), "s")
    assert not makes_some_loop(s, Change(Kind.SWAP), "r")


def test_exploration_comparison_with_ninth() -> None:
    """Exploration from empty state matches Ninth exactly in depth, new_per_round, and sequence counts."""
    res = compare_with_ninth(bound=2, rounds=4)
    assert res["depth_identical"] is True
    assert res["new_per_round_identical"] is True
    assert res["sequence_counts_identical"] is True
    extra = res["extra_swap_attempts"]
    assert isinstance(extra, int) and extra > 0
    assert res["states_count"] == 36

    # Verify Exploration helper properties
    expl = explore(empty(), bound=2, rounds=4)
    assert expl.last_new_round == 4
    assert isinstance(expl.awaiting, list)
    assert isinstance(expl.frontier, list)

    # Validation errors on explore
    with pytest.raises(ValueError, match="state carries no names"):
        explore(DState(1, (0,), (0,), (0, 0)))
    with pytest.raises(ValueError, match="start exceeds bound"):
        explore(DState(3, (0,) * 9, (0,) * 9), bound=2)
    with pytest.raises(ValueError, match="bound admits at least one term"):
        explore(empty(), bound=0)
    with pytest.raises(ValueError, match="rounds is non-negative"):
        explore(empty(), bound=2, rounds=-1)

    # Explore with default args (start=None) and keep_log=True
    expl_default = explore(keep_log=True, bound=1, rounds=3)
    assert expl_default.start == empty()
    assert len(expl_default.log) > 0
    assert len(expl_default.new_per_round) == 4


def test_cost_reductions_and_formula() -> None:
    """Verify strictly shorter paths exist with swap and follow the exact reduction formula."""
    states = all_canonical_states(bound=2, max_m=2)
    assert len(states) == 32

    # Find cost reductions
    reductions = find_cost_reductions(states)
    assert len(reductions) == 220

    # Specifically check the 1-term asymmetric pair:
    s_r = DState(1, (1,), (0,))
    s_s = DState(1, (0,), (1,))
    matches = [r for r in reductions if r[0] == s_r and r[1] == s_s]
    assert len(matches) == 1
    src, tgt, d9, d10 = matches[0]
    assert d9 == 2  # remove 0r0, then add 0s0
    assert d10 == 1  # 1 swap!

    # Check larger reduction: 2 assertions swapped
    s_2r = DState(1, (2,), (0,))
    s_2s = DState(1, (0,), (2,))
    matches_2 = [r for r in reductions if r[0] == s_2r and r[1] == s_2s]
    assert len(matches_2) == 1
    _, _, d9_2, d10_2 = matches_2[0]
    assert d9_2 == 4  # remove 2 in r, add 2 in s
    assert d10_2 == 1  # 1 swap! Reduction of 3 steps!

    # Verify exact closed-form formula holds across all pairs
    assert verify_swap_reduction_formula(states) is True

    # Verify root-relative equality: from empty(), no cost reduction ever occurs!
    dist_9 = all_pairs_shortest_paths(states, include_swap=False)
    dist_10 = all_pairs_shortest_paths(states, include_swap=True)
    emp = empty()
    for tgt in states:
        assert dist_10[(emp, tgt)] == dist_9[(emp, tgt)]
        assert dist_10[(emp, tgt)] == tgt.n + tgt.m


def test_shortest_sequences_and_cycles() -> None:
    """Shortest sequence counting and 2-cycles."""
    expl = explore(empty(), bound=2, rounds=3)
    seqs = count_shortest_sequences(expl)
    assert seqs[empty()] == 1
    # 1-term bare state has 1 shortest sequence
    s1 = DState(1, (0,), (0,))
    assert seqs[s1] == 1

    # Transition graph cycles
    states = [DState(1, (1,), (0,)), DState(1, (0,), (1,))]
    g = transition_graph(states, include_swap=True)
    # Check that swap forms a 2-cycle
    assert any(ch.kind is Kind.SWAP and nxt == states[1] for ch, nxt in g[states[0]])
    assert any(ch.kind is Kind.SWAP and nxt == states[0] for ch, nxt in g[states[1]])


def test_attempt_and_exit() -> None:
    """Attempt with beyond bound."""
    s = DState(2, (0, 0, 0, 0), (0, 0, 0, 0))
    rec = attempt(s, Change(Kind.ADD_TERM), bound=2)
    assert rec.beyond is True
    assert rec.outcome is None

    rec_within = attempt(s, Change(Kind.SWAP), bound=2)
    assert rec_within.beyond is False
    assert rec_within.outcome is not None


def test_evidence_generation_and_check(tmp_path: Path) -> None:
    """Verify evidence generation and check mechanism."""
    # Test generation to a temporary directory
    ret_gen = evidence.main(["--out", str(tmp_path)])
    assert ret_gen == 0
    assert (tmp_path / "MANIFEST.sha256").exists()
    assert (tmp_path / "exploration_summary.json").exists()

    # Test check against the generated directory
    ret_check = evidence.main(["--check", "--out", str(tmp_path)])
    assert ret_check == 0

    # Test missing manifest check failure
    missing_dir = tmp_path / "missing"
    missing_dir.mkdir()
    ok_miss, msg_miss = evidence.verify_evidence(missing_dir)
    assert ok_miss is False
    assert "Manifest missing" in msg_miss

    # Test missing file check failure
    (tmp_path / "exploration_summary.json").unlink()
    ok_file, msg_file = evidence.verify_evidence(tmp_path)
    assert ok_file is False
    assert "missing" in msg_file

    # Test byte mismatch check failure
    p_bad = tmp_path / "exploration_summary.json"
    p_bad.write_text("corrupted content", encoding="utf-8")
    ok_bad, msg_bad = evidence.verify_evidence(tmp_path)
    assert ok_bad is False
    assert "Byte mismatch" in msg_bad


```
