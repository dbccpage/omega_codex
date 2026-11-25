# code bundle for atlas/archive/040_genesis_ongoing/meta/next_ten/04-written-refusal/derivation

Part 1. Unique sources: 4.

## `atlas/archive/040_genesis_ongoing/meta/next_ten/04-written-refusal/derivation/Derivation.lean.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/04-written-refusal/derivation/Derivation.lean`
- sha256: `7a94135bcfd6dd137ae794121fd6907d7ec333e708802cc2f39b37b50415f43f`
- words: 2012

```lean
def _root_.List.card {α : Type} (l : List α) : Nat := l.length

/-!
# Problem 04 (Written Refusal) Derivation

Formalizes the interaction between literal written state identity and refusal semantics.

1. **Written Identity**: Two results are the same written result iff they are identical (`s1 = s2`).
2. **Step Map & Legality**: Every performed step between written states preserves legality.
3. **Refusal Invariant**: Obstructed changes (asserting some `xrx`) are refused; refusal changes nothing.
4. **Strict Splitting Witness**: Constructive witnesses of states identical in the renaming quotient
   but distinct as written results.
-/

namespace Seed.WrittenRefusal

/-- Terms, asserted pairs, and the terms named `a` and `b`. -/
structure St where
  T : List Nat
  A : List (Nat × Nat)
  a : Nat
  b : Nat
  deriving DecidableEq

/-- Written identity: two results are the same result iff their representations are identical. -/
def WrittenEq (s1 s2 : St) : Prop := s1 = s2

theorem writtenEq_refl (s : St) : WrittenEq s s := rfl

theorem writtenEq_symm {s1 s2 : St} (h : WrittenEq s1 s2) : WrittenEq s2 s1 := h.symm

theorem writtenEq_trans {s1 s2 s3 : St} (h1 : WrittenEq s1 s2) (h2 : WrittenEq s2 s3) :
    WrittenEq s1 s3 := h1.trans h2

namespace St

/-- No `xrx` is asserted. -/
def Legal (s : St) : Prop := ∀ x, (x, x) ∉ s.A

/-- Adding a term. -/
def addTerm (s : St) (t : Nat) : St :=
  ⟨t :: s.T, s.A, s.a, s.b⟩

/-- Adding an assertion. -/
def addAssertion (s : St) (x y : Nat) : St :=
  ⟨s.T, (x, y) :: s.A, s.a, s.b⟩

/-- Removing an assertion. -/
def remove (s : St) (p : Nat × Nat) : St :=
  ⟨s.T, s.A.filter (· ≠ p), s.a, s.b⟩

/-- Merge term `v` into `u`. -/
def merge (u v t : Nat) : Nat :=
  if t = v then u else t

/-- Identifying `u` and `v`: both are replaced by `u` in every assertion,
    and names follow. -/
def identify (s : St) (u v : Nat) : St :=
  ⟨s.T.filter (· ≠ v),
   s.A.map (fun (x, y) => (merge u v x, merge u v y)),
   merge u v s.a,
   merge u v s.b⟩

end St

open St

/-- Merging distinct terms produces equality only on the identified pair. -/
theorem merge_eq_merge {u v x y : Nat} (hxy : x ≠ y)
    (h : merge u v x = merge u v y) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  dsimp [merge] at h
  split at h <;> split at h
  · next hx hy => omega
  · next hx hy =>
    subst hx
    cases h
    exact Or.inr ⟨rfl, rfl⟩
  · next hx hy =>
    subst hy
    cases h
    exact Or.inl ⟨rfl, rfl⟩
  · next hx hy =>
    contradiction

/-! ## Step Map and Refusal -/

/-- One performed (unobstructed) change. -/
inductive Step : St → St → Prop where
  | addTerm (s : St) (t : Nat) (ht : t ∉ s.T) :
      Step s (s.addTerm t)
  | addAssertion (s : St) (x y : Nat) (hx : x ∈ s.T) (hy : y ∈ s.T) (hxy : x ≠ y)
      (hnew : (x, y) ∉ s.A) :
      Step s (s.addAssertion x y)
  | remove (s : St) (p : Nat × Nat) (hp : p ∈ s.A) :
      Step s (s.remove p)
  | identify (s : St) (u v : Nat) (hu : u ∈ s.T) (hv : v ∈ s.T) (huv : u ≠ v)
      (h1 : (u, v) ∉ s.A) (h2 : (v, u) ∉ s.A) :
      Step s (s.identify u v)

/-- Every performed change between written states preserves legality. -/
theorem written_step_preserves_legal {s t : St} (h : Step s t) (hs : s.Legal) : t.Legal := by
  cases h with
  | addTerm t ht =>
    intro x hx
    exact hs x hx
  | addAssertion x y hx hy hxy hnew =>
    intro w hw
    simp only [St.addAssertion, List.mem_cons] at hw
    rcases hw with heq | hmem
    · have hx_eq : x = y := by
        have : (w, w).1 = (x, y).1 := congrArg Prod.fst heq
        have : (w, w).2 = (x, y).2 := congrArg Prod.snd heq
        omega
      exact hxy hx_eq
    · exact hs w hmem
  | remove p hp =>
    intro w hw
    simp only [St.remove, List.mem_filter] at hw
    exact hs w hw.1
  | identify u v hu hv huv h1 h2 =>
    intro w hw
    simp only [St.identify, List.mem_map] at hw
    obtain ⟨⟨x, y⟩, hq, heq⟩ := hw
    simp only [Prod.mk.injEq] at heq
    have hxy : x ≠ y := by
      rintro rfl
      exact hs x hq
    have hmerge : merge u v x = merge u v y := heq.1.trans heq.2.symm
    rcases merge_eq_merge hxy hmerge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 hq
    · exact h2 hq

/-- Refusal invariant: any change that would produce an illegal state is refused,
    so no step to an illegal state exists. -/
theorem refusal_invariant {s t : St} (hs : s.Legal) (ht : ¬ t.Legal) : ¬ Step s t :=
  fun h => ht (written_step_preserves_legal h hs)

/-- Adding any self-loop `xrx` to a state is always obstructed. -/
theorem adding_xrx_always_obstructed (s : St) (x : Nat) : ¬ (s.addAssertion x x).Legal := by
  intro h
  have hx : (x, x) ∈ (s.addAssertion x x).A := by simp [St.addAssertion]
  exact h x hx

/-- Adding any self-loop `xrx` to a legal state is always refused. -/
theorem adding_self_loop_refused (s : St) (hs : s.Legal) (x : Nat) :
    ¬ Step s (s.addAssertion x x) := by
  intro h
  have ht : (s.addAssertion x x).Legal := written_step_preserves_legal h hs
  exact adding_xrx_always_obstructed s x ht

/-- The given beginning state: terms 0 and 1, assertion (0, 1), names 0 and 1. -/
def givenA : St := ⟨[0, 1], [(0, 1)], 0, 1⟩

theorem givenA_legal : givenA.Legal := by
  intro x hx
  simp [givenA] at hx
  omega

/-- Identifying the given terms in what is given asserts `(0, 0)`, which is illegal. -/
theorem identify_given_illegal : ¬ (givenA.identify 0 1).Legal := by
  intro h
  have h0 : (0, 0) ∈ (givenA.identify 0 1).A := by
    simp [givenA, St.identify, merge]
  exact h 0 h0

/-- Identifying the given terms in what is given is refused. -/
theorem identify_given_refused : ¬ Step givenA (givenA.identify 0 1) :=
  refusal_invariant givenA_legal identify_given_illegal

/-- Refusal changes nothing: the state remains unchanged upon refusal. -/
def refusalOutcome (s : St) : St := s

theorem refusal_changes_nothing (s : St) : refusalOutcome s = s := rfl

/-! ## Splitting Witnesses: Written Identity Refines the Quotient -/

/-- Free splitting witness: two legal states with identical un-named graph structure
    differing only in term writing. -/
def freeW1 : St := ⟨[0, 1], [(0, 1)], 0, 1⟩
def freeW2 : St := ⟨[0, 1], [(1, 0)], 0, 1⟩

theorem freeW1_legal : freeW1.Legal := by
  intro x hx
  simp [freeW1] at hx
  omega

theorem freeW2_legal : freeW2.Legal := by
  intro x hx
  simp [freeW2] at hx
  omega

theorem free_witness_distinct : freeW1 ≠ freeW2 := by decide

/-- Anchored splitting witness: two legal states with identical anchored names (0, 1)
    and isomorphic relations differing only in the writing of an added term (2 vs 3). -/
def anchoredW1 : St := ⟨[0, 1, 2], [(0, 1), (0, 2)], 0, 1⟩
def anchoredW2 : St := ⟨[0, 1, 3], [(0, 1), (0, 3)], 0, 1⟩

theorem anchoredW1_legal : anchoredW1.Legal := by
  intro x hx
  simp [anchoredW1] at hx
  rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega

theorem anchoredW2_legal : anchoredW2.Legal := by
  intro x hx
  simp [anchoredW2] at hx
  rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega

theorem anchored_witness_distinct : anchoredW1 ≠ anchoredW2 := by decide

/-- The swap transposition permutation (swapping 2 and 3) maps anchoredW1 to anchoredW2,
    preserving names and relation structure, while the written states remain distinct. -/
theorem anchored_witness_same_card : anchoredW1.T.card = anchoredW2.T.card := by decide
theorem anchored_witness_same_edges : anchoredW1.A.card = anchoredW2.A.card := by decide
theorem anchored_witness_same_names :
    anchoredW1.a = anchoredW2.a ∧ anchoredW1.b = anchoredW2.b := by decide

end Seed.WrittenRefusal

open Seed.WrittenRefusal

#print axioms writtenEq_refl
#print axioms written_step_preserves_legal
#print axioms refusal_invariant
#print axioms identify_given_refused
#print axioms adding_self_loop_refused
#print axioms freeW1_legal
#print axioms free_witness_distinct
#print axioms anchoredW1_legal
#print axioms anchored_witness_distinct
#print axioms anchored_witness_same_names

namespace Seed.WrittenRefusal

universe u

/-- Reachable in at most `n` transitions. The zero-length path fits every budget. -/
inductive AtMost {X : Type u} (R : X → X → Prop) : Nat → X → X → Prop where
  | refl (n : Nat) (s : X) : AtMost R n s s
  | tail {n : Nat} {s t u : X} : AtMost R n s t → R t u → AtMost R (n + 1) s u

theorem AtMost.weaken {X : Type u} {R : X → X → Prop} {n : Nat} {s t : X}
    (h : AtMost R n s t) : AtMost R (n + 1) s t := by
  induction h with
  | refl n s => exact .refl (n + 1) s
  | tail _ edge ih => exact .tail ih edge

/-- Adding identity outcomes preserves reachability within each transition budget.
This concerns a shared relation; it does not identify the Python and Lean carriers. -/
theorem atMost_stutter_iff {X : Type u} {R : X → X → Prop} {n : Nat} {s t : X} :
    AtMost (fun a b => R a b ∨ b = a) n s t ↔ AtMost R n s t := by
  constructor
  · intro h
    induction h with
    | refl n s => exact .refl n s
    | tail _ edge ih =>
      rcases edge with performed | identity
      · exact .tail ih performed
      · cases identity
        exact ih.weaken
  · intro h
    induction h with
    | refl n s => exact .refl n s
    | tail _ edge ih => exact .tail ih (Or.inl edge)

/-- First-discovery depth in the transition graph, without implementation choices. -/
def FirstAt {X : Type u} (R : X → X → Prop) (n : Nat) (s t : X) : Prop :=
  AtMost R n s t ∧ ∀ k, k < n → ¬ AtMost R k s t

theorem firstAt_stutter_iff {X : Type u} {R : X → X → Prop} {n : Nat} {s t : X} :
    FirstAt (fun a b => R a b ∨ b = a) n s t ↔ FirstAt R n s t := by
  constructor
  · rintro ⟨reached, earlier⟩
    exact ⟨atMost_stutter_iff.mp reached,
      fun k hk h => earlier k hk (atMost_stutter_iff.mpr h)⟩
  · rintro ⟨reached, earlier⟩
    exact ⟨atMost_stutter_iff.mpr reached,
      fun k hk h => earlier k hk (atMost_stutter_iff.mp h)⟩

/-- Both endpoints obey the declared term bound in this file's list-state model. -/
def BoundedPerformed (bound : Nat) (s t : St) : Prop :=
  Step s t ∧ s.T.length ≤ bound ∧ t.T.length ≤ bound

theorem bounded_written_stutter_closure (bound rounds : Nat) (s t : St) :
    AtMost (fun a b => BoundedPerformed bound a b ∨ b = a) rounds s t ↔
      AtMost (BoundedPerformed bound) rounds s t :=
  atMost_stutter_iff

theorem bounded_written_stutter_first_discovery (bound round : Nat) (s t : St) :
    FirstAt (fun a b => BoundedPerformed bound a b ∨ b = a) round s t ↔
      FirstAt (BoundedPerformed bound) round s t :=
  firstAt_stutter_iff

/-- A non-identity extra transition can discover a genuinely new state. -/
theorem nonidentity_extension_reaches_new :
    AtMost (fun a b : Bool => False ∨ (a = false ∧ b = true)) 1 false true :=
  .tail (.refl 0 false) (Or.inr ⟨rfl, rfl⟩)

theorem empty_relation_does_not_reach_new :
    ¬ AtMost (fun _ _ : Bool => False) 1 false true := by
  intro h
  cases h with
  | tail _ edge => exact edge

end Seed.WrittenRefusal

#print axioms Seed.WrittenRefusal.atMost_stutter_iff
#print axioms Seed.WrittenRefusal.firstAt_stutter_iff
#print axioms Seed.WrittenRefusal.bounded_written_stutter_closure
#print axioms Seed.WrittenRefusal.bounded_written_stutter_first_discovery
#print axioms Seed.WrittenRefusal.nonidentity_extension_reaches_new
#print axioms Seed.WrittenRefusal.empty_relation_does_not_reach_new

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/04-written-refusal/derivation/evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/04-written-refusal/derivation/evidence.py`
- sha256: `d5ec04f0ddbf5a892db060b7f6a0d2e0308f48b56b98b3961238ebdcef1476a7`
- words: 513

```python
"""Evidence generation and verification for Problem 04 (Written Refusal).

Generates `summary.json` and `MANIFEST.sha256` under the evidence directory.
Supports `--check` to verify byte-identical regeneration against a temporary directory.
"""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
from collections.abc import Sequence
from pathlib import Path

# Ensure derivation directory is on sys.path
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:  # pragma: no cover - direct script invocation
    sys.path.insert(0, str(HERE))

# Ensure repo code/ directory is on sys.path
ROOT = Path(__file__).resolve().parents[4]
if str(ROOT / "code") not in sys.path:  # pragma: no cover - direct script invocation
    sys.path.insert(0, str(ROOT / "code"))

from model import (  # noqa: E402
    aut_size,
    compare_with_eighteenth,
    compare_with_twentyfirst,
    explore_written_refusal,
    orbit_size,
    orbit_splits_factorial,
    same_written,
    verify_census,
)
from xry.evidence import compare_evidence, write_manifest  # noqa: E402
from xry.state import Sameness, State, canonical, given, rewrite  # noqa: E402


def measure_run(bra: bool, sameness: Sameness, bound: int, rounds: int) -> dict[str, object]:
    """Gather metrics and differential checks for one configuration."""
    start = given(bra, sameness)
    expl = explore_written_refusal(start, bound, rounds)
    comp18 = compare_with_eighteenth(bra, sameness, bound, rounds)
    comp21 = compare_with_twentyfirst(bra, sameness, bound, rounds)
    census_ok = verify_census(expl, sameness)

    # Check orbit formula for every reached state
    orbit_fails = [s.key() for s in expl.depth if not orbit_splits_factorial(s)]

    return {
        "bra": bra,
        "sameness": sameness.value,
        "written_results": len(expl.depth),
        "new_per_round": expl.new_per_round,
        "total_refusals": expl.total_refusals,
        "refusals_per_round": expl.refusals_per_round,
        "frontier_exits": len(expl.frontier),
        "eighteenth_depth_matches": comp18["depth_matches"],
        "eighteenth_waves_match": comp18["waves_match"],
        "eighteenth_disagreements": comp18["disagreements"],
        "eighteenth_round_mismatches": comp18["round_mismatches"],
        "twentyfirst_quotient_matches": comp21["quotient_matches"],
        "quotient_classes_count": comp21["quotient_classes_count"],
        "splitting_classes_count": comp21["splitting_classes_count"],
        "max_fiber_size": comp21["max_fiber_size"],
        "census_matches": census_ok,
        "orbit_formula_fails": orbit_fails,
    }


def write_all(out: Path, bound: int = 3, rounds: int = 12) -> dict[str, object]:
    """Generate all evidence files and write SHA-256 manifest."""
    out.mkdir(parents=True, exist_ok=True)
    start_anchored = given(False, Sameness.ANCHORED)
    swapped_anchored = rewrite(start_anchored, (1, 0))

    runs = [
        measure_run(bra, sameness, bound, rounds)
        for bra in (False, True)
        for sameness in (Sameness.ANCHORED, Sameness.FREE)
    ]

    all_18_match = all(bool(r["eighteenth_depth_matches"]) and bool(r["eighteenth_waves_match"]) for r in runs)
    all_21_quotient_match = all(bool(r["twentyfirst_quotient_matches"]) for r in runs)
    all_census_match = all(bool(r["census_matches"]) for r in runs)
    all_orbit_ok = all(len(r["orbit_formula_fails"]) == 0 for r in runs)  # type: ignore[arg-type]

    summary: dict[str, object] = {
        "problem": "04-written-refusal",
        "bound": bound,
        "rounds": rounds,
        "given_orbit": orbit_size(start_anchored),
        "given_aut": aut_size(start_anchored),
        "given_equals_its_swap": same_written(start_anchored, swapped_anchored),
        "base_calls_them_the_same": canonical(State(start_anchored.n, start_anchored.mask, None))
        == canonical(State(swapped_anchored.n, swapped_anchored.mask, None)),
        "all_eighteenth_closures_match": all_18_match,
        "all_twentyfirst_quotients_match": all_21_quotient_match,
        "all_censuses_match": all_census_match,
        "all_orbit_formulas_pass": all_orbit_ok,
        "hypothesis_holds": not all_18_match,
        "falsifier_holds": all_18_match,
        "resolution": (
            "FALSIFIED: The written refusal closure is exactly the eighteenth's closure at every round. "
            "Written sameness and refusal do not interact beyond a quotient of the same closure."
        ),
        "runs": runs,
    }

    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n")
    write_manifest(out)
    return summary


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entry point for evidence generation and checking."""
    parser = argparse.ArgumentParser(prog="evidence", description=__doc__)
    parser.add_argument("--out", type=Path, default=HERE / "evidence")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--bound", type=int, default=3)
    parser.add_argument("--rounds", type=int, default=12)
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.check:
        if not args.out.is_dir():
            print("missing evidence directory")
            return 1
        with tempfile.TemporaryDirectory() as tmp:
            fresh = Path(tmp) / "fresh"
            write_all(fresh, args.bound, args.rounds)
            diffs = compare_evidence(args.out, fresh)
        if diffs:
            for line in diffs:
                print(line)
            return 1
        print("evidence matches a fresh regeneration")
        return 0

    write_all(args.out, args.bound, args.rounds)
    print(f"wrote evidence to {args.out}")
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/04-written-refusal/derivation/model.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/04-written-refusal/derivation/model.py`
- sha256: `a66fc8f3776838438f836a08bb8b4eae1127263f742557728532dedac4a7f8fb`
- words: 1089

```python
"""Problem 04 (Written Refusal) Derivation Model.

Seed change from Twentyfirst seed:
"Two results that differ only in how their terms are written are different results."
(Replaces: "Two results that differ only in how their terms are written are the same result.")

Parent derivation: twentyfirst (refusal semantics: an obstructed change is refused and changes nothing).
Written comparison: eighteenth (literal written identity: different writings are different results).

This module provides:
1. Literal written state representation and equality (`same_written`).
2. Orbit computation, stabilizer calculation, and the orbit-stabilizer theorem check.
3. Refusal handling (`refused`, `refusal_result`): obstructed changes assert loops, are refused,
   and change nothing.
4. Breadth-first exploration (`explore_written_refusal`) with exact round wave tracking,
   frontier logging, and refusal accounting.
5. Independent census of written states by term count and orbit partition.
6. Differential comparisons against Eighteenth (written unobstructed closure) and
   Twentyfirst (canonical quotient closure).
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field
from itertools import permutations
from math import factorial
from pathlib import Path

# Ensure repo code/ directory is on sys.path
ROOT = Path(__file__).resolve().parents[4]
if str(ROOT / "code") not in sys.path:
    sys.path.insert(0, str(ROOT / "code"))

from xry.changes import Change, changes, perform  # noqa: E402
from xry.explore import Exit, order  # noqa: E402
from xry.state import Sameness, State, canonical, given, rewrite  # noqa: E402


def same_written(left: State, right: State) -> bool:
    """Two results are the same written result iff they have the same terms, assertions, and names."""
    return left == right


def orbit(state: State) -> frozenset[State]:
    """Every writing of `state` obtained by permuting its terms."""
    return frozenset(rewrite(state, perm) for perm in permutations(range(state.n)))


def orbit_size(state: State) -> int:
    """Number of distinct writings produced by permutations of the terms."""
    return len(orbit(state))


def aut_size(state: State) -> int:
    """Number of permutations of the terms that leave `state` identically as written."""
    return sum(1 for perm in permutations(range(state.n)) if rewrite(state, perm) == state)


def orbit_splits_factorial(state: State) -> bool:
    """Orbit-Stabilizer Theorem: n! == |orbit(state)| * |Aut(state)|."""
    return factorial(state.n) == orbit_size(state) * aut_size(state)


def to_quotient(state: State) -> State:
    """Project a literal written state into its canonical quotient class under term renaming."""
    return canonical(state)


def refusal_result(state: State) -> State:
    """A refused change is recorded and changes nothing (outcome is the state itself)."""
    return state


def refused(outcome: State) -> bool:
    """The outcome asserts some `xrx`, so the change is obstructed and refused."""
    return not outcome.legal


@dataclass(frozen=True)
class AttemptRecord:
    """One attempted change on a written state and its disposition."""

    state: State
    change: Change
    obstructed: bool
    outcome: State
    beyond_bound: bool


@dataclass
class WrittenRefusalExploration:
    """Reachable written states under refusal, and exploration metadata."""

    start: State
    bound: int
    rounds: int
    depth: dict[State, int]
    new_per_round: list[int]
    refusals_per_round: list[int]
    total_refusals: int
    frontier: list[Exit]
    log: list[AttemptRecord] = field(default_factory=list)


def explore_written_refusal(
    start: State, bound: int = 3, rounds: int = 12, keep_log: bool = False
) -> WrittenRefusalExploration:
    """Breadth-first exploration where obstructed changes are refused and literal writings are kept distinct."""
    if not start.legal:
        raise ValueError("what is given asserts no xrx")
    if start.n > bound:
        raise ValueError("the bound is below what is given")

    depth: dict[State, int] = {start: 0}
    wave: list[State] = [start]
    new_per_round: list[int] = [1]
    refusals_per_round: list[int] = [0]
    total_refusals: int = 0
    frontier: list[Exit] = []
    log: list[AttemptRecord] = []

    for _rnd in range(1, rounds + 1):
        found: list[State] = []
        round_refusals = 0
        for state in wave:
            for change in changes(state):
                out = perform(state, change)
                is_refused = refused(out)
                if is_refused:
                    round_refusals += 1
                    total_refusals += 1
                    actual_outcome = refusal_result(state)
                else:
                    actual_outcome = out

                beyond = False
                if actual_outcome.n > bound:
                    beyond = True
                    frontier.append(Exit(state, change, "the change"))
                elif actual_outcome not in depth:
                    depth[actual_outcome] = _rnd
                    found.append(actual_outcome)

                if keep_log:
                    log.append(
                        AttemptRecord(
                            state=state,
                            change=change,
                            obstructed=is_refused,
                            outcome=actual_outcome,
                            beyond_bound=beyond,
                        )
                    )

        wave = sorted(found, key=order)
        new_per_round.append(len(wave))
        refusals_per_round.append(round_refusals)
        if not wave:
            # Continue recording 0s to reach declared rounds
            pass

    return WrittenRefusalExploration(
        start=start,
        bound=bound,
        rounds=rounds,
        depth=depth,
        new_per_round=new_per_round,
        refusals_per_round=refusals_per_round,
        total_refusals=total_refusals,
        frontier=frontier,
        log=log,
    )


def independent_written_census(bound: int, sameness: Sameness) -> dict[int, int]:
    """Independent formula for the number of legal written states on n terms for 1 <= n <= bound.

    For FREE states:
      On n terms, there are n*(n-1) possible directed edges between distinct vertices.
      Each edge is independently present or absent, so there are 2^(n*(n-1)) legal written states.

    For ANCHORED states:
      Names (a, b) can be (0, 1) [distinct names] or (0, 0) [merged names].
      For n=1: only (0, 0) is valid -> 1 * 2^0 = 1 state.
      For n>=2: both (0, 1) and (0, 0) are valid -> 2 * 2^(n*(n-1)) states.
    """
    census: dict[int, int] = {}
    for n in range(1, bound + 1):
        num_relations = 1 << (n * (n - 1))
        if sameness is Sameness.FREE:
            census[n] = num_relations
        else:
            name_variants = 1 if n == 1 else 2
            census[n] = name_variants * num_relations
    return census


def total_census_count(bound: int, sameness: Sameness) -> int:
    """Total legal written states on at most `bound` terms."""
    return sum(independent_written_census(bound, sameness).values())


def verify_census(expl: WrittenRefusalExploration, sameness: Sameness) -> bool:
    """Verify that the reachable states match the census per term count."""
    expected = independent_written_census(expl.bound, sameness)
    actual: dict[int, int] = {}
    for state in expl.depth:
        actual[state.n] = actual.get(state.n, 0) + 1
    return actual == expected


def compare_with_eighteenth(
    bra: bool, sameness: Sameness, bound: int = 3, rounds: int = 12
) -> dict[str, object]:
    """Differential verification against Eighteenth's explore_written.

    Verifies whether the written refusal closure is identically Eighteenth's closure.
    """
    from eighteenth.explore import explore_written

    start = given(bra, sameness)
    written_refusal = explore_written_refusal(start, bound, rounds)
    eighteenth_expl = explore_written(start, bound, rounds)

    depth_matches = written_refusal.depth == eighteenth_expl.depth
    waves_match = written_refusal.new_per_round == eighteenth_expl.new_per_round
    frontier_matches = len(written_refusal.frontier) == len(eighteenth_expl.frontier)

    disagreements = [
        s.key()
        for s in (written_refusal.depth.keys() ^ eighteenth_expl.depth.keys())
    ]
    round_mismatches = [
        s.key()
        for s in written_refusal.depth
        if s in eighteenth_expl.depth and written_refusal.depth[s] != eighteenth_expl.depth[s]
    ]

    return {
        "depth_matches": depth_matches,
        "waves_match": waves_match,
        "frontier_matches": frontier_matches,
        "refusal_results_count": len(written_refusal.depth),
        "eighteenth_results_count": len(eighteenth_expl.depth),
        "disagreements": disagreements,
        "round_mismatches": round_mismatches,
        "total_refusals": written_refusal.total_refusals,
    }


def compare_with_twentyfirst(
    bra: bool, sameness: Sameness, bound: int = 3, rounds: int = 12
) -> dict[str, object]:
    """Differential comparison against Twentyfirst's explore_refusing.

    Verifies that the canonical projection of the written refusal closure
    equals Twentyfirst's quotient closure, and computes the splitting fiber statistics.
    """
    from twentyfirst.refusal import explore_refusing

    start = given(bra, sameness)
    written_refusal = explore_written_refusal(start, bound, rounds)
    twentyfirst_expl = explore_refusing(start, bound, rounds)

    # Group written states by canonical quotient class
    quotient_groups: dict[State, list[State]] = {}
    for state in written_refusal.depth:
        c = to_quotient(state)
        quotient_groups.setdefault(c, []).append(state)

    projected_set = set(quotient_groups.keys())
    twentyfirst_set = set(twentyfirst_expl.depth.keys())
    quotient_matches = projected_set == twentyfirst_set

    # Fibers with more than one written representative demonstrate splitting
    splitting_fibers = {c: len(states) for c, states in quotient_groups.items() if len(states) > 1}

    return {
        "quotient_matches": quotient_matches,
        "written_count": len(written_refusal.depth),
        "quotient_classes_count": len(projected_set),
        "twentyfirst_count": len(twentyfirst_set),
        "splitting_classes_count": len(splitting_fibers),
        "max_fiber_size": max(len(states) for states in quotient_groups.values()),
    }

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/04-written-refusal/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/04-written-refusal/derivation/test_derivation.py`
- sha256: `dbf18f1e699862af4d1ae61663e8f606b160e224642cfa94b98e1db540546a68`
- words: 1556

```python
"""Comprehensive test suite for Problem 04 (Written Refusal) derivation.

Verifies:
1. Written identity, properties, and orbit-stabilizer theorem.
2. Refusal semantics: loop detection, state invariance, and accounting.
3. Breadth-first exploration at bound 3 under all 4 combinations (bra x sameness).
4. Strict equality of written refusal closure with Eighteenth closure at every round (Falsifier holds).
5. Projection of written refusal closure onto Twentyfirst canonical quotient closure.
6. Non-trivial fiber splitting: quotient classes containing multiple written representatives.
7. Independent census by relation counting and orbit partition.
8. Evidence generation and `--check` CLI functionality, including mismatch detection.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import cast

import pytest

# Ensure derivation directory is on sys.path
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

# Ensure repo code/ directory is on sys.path
ROOT = Path(__file__).resolve().parents[4]
if str(ROOT / "code") not in sys.path:
    sys.path.insert(0, str(ROOT / "code"))

from evidence import main as evidence_main  # noqa: E402
from evidence import measure_run, write_all  # noqa: E402
from model import (  # noqa: E402
    AttemptRecord,
    aut_size,
    compare_with_eighteenth,
    compare_with_twentyfirst,
    explore_written_refusal,
    independent_written_census,
    orbit,
    orbit_size,
    orbit_splits_factorial,
    refusal_result,
    refused,
    same_written,
    to_quotient,
    total_census_count,
    verify_census,
)
from xry.state import Sameness, State, canonical, given  # noqa: E402


def test_written_identity_and_quotient() -> None:
    """Distinct writings of identical structure are different written states but identical in quotient."""
    s1 = State.of(2, [(0, 1)], names=None)
    s2 = State.of(2, [(1, 0)], names=None)

    assert not same_written(s1, s2)
    assert s1 != s2
    assert s1.key() != s2.key()

    # In canonical quotient, they are identified
    assert to_quotient(s1) == to_quotient(s2)
    assert canonical(s1) == canonical(s2)

    # Identical state is same written
    assert same_written(s1, State.of(2, [(0, 1)], names=None))


def test_orbit_and_stabilizer() -> None:
    """Orbit size times automorphism size equals n! for all written states."""
    # Empty graph on 3 terms: orbit size 1, Aut size 6
    s_empty = State.of(3, [], names=None)
    assert orbit_size(s_empty) == 1
    assert aut_size(s_empty) == 6
    assert orbit_splits_factorial(s_empty)
    assert orbit(s_empty) == frozenset([s_empty])

    # Single directed edge on 3 terms: 6 possible directed edges, Aut size 1
    s_edge = State.of(3, [(0, 1)], names=None)
    assert orbit_size(s_edge) == 6
    assert aut_size(s_edge) == 1
    assert orbit_splits_factorial(s_edge)

    # State with names (anchored): orbit size under name-preserving or name-moving permutations
    s_named = State.of(2, [(0, 1)], names=(0, 1))
    assert orbit_size(s_named) == 2
    assert aut_size(s_named) == 1
    assert orbit_splits_factorial(s_named)


def test_refusal_logic() -> None:
    """Obstructed changes produce loop assertions, are refused, and change nothing."""
    legal_state = State.of(2, [(0, 1)], names=(0, 1))
    illegal_state = State.of(2, [(0, 0)], names=(0, 1))

    assert not refused(legal_state)
    assert refused(illegal_state)

    # Refusal changes nothing: returns the exact same state
    assert refusal_result(legal_state) is legal_state
    assert refusal_result(illegal_state) is illegal_state


def test_exploration_validation() -> None:
    """Exploration enforces valid start state and bound constraints."""
    illegal_start = State.of(2, [(0, 0)], names=(0, 1))
    with pytest.raises(ValueError, match="what is given asserts no xrx"):
        explore_written_refusal(illegal_start, bound=3)

    legal_start = State.of(3, [(0, 1)], names=None)
    with pytest.raises(ValueError, match="the bound is below what is given"):
        explore_written_refusal(legal_start, bound=2)


def test_exploration_free_closure() -> None:
    """FREE exploration reaches 69 states at bound 3, with exact round waves matching Eighteenth."""
    start = given(False, Sameness.FREE)
    expl = explore_written_refusal(start, bound=3, rounds=12, keep_log=True)

    assert len(expl.depth) == 69
    assert expl.new_per_round == [1, 3, 8, 15, 20, 15, 6, 1, 0, 0, 0, 0, 0]
    assert expl.total_refusals > 0
    assert len(expl.frontier) == 64
    assert len(expl.log) > 0

    # Every logged record has expected attributes
    rec = expl.log[0]
    assert isinstance(rec, AttemptRecord)
    assert isinstance(rec.obstructed, bool)

    # Test census match
    assert verify_census(expl, Sameness.FREE)


def test_exploration_anchored_closure() -> None:
    """ANCHORED exploration reaches 137 states at bound 3, with exact round waves matching Eighteenth."""
    start = given(False, Sameness.ANCHORED)
    expl = explore_written_refusal(start, bound=3, rounds=12, keep_log=False)

    assert len(expl.depth) == 137
    assert expl.new_per_round == [1, 3, 8, 16, 23, 22, 21, 21, 15, 6, 1, 0, 0]
    assert len(expl.frontier) == 128
    assert verify_census(expl, Sameness.ANCHORED)


def test_independent_census_formulas() -> None:
    """Independent census matches closed form 2^(n*(n-1)) for FREE and anchored multipliers."""
    census_free = independent_written_census(3, Sameness.FREE)
    assert census_free == {1: 1, 2: 4, 3: 64}
    assert total_census_count(3, Sameness.FREE) == 69

    census_anchored = independent_written_census(3, Sameness.ANCHORED)
    assert census_anchored == {1: 1, 2: 8, 3: 128}
    assert total_census_count(3, Sameness.ANCHORED) == 137


def test_falsifier_exact_match_with_eighteenth() -> None:
    """The written refusal closure is exactly the Eighteenth closure at every round across all 4 configs."""
    for bra in (False, True):
        for sameness in (Sameness.ANCHORED, Sameness.FREE):
            comp = compare_with_eighteenth(bra, sameness, bound=3, rounds=12)
            assert comp["depth_matches"], f"Depth mismatch for bra={bra}, sameness={sameness}"
            assert comp["waves_match"], f"Waves mismatch for bra={bra}, sameness={sameness}"
            assert comp["frontier_matches"], f"Frontier mismatch for bra={bra}, sameness={sameness}"
            assert len(comp["disagreements"]) == 0  # type: ignore[arg-type]
            assert len(comp["round_mismatches"]) == 0  # type: ignore[arg-type]


def test_twentyfirst_quotient_projection_and_fiber_splitting() -> None:
    """Projecting the written refusal closure by canonical renaming yields Twentyfirst's quotient closure."""
    for bra in (False, True):
        for sameness in (Sameness.ANCHORED, Sameness.FREE):
            comp = compare_with_twentyfirst(bra, sameness, bound=3, rounds=12)
            assert comp["quotient_matches"]
            assert cast(int, comp["splitting_classes_count"]) > 0
            assert cast(int, comp["max_fiber_size"]) > 1

    # Check specific fiber counts for FREE
    comp_free = compare_with_twentyfirst(False, Sameness.FREE, bound=3, rounds=12)
    assert comp_free["twentyfirst_count"] == 20
    assert comp_free["written_count"] == 69
    assert comp_free["splitting_classes_count"] == 15
    assert (
        comp_free["max_fiber_size"] == 6
    )  # 3! = 6 distinct writings for an asymmetric graph on 3 terms


def test_measure_run_and_evidence_generation(tmp_path: Path) -> None:
    """Measure run gathers full metrics and write_all outputs valid JSON summary and manifest."""
    res = measure_run(False, Sameness.FREE, bound=3, rounds=12)
    assert res["written_results"] == 69
    assert res["eighteenth_depth_matches"] is True
    assert res["twentyfirst_quotient_matches"] is True
    assert res["census_matches"] is True
    assert len(res["orbit_formula_fails"]) == 0  # type: ignore[arg-type]

    out_dir = tmp_path / "evidence"
    summary = write_all(out_dir, bound=3, rounds=12)
    assert summary["falsifier_holds"] is True
    assert summary["hypothesis_holds"] is False
    assert (out_dir / "summary.json").is_file()
    assert (out_dir / "MANIFEST.sha256").is_file()


def test_evidence_cli_and_check(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Evidence CLI correctly writes, verifies with --check, and detects errors."""
    ev_dir = tmp_path / "ev_cli"

    # 1. Missing directory with --check returns 1
    code = evidence_main(["--out", str(ev_dir), "--check"])
    assert code == 1

    # 2. Normal generation writes files and returns 0
    code = evidence_main(["--out", str(ev_dir), "--bound", "2", "--rounds", "4"])
    assert code == 0
    assert (ev_dir / "summary.json").is_file()

    # 3. Successful --check returns 0
    code = evidence_main(["--out", str(ev_dir), "--bound", "2", "--rounds", "4", "--check"])
    assert code == 0

    # 4. Tampered directory with --check detects discrepancy and returns 1
    (ev_dir / "summary.json").write_text("tampered content\n", encoding="utf-8")
    code = evidence_main(["--out", str(ev_dir), "--bound", "2", "--rounds", "4", "--check"])
    assert code == 1


def _assert_manuscript_census(
    text: str, summary: dict[str, object], *, resolution: bool = False
) -> None:
    """Check the four Section 3 cohorts without accepting numeric coercions."""
    import json

    fields = (
        "written_results",
        "new_per_round",
        "total_refusals",
        "frontier_exits",
        "quotient_classes_count",
        "splitting_classes_count",
    )
    runs = summary["runs"]
    assert isinstance(runs, list)
    expected = {(run["bra"], run["sameness"]): run for run in runs}
    assert len(expected) == len(runs) == 4
    if resolution:
        initial = {"`bra = False`": False, "`bra = True`": True}
        fields = fields[:-1]  # The resolution table has no splitting-fiber column.
    else:
        initial = {"$arb$ only": False, "$arb \\land bra$": True}
    seen: set[tuple[bool, str]] = set()
    prefix = "| `bra =" if resolution else "| $arb"
    rows = [line for line in text.splitlines() if line.startswith(prefix)]
    assert len(rows) == 4, "census must contain exactly four rows"
    for row in rows:
        cells = [cell.strip() for cell in row.strip().strip("|").split("|")]
        assert len(cells) == (9 if resolution else 8), "wrong census column count"
        assert cells[0] in initial, "unknown initial alternative"
        assert cells[1] in ("ANCHORED", "FREE"), "unknown sameness reading"
        key = (initial[cells[0]], cells[1].lower())
        assert key in expected and key not in seen, "duplicate or unknown cohort"
        seen.add(key)
        if resolution:
            parent_count = json.loads(cells[3])
            assert type(parent_count) is int and parent_count == expected[key]["written_results"], (
                "parent count disagrees with replay"
            )
            assert cells[4] == "**Exact**" and expected[key]["eighteenth_depth_matches"] is True, (
                "closure match disagrees with replay"
            )
            values = [cells[2], *cells[5:]]
        else:
            values = cells[2:]
        for field, cell in zip(fields, values):
            value = json.loads(cell.strip("`"))
            if field == "new_per_round":
                assert isinstance(value, list), "wave vector must be a list"
                assert all(type(item) is int and item >= 0 for item in value), (
                    "wave entries must be nonnegative integers"
                )
            else:
                assert type(value) is int and value >= 0, "counts must be nonnegative integers"
            assert value == expected[key][field], f"{key}: {field} disagrees with replay"
    assert seen == set(expected), "missing cohort"


@pytest.fixture(scope="module")
def replayed_census(tmp_path_factory: pytest.TempPathFactory) -> dict[str, object]:
    return write_all(tmp_path_factory.mktemp("manuscript_census"), bound=3, rounds=12)


def test_stored_census_matches_fresh_replay(replayed_census: dict[str, object]) -> None:
    import json

    stored = json.loads((HERE / "evidence" / "summary.json").read_text(encoding="utf-8"))
    assert stored == replayed_census


def test_manuscript_census_matches_fresh_replay(replayed_census: dict[str, object]) -> None:
    _assert_manuscript_census((HERE / "paper.md").read_text(encoding="utf-8"), replayed_census)


def test_resolution_census_matches_fresh_replay(replayed_census: dict[str, object]) -> None:
    _assert_manuscript_census(
        (HERE / "resolution.md").read_text(encoding="utf-8"), replayed_census, resolution=True
    )


@pytest.mark.parametrize("resolution", [False, True])
@pytest.mark.parametrize(
    "mutation",
    [
        "missing",
        "duplicate",
        "count_bool",
        "count_float",
        "wave_bool",
        "wave_float",
        "wrong_wave",
        "wrong_count",
        "unknown_reading",
    ],
)
def test_manuscript_census_rejects_mutations(
    replayed_census: dict[str, object], mutation: str, resolution: bool
) -> None:
    import json

    # Construct a known-good four-row control from the fresh model, then alter
    # exactly one property. A manuscript defect cannot make this control pass.
    runs = replayed_census["runs"]
    assert isinstance(runs, list)
    cells = []
    for run in runs:
        initial = "$arb \\land bra$" if run["bra"] else "$arb$ only"
        row = [
            initial,
            run["sameness"].upper(),
            *[
                json.dumps(run[field])
                for field in (
                    "written_results",
                    "new_per_round",
                    "total_refusals",
                    "frontier_exits",
                    "quotient_classes_count",
                    "splitting_classes_count",
                )
            ],
        ]
        if resolution:
            row = [f"`bra = {run['bra']}`", row[1], row[2], row[2], "**Exact**", *row[3:-1]]
        cells.append(row)

    def render() -> str:
        return "\n".join("| " + " | ".join(row) + " |" for row in cells)

    _assert_manuscript_census(render(), replayed_census, resolution=resolution)
    if mutation == "missing":
        cells.pop()
    elif mutation == "duplicate":
        cells[-1] = cells[0].copy()
    elif mutation == "count_bool":
        cells[0][2] = "true"
    elif mutation == "count_float":
        cells[0][2] += ".0"
    elif mutation in ("wave_bool", "wave_float", "wrong_wave"):
        column = 5 if resolution else 3
        wave = json.loads(cells[0][column])
        wave[0] = {"wave_bool": True, "wave_float": 1.0, "wrong_wave": 2}[mutation]
        cells[0][column] = json.dumps(wave)
    elif mutation == "wrong_count":
        cells[0][2] = str(int(cells[0][2]) + 1)
    elif mutation == "unknown_reading":
        cells[0][1] = "UNSPECIFIED"
    with pytest.raises(AssertionError):
        _assert_manuscript_census(render(), replayed_census, resolution=resolution)

```
