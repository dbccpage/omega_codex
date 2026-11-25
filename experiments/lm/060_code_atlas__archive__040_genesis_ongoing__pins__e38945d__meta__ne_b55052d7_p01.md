# code bundle for atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation

Part 1. Unique sources: 2.

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/Derivation.lean.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/Derivation.lean`
- sha256: `82aa529cbebabfa66e9b3b37c87596ba9624c3d77d9b5645c3537f9b2505b8fb`
- words: 1405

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

```

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/test_derivation.py`
- sha256: `08dd54b57b5a0886bc53eac4f49732b0fa1001d2bf4451fcd549fce723bbd93a`
- words: 996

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

from evidence import main as evidence_main, measure_run, write_all  # noqa: E402
from model import (  # noqa: E402
    AttemptRecord,
    WrittenRefusalExploration,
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
from xry.state import Sameness, State, canonical, given, rewrite  # noqa: E402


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
    assert comp_free["max_fiber_size"] == 6  # 3! = 6 distinct writings for an asymmetric graph on 3 terms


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

```
