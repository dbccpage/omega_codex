# code bundle for atlas/archive/040_genesis_ongoing/meta/next_ten/06-written-budget/derivation

Part 1. Unique sources: 4.

## `atlas/archive/040_genesis_ongoing/meta/next_ten/06-written-budget/derivation/Derivation.lean.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/06-written-budget/derivation/Derivation.lean`
- sha256: `455370e7ecc3c4b9db4df5f3b59d55d3ce331d860ab7efd5d041334641e884f0`
- words: 1617

```lean
/-!
# Problem 06: Written Budget — Lean 4 Formal Derivation

Seed edit from Ninth:
"Nothing is given: to begin with there are no terms and nothing is asserted.
Each alternative begins with four changes available; each performed change uses one,
an attempt with none available changes nothing, and every result records how many remain."

This formalization establishes in this model:
1. Strictly decreasing budget: every performed change consumes exactly 1 budget unit.
2. Four-step maximum bound: every path of performed changes from (empty, 4) has length at most 4.
3. Stopping at budget zero: no change can be performed once budget reaches zero.
4. Reachability characterization: a state is reachable from (empty, 4) in n steps iff
   n ≤ 4, remaining budget is 4 - n, and the underlying state is reachable in n ninth-steps.
5. Term bound: all reachable states have at most 4 terms.

Checked without `sorry`, `admit`, or non-standard axioms.
-/

set_option linter.unusedVariables false

structure State where
  n : Nat
  Mr : Nat → Nat → Nat
  Ms : Nat → Nat → Nat

namespace State

def WF (s : State) : Prop :=
  (∀ x y, s.Mr x y > 0 → x < s.n ∧ y < s.n) ∧
  (∀ x y, s.Ms x y > 0 → x < s.n ∧ y < s.n)

def empty : State :=
  ⟨0, fun _ _ => 0, fun _ _ => 0⟩

theorem empty_wf : empty.WF := by
  constructor <;> (intro x y h; contradiction)

def mergedIndex (u v t : Nat) : Nat :=
  if t = v then (if u < v then u else u - 1)
  else if t < v then t else t - 1

def mergedMultiplicity (n : Nat) (M : Nat → Nat → Nat) (u v x y : Nat) : Nat :=
  (List.range n).foldl (fun acc a =>
    acc + (List.range n).foldl (fun inner b =>
      if mergedIndex u v a = x ∧ mergedIndex u v b = y
      then inner + M a b else inner) 0) 0

-- Four kinds of changes on State
inductive Step : State → State → Prop where
  | addTerm (s : State) :
      Step s ⟨s.n + 1,
              fun x y => if x < s.n ∧ y < s.n then s.Mr x y else 0,
              fun x y => if x < s.n ∧ y < s.n then s.Ms x y else 0⟩
  | addAssertionR (s : State) (x y : Nat) (hx : x < s.n) (hy : y < s.n) :
      Step s ⟨s.n,
              fun u v => if u = x ∧ v = y then s.Mr u v + 1 else s.Mr u v,
              s.Ms⟩
  | addAssertionS (s : State) (x y : Nat) (hx : x < s.n) (hy : y < s.n) :
      Step s ⟨s.n,
              s.Mr,
              fun u v => if u = x ∧ v = y then s.Ms u v + 1 else s.Ms u v⟩
  | removeR (s : State) (x y : Nat) (hp : s.Mr x y > 0) :
      Step s ⟨s.n,
              fun u v => if u = x ∧ v = y then s.Mr u v - 1 else s.Mr u v,
              s.Ms⟩
  | removeS (s : State) (x y : Nat) (hp : s.Ms x y > 0) :
      Step s ⟨s.n,
              s.Mr,
              fun u v => if u = x ∧ v = y then s.Ms u v - 1 else s.Ms u v⟩
  | identify (s : State) (u v : Nat) (hu : u < s.n) (hv : v < s.n) (hne : u ≠ v) :
      Step s ⟨s.n - 1,
              mergedMultiplicity s.n s.Mr u v,
              mergedMultiplicity s.n s.Ms u v⟩

-- Multi-step reachability without budget
inductive Reach : State → State → Nat → Prop where
  | refl (s : State) : Reach s s 0
  | step {s t u : State} {n : Nat} : Reach s t n → Step t u → Reach s u (n + 1)

end State

-- Budgeted State
structure BState where
  state : State
  budget : Nat

namespace BState

def emptyB : BState :=
  ⟨State.empty, 4⟩

def WF (s : BState) : Prop :=
  s.state.WF ∧ s.budget ≤ 4

theorem emptyB_wf : emptyB.WF := by
  dsimp [emptyB, WF]
  exact ⟨State.empty_wf, by decide⟩

-- Performed change uses 1 budget unit and requires budget > 0
inductive BStep : BState → BState → Prop where
  | step (s : BState) (t : State) (hst : State.Step s.state t) (hb : s.budget > 0) :
      BStep s ⟨t, s.budget - 1⟩

-- Sequence of performed changes
inductive BReach : BState → BState → Nat → Prop where
  | refl (s : BState) : BReach s s 0
  | step {s t u : BState} {n : Nat} : BReach s t n → BStep t u → BReach s u (n + 1)

/-! ## 1. Strictly Decreasing Budget -/

theorem BStep.budget_eq {s t : BState} (h : BStep s t) : s.budget = t.budget + 1 := by
  cases h with
  | step t' hst hb =>
    dsimp
    omega

theorem BStep.budget_lt {s t : BState} (h : BStep s t) : t.budget < s.budget := by
  have := BStep.budget_eq h
  omega

theorem BReach.budget_eq {s t : BState} {n : Nat} (h : BReach s t n) : s.budget = t.budget + n := by
  induction h with
  | refl => omega
  | step r st ih =>
    have := BStep.budget_eq st
    omega

theorem BReach.budget_le {s t : BState} {n : Nat} (h : BReach s t n) : t.budget ≤ s.budget := by
  have := BReach.budget_eq h
  omega

theorem BReach.strictly_decreasing {s t : BState} {n : Nat} (h : BReach s t n) (hn : n > 0) :
    t.budget < s.budget := by
  have := BReach.budget_eq h
  omega

/-! ## 2. Four-Step Maximum Bound and Termination at Budget Zero -/

theorem BReach.four_step_max {t : BState} {n : Nat} (h : BReach emptyB t n) : n ≤ 4 := by
  have heq := BReach.budget_eq h
  dsimp [emptyB] at heq
  omega

theorem BReach.budget_val {t : BState} {n : Nat} (h : BReach emptyB t n) : t.budget = 4 - n := by
  have heq := BReach.budget_eq h
  dsimp [emptyB] at heq
  omega

theorem BReach.budget_zero_iff_four {t : BState} {n : Nat} (h : BReach emptyB t n) :
    t.budget = 0 ↔ n = 4 := by
  have heq := BReach.budget_eq h
  dsimp [emptyB] at heq
  omega

theorem BStep.not_step_at_zero {t : BState} (hb : t.budget = 0) : ¬ ∃ u, BStep t u := by
  rintro ⟨u, hstep⟩
  cases hstep with
  | step t' hst hpos =>
    omega

/-! ## 3. Reachability Characterization -/

theorem BReach.to_reach {s t : BState} {n : Nat} (h : BReach s t n) :
    State.Reach s.state t.state n := by
  induction h with
  | refl => exact State.Reach.refl _
  | step r st ih =>
    cases st with
    | step t' hst hb =>
      exact State.Reach.step ih hst

theorem Reach.to_breach {s_st t_st : State} {n : Nat} (h : State.Reach s_st t_st n) :
    ∀ (s : BState), s.state = s_st → n ≤ s.budget →
    ∃ t : BState, t.state = t_st ∧ t.budget = s.budget - n ∧ BReach s t n := by
  induction h with
  | refl =>
    intro s hs hn
    refine ⟨s, hs, ?_, BReach.refl s⟩
    omega
  | step hr st ih =>
    rename_i t_mid u_st k
    intro s hs hn
    have hkn : k ≤ s.budget := by omega
    obtain ⟨t_bmid, ht_state, ht_budget, hreach_mid⟩ := ih s hs hkn
    have hpos : t_bmid.budget > 0 := by omega
    have hstep_st : State.Step t_bmid.state u_st := by
      rw [ht_state]
      exact st
    have hstep : BStep t_bmid ⟨u_st, t_bmid.budget - 1⟩ :=
      BStep.step t_bmid u_st hstep_st hpos
    refine ⟨⟨u_st, t_bmid.budget - 1⟩, rfl, ?_, BReach.step hreach_mid hstep⟩
    dsimp
    omega

theorem BReach.of_reach {s : BState} {t_st : State} {n : Nat}
    (h : State.Reach s.state t_st n) (hn : n ≤ s.budget) :
    ∃ t : BState, t.state = t_st ∧ t.budget = s.budget - n ∧ BReach s t n :=
  Reach.to_breach h s rfl hn

theorem BReach.characterization (t : BState) (n : Nat) :
    BReach emptyB t n ↔ (n ≤ 4 ∧ t.budget = 4 - n ∧ State.Reach State.empty t.state n) := by
  constructor
  · intro h
    refine ⟨BReach.four_step_max h, BReach.budget_val h, BReach.to_reach h⟩
  · rintro ⟨hn, hb, hr⟩
    have hbnd : n ≤ emptyB.budget := by dsimp [emptyB]; omega
    obtain ⟨t', ht'_state, ht'_budget, hreach⟩ := BReach.of_reach hr hbnd
    have ht_eq : t' = t := by
      cases t; cases t'
      dsimp at ht'_state ht'_budget hb
      dsimp [emptyB] at ht'_budget
      congr
      omega
    rw [ht_eq] at hreach
    exact hreach

/-! ## 4. Structural Bounds -/

theorem Step.terms_le {s t : State} (h : State.Step s t) : t.n ≤ s.n + 1 := by
  cases h <;> (dsimp; omega)

theorem Reach.terms_le {s t : State} {n : Nat} (h : State.Reach s t n) : t.n ≤ s.n + n := by
  induction h with
  | refl => omega
  | step r st ih =>
    have hstep := Step.terms_le st
    omega

theorem BReach.terms_le {t : BState} {n : Nat} (h : BReach emptyB t n) : t.state.n ≤ 4 := by
  have hr := BReach.to_reach h
  have hterms := Reach.terms_le hr
  have hmax := BReach.four_step_max h
  dsimp [emptyB, State.empty] at hterms
  omega

#print axioms BStep.budget_eq
#print axioms BStep.budget_lt
#print axioms BReach.budget_eq
#print axioms BReach.strictly_decreasing
#print axioms BReach.four_step_max
#print axioms BReach.budget_val
#print axioms BReach.budget_zero_iff_four
#print axioms BStep.not_step_at_zero
#print axioms BReach.to_reach
#print axioms BReach.of_reach
#print axioms BReach.characterization
#print axioms BReach.terms_le

end BState

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/06-written-budget/derivation/evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/06-written-budget/derivation/evidence.py`
- sha256: `eb376d4688a302912774126e4859e74b8a47cc58adea9ea88116d96e6cbfcec4`
- words: 564

```python
"""Deterministic evidence generator for Problem 06 (Written Budget).

Generates evidence artifacts into an `evidence/` subdirectory:
1. `budget_census.json`: independent census vs BFS exploration counts.
2. `parent_comparison.json`: comparison with Ninth parent derivation.
3. `budgeted_states.csv`: catalog of all 46 reachable canonical budgeted states.
4. `summary.json`: exploration and attempt totals.
5. `MANIFEST.sha256`: cryptographic checksums of generated evidence files.

Supports `--check` flag to regenerate into a temporary directory and verify byte-identity.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import shutil
import sys
import tempfile
from pathlib import Path
from typing import Sequence

# Ensure derivation directory is on sys.path
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:  # pragma: no cover
    sys.path.insert(0, str(HERE))

from model import (  # noqa: E402
    INITIAL_BUDGET,
    MAX_CHANGES,
    compare_with_parent,
    explore,
    independent_census_counts,
)

EVIDENCE_FILES = (
    "budget_census.json",
    "parent_comparison.json",
    "budgeted_states.csv",
    "summary.json",
)


def compute_sha256(path: Path) -> str:
    """Compute hex SHA-256 digest of a file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_evidence(out_dir: Path) -> list[Path]:
    """Generate all evidence files into `out_dir` and return their paths."""
    out_dir.mkdir(parents=True, exist_ok=True)
    expl = explore(term_bound=4, max_rounds=100)
    census = independent_census_counts()
    comp = compare_with_parent(expl)

    written: list[Path] = []

    # 1. budget_census.json
    census_data = {
        "budget_counts": {str(b): len(states) for b, states in expl.by_budget.items()},
        "census_counts": {str(b): count for b, count in census.items()},
        "census_matches": comp["census_matches"],
        "total_budgeted_states": comp["total_budgeted_states"],
    }
    p_census = out_dir / "budget_census.json"
    p_census.write_text(json.dumps(census_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_census)

    raw_parent_bfs = comp["parent_bfs_wave_sizes"]
    assert isinstance(raw_parent_bfs, dict)
    raw_revisited = comp["revisited_lower_sizes"]
    assert isinstance(raw_revisited, dict)
    comp_data = {
        "budget_counts": {str(b): len(states) for b, states in expl.by_budget.items()},
        "parent_bfs_wave_sizes": {str(r): sz for r, sz in raw_parent_bfs.items()},
        "revisited_lower_sizes": {str(b): pairs for b, pairs in raw_revisited.items()},
        "max_steps": comp["max_steps"],
        "frontier_size": comp["frontier_size"],
    }
    p_comp = out_dir / "parent_comparison.json"
    p_comp.write_text(json.dumps(comp_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_comp)

    # 3. budgeted_states.csv
    p_csv = out_dir / "budgeted_states.csv"
    with open(p_csv, "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow([
            "index",
            "budget",
            "round",
            "terms",
            "r_mults",
            "s_mults",
            "size",
            "r_tuple",
            "s_tuple",
        ])
        idx = 0
        for b in range(INITIAL_BUDGET, -1, -1):
            states = expl.by_budget[b]
            for s in states:
                r_sum = sum(s.state.r)
                s_sum = sum(s.state.s)
                writer.writerow([
                    idx,
                    s.budget,
                    INITIAL_BUDGET - s.budget,
                    s.n,
                    r_sum,
                    s_sum,
                    s.size,
                    " ".join(map(str, s.state.r)),
                    " ".join(map(str, s.state.s)),
                ])
                idx += 1
    written.append(p_csv)

    # 4. summary.json
    summary_data = {
        "initial_budget": INITIAL_BUDGET,
        "max_changes": MAX_CHANGES,
        "total_states": len(expl.depth),
        "total_waves": len(expl.waves),
        "attempts_count": expl.attempts_count,
        "performed_count": expl.performed_count,
        "attempts_at_budget_zero": expl.attempts_at_budget_zero,
        "frontier_size": len(expl.frontier),
    }
    p_summary = out_dir / "summary.json"
    p_summary.write_text(json.dumps(summary_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_summary)

    # 5. MANIFEST.sha256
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

## `atlas/archive/040_genesis_ongoing/meta/next_ten/06-written-budget/derivation/model.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/06-written-budget/derivation/model.py`
- sha256: `7d9d639339cc34f525420a48233d0f87bb7d5baa2372af46d7ad1b4c44c6487a`
- words: 1438

```python
"""Problem 06 (Written Budget) Derivation Model.

Seed edit from Ninth seed:
"Nothing is given: to begin with there are no terms and nothing is asserted.
Each alternative begins with four changes available; each performed change uses one,
an attempt with none available changes nothing, and every result records how many remain."

This module formalizes:
1. `BudgetedState`: a pair of an underlying two-relation state without names (`DState`)
   and an integer budget in {0, 1, 2, 3, 4}.
2. Step consumption: each performed change uses one budget unit. An attempt with none
   available changes nothing (self-loop / identity).
3. Exploration: breadth-first exploration from (empty, 4) until all paths reach budget 0.
4. Independent census: orbit and parity based census of reachable states at each budget.
5. Comparison against parent Ninth derivation: exact analysis of reachable states at each
   budget vs parent round waves.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field
from math import comb
from pathlib import Path
from typing import Iterator

# Ensure repo code/ directory is on sys.path
ROOT = Path(__file__).resolve().parents[4]
if str(ROOT / "code") not in sys.path:  # pragma: no cover
    sys.path.insert(0, str(ROOT / "code"))

from eighth.changes import Change, Kind, perform  # noqa: E402
from ninth.changes import changes as changes9  # noqa: E402
from ninth.orbits import two_term_count  # noqa: E402
from ninth.state import DState, canonical as canonical9, empty as empty9  # noqa: E402

__all__ = [
    "INITIAL_BUDGET",
    "MAX_CHANGES",
    "AttemptRecord",
    "BudgetedState",
    "ExplorationResult",
    "attempt",
    "available_changes",
    "canonical_budgeted",
    "census_by_budget",
    "compare_with_parent",
    "explore",
    "independent_census_counts",
    "initial_state",
    "perform_change",
]

INITIAL_BUDGET: int = 4
MAX_CHANGES: int = 4


@dataclass(frozen=True, order=True)
class BudgetedState:
    """A two-relation state carrying a recorded remaining budget.

    Attributes:
        state: The underlying Ninth `DState` (canonical form).
        budget: Remaining available changes, in {0, 1, ..., 4}.
    """

    state: DState
    budget: int

    def __post_init__(self) -> None:
        if not (0 <= self.budget <= INITIAL_BUDGET):
            raise ValueError(
                f"Budget must be in 0..{INITIAL_BUDGET}, got {self.budget}"
            )
        if self.state.names is not None:
            raise ValueError("A state of this seed carries no names")

    @property
    def n(self) -> int:
        """Number of terms in the state."""
        return self.state.n

    @property
    def m(self) -> int:
        """Total multiplicity of assertions across both relations."""
        return self.state.m

    @property
    def size(self) -> int:
        """Size of the underlying state: terms + assertions."""
        return self.state.n + self.state.m

    def canonical(self) -> BudgetedState:
        """Canonical representation: least writing of state, retaining budget."""
        c_state = canonical9(self.state)
        if c_state == self.state:
            return self
        return BudgetedState(c_state, self.budget)


def canonical_budgeted(state: DState, budget: int) -> BudgetedState:
    """Construct a canonical BudgetedState from raw state and budget."""
    return BudgetedState(canonical9(state), budget)


def initial_state() -> BudgetedState:
    """The beginning: no terms, nothing asserted, four changes available."""
    return BudgetedState(empty9(), INITIAL_BUDGET)


def available_changes(bstate: BudgetedState) -> tuple[Change, ...]:
    """The changes that can be attempted on `bstate`.

    When budget > 0, the changes are those of the underlying Ninth state.
    When budget == 0, attempting any change changes nothing.
    """
    if bstate.budget == 0:
        return ()
    return changes9(bstate.state)


def perform_change(bstate: BudgetedState, change: Change) -> BudgetedState:
    """Perform `change` on `bstate`.

    'Each alternative begins with four changes available; each performed change uses one,
    an attempt with none available changes nothing, and every result records how many remain.'
    """
    if bstate.budget == 0:
        # An attempt with none available changes nothing
        return bstate
    out_state = perform(bstate.state, change)
    return canonical_budgeted(out_state, bstate.budget - 1)


@dataclass(frozen=True)
class AttemptRecord:
    """Record of an attempted change on a budgeted state."""

    source: BudgetedState
    change: Change
    outcome: BudgetedState
    performed: bool
    budget_used: int


def attempt(bstate: BudgetedState, change: Change) -> AttemptRecord:
    """Attempt `change` on `bstate` and return the complete record."""
    if bstate.budget == 0:
        return AttemptRecord(
            source=bstate,
            change=change,
            outcome=bstate,
            performed=False,
            budget_used=0,
        )
    outcome = perform_change(bstate, change)
    return AttemptRecord(
        source=bstate,
        change=change,
        outcome=outcome,
        performed=True,
        budget_used=1,
    )


@dataclass
class ExplorationResult:
    """Complete record of the budgeted state exploration."""

    start: BudgetedState
    depth: dict[BudgetedState, int]
    waves: list[list[BudgetedState]]
    by_budget: dict[int, list[BudgetedState]]
    attempts_count: int
    performed_count: int
    attempts_at_budget_zero: int
    frontier: list[tuple[BudgetedState, Change]] = field(default_factory=list)


def explore(
    start: BudgetedState | None = None,
    term_bound: int = 4,
    max_rounds: int = 100,
) -> ExplorationResult:
    """Explore all reachable budgeted states breadth-first from `start`.

    Rounds proceed until all alternatives are exhausted (budget 0 reached)
    or `max_rounds` is reached.
    """
    root = (start or initial_state()).canonical()
    depth: dict[BudgetedState, int] = {root: 0}
    waves: list[list[BudgetedState]] = [[root]]
    by_budget: dict[int, list[BudgetedState]] = {b: [] for b in range(INITIAL_BUDGET + 1)}
    by_budget[root.budget].append(root)

    attempts_count = 0
    performed_count = 0
    attempts_at_budget_zero = 0
    frontier: list[tuple[BudgetedState, Change]] = []

    wave = [root]
    for r in range(1, max_rounds + 1):
        if not wave:
            break
        next_wave: list[BudgetedState] = []
        for bstate in wave:
            if bstate.budget == 0:
                # Testing attempt when budget is 0
                for c in changes9(bstate.state):
                    attempts_count += 1
                    attempts_at_budget_zero += 1
                    rec = attempt(bstate, c)
                    assert not rec.performed
                    assert rec.outcome == bstate
                continue

            for change in changes9(bstate.state):
                attempts_count += 1
                performed_count += 1
                rec = attempt(bstate, change)
                if rec.outcome.n > term_bound:
                    frontier.append((bstate, change))
                elif rec.outcome not in depth:
                    depth[rec.outcome] = r
                    next_wave.append(rec.outcome)
                    by_budget[rec.outcome.budget].append(rec.outcome)

        next_wave.sort(key=lambda s: (s.budget, s.n, s.state.r, s.state.s))
        if next_wave:
            waves.append(next_wave)
        wave = next_wave

    return ExplorationResult(
        start=root,
        depth=depth,
        waves=waves,
        by_budget=by_budget,
        attempts_count=attempts_count,
        performed_count=performed_count,
        attempts_at_budget_zero=attempts_at_budget_zero,
        frontier=frontier,
    )


def independent_census_counts() -> dict[int, int]:
    """Independent mathematical count of reachable states by remaining budget.

    Derivation from Ninth principles:
    A state s is reachable in k steps from empty (leaving budget b = 4 - k) iff:
      1. s is well-formed
      2. s.size <= k
      3. s.size == k (mod 2)
      4. If k > 0, s.n >= 1 (non-empty)

    Counts by k:
    - k = 0 (budget 4): size 0 -> 1 state (empty)
    - k = 1 (budget 3): size 1 -> 1 state (1-term empty)
    - k = 2 (budget 2): size 2 -> 3 states:
        terms=2, mult=0: 1 state (2-term empty)
        terms=1, mult=1: 2 states (1r0, 1s0)
    - k = 3 (budget 1): sizes {1, 3} -> 1 + 8 = 9 states:
        size 1: 1 state
        size 3:
          terms=3, mult=0: 1 state
          terms=2, mult=1: 4 states (two_term_count(1))
          terms=1, mult=2: 3 states (compositions of 2 into 2 rels)
    - k = 4 (budget 0): sizes {2, 4} -> 3 + 29 = 32 states:
        size 2: 3 states
        size 4:
          terms=4, mult=0: 1 state
          terms=3, mult=1: 4 states (loop/edge in r/s)
          terms=2, mult=2: 20 states (two_term_count(2))
          terms=1, mult=3: 4 states (compositions of 3 into 2 rels)
    """
    census: dict[int, int] = {}

    # Budget 4 (k=0)
    census[4] = 1

    # Budget 3 (k=1)
    census[3] = 1

    # Budget 2 (k=2)
    # size 2 states: n=2 m=0 (1) + n=1 m=1 (2)
    census[2] = 1 + 2

    # Budget 1 (k=3)
    # size 1 states: 1
    # size 3 states: n=3 m=0 (1) + n=2 m=1 (4) + n=1 m=2 (3)
    census[1] = 1 + (1 + 4 + 3)

    # Budget 0 (k=4)
    # size 2 states: 3
    # size 4 states: n=4 m=0 (1) + n=3 m=1 (4) + n=2 m=2 (20) + n=1 m=3 (4)
    census[0] = 3 + (1 + 4 + two_term_count(2) + 4)

    return census


def census_by_budget() -> dict[int, int]:
    """Return the exact mapping of budget to expected number of states."""
    return independent_census_counts()


def compare_with_parent(expl: ExplorationResult) -> dict[str, object]:
    """Compare Problem 06 reachable states with Ninth parent exploration results.

    Key comparison points:
    1. At budget 4 (k=0): 1 state, identical to parent round 0.
    2. At budget 3 (k=1): 1 state, identical to parent round 1.
    3. At budget 2 (k=2): 3 states, identical to parent round 2.
    4. At budget 1 (k=3): 9 states. Parent's BFS discovery wave at round 3 has 8 states
       (all size 3). The 9th state in budget 1 is the 1-term empty state (size 1),
       re-reached via 2 additions followed by 1 identification or removal.
    5. At budget 0 (k=4): 32 states. Parent's BFS discovery wave at round 4 has 29 states
       (all size 4). The 3 additional states in budget 0 are the size 2 states
       (2-term empty, 1-term 0r0, 1-term 0s0), re-reached via cycles/reductions.
    6. At round >= 5: Parent Ninth reaches states of size >= 5 indefinitely.
       Problem 06 reaches NO states (0 new states), as all alternatives terminate
       at budget 0.
    """
    census = independent_census_counts()
    expl_counts = {b: len(states) for b, states in expl.by_budget.items()}

    # Parent Ninth BFS wave sizes:
    parent_bfs_wave_sizes = {
        0: 1,   # size 0
        1: 1,   # size 1
        2: 3,   # size 2
        3: 8,   # size 3
        4: 29,  # size 4
    }

    # Verify matching with independent census
    census_matches = (expl_counts == census)

    # Detect re-visited parent states at smaller sizes
    revisited: dict[int, list[tuple[int, int]]] = {}
    for b, states in expl.by_budget.items():
        k = INITIAL_BUDGET - b
        smaller = [
            (s.n, s.m) for s in states if s.size < k
        ]
        if smaller:
            revisited[b] = smaller

    return {
        "budget_counts": expl_counts,
        "census_counts": census,
        "census_matches": census_matches,
        "parent_bfs_wave_sizes": parent_bfs_wave_sizes,
        "revisited_lower_sizes": revisited,
        "total_budgeted_states": sum(expl_counts.values()),
        "max_steps": MAX_CHANGES,
        "frontier_size": len(expl.frontier),
    }

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/06-written-budget/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/06-written-budget/derivation/test_derivation.py`
- sha256: `cc7497e5024181313049accc2beb9fae73b9456516231336c57215466959f46f`
- words: 1362

```python
"""Unit tests for Problem 06 (Written Budget) Derivation.

Covers:
- BudgetedState invariants, validation, properties, canonical forms.
- Step consumption: strict budget decrement, stopping / identity at budget 0.
- Available changes and attempt recording.
- Full exploration to budget exhaustion.
- Independent census of budgeted states and verification.
- Comparison with parent Ninth derivation: wave counts, revisited states, termination.
- Falsifier and hypothesis resolution checks.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

# Ensure derivation directory is on sys.path
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

# Ensure repo code/ directory is on sys.path
ROOT = Path(__file__).resolve().parents[4]
if str(ROOT / "code") not in sys.path:
    sys.path.insert(0, str(ROOT / "code"))

from eighth.changes import Change, Kind  # noqa: E402
from ninth.state import DState, canonical as canonical9, empty as empty9  # noqa: E402
from model import (  # noqa: E402
    INITIAL_BUDGET,
    MAX_CHANGES,
    AttemptRecord,
    BudgetedState,
    ExplorationResult,
    attempt,
    available_changes,
    canonical_budgeted,
    census_by_budget,
    compare_with_parent,
    explore,
    independent_census_counts,
    initial_state,
    perform_change,
)


def test_initial_state() -> None:
    """The initial state has no terms, nothing asserted, and budget 4."""
    init = initial_state()
    assert init.budget == INITIAL_BUDGET
    assert init.budget == 4
    assert init.n == 0
    assert init.m == 0
    assert init.size == 0
    assert init.state == empty9()


def test_budgeted_state_validation() -> None:
    """Budget must be in 0..4 and state must carry no names."""
    valid_dstate = empty9()
    with pytest.raises(ValueError, match="Budget must be in 0..4"):
        BudgetedState(valid_dstate, -1)
    with pytest.raises(ValueError, match="Budget must be in 0..4"):
        BudgetedState(valid_dstate, 5)

    named_dstate = DState(1, (0,), (0,), (0, 0))
    with pytest.raises(ValueError, match="carries no names"):
        BudgetedState(named_dstate, 4)


def test_budgeted_state_canonical() -> None:
    """Canonical representation preserves budget and normalizes underlying state."""
    # Create non-canonical 2-term state: pair (0,1) is index 1; (1,0) is index 2.
    # Under permutation (0 1), index 1 becomes index 2.
    # canonical9 chooses the least representation.
    non_canon = DState(2, (0, 1, 0, 0), (0, 0, 0, 0))
    canon_state = canonical9(non_canon)
    assert non_canon != canon_state
    bstate = BudgetedState(non_canon, 3)
    canon_bstate = bstate.canonical()
    assert canon_bstate.budget == 3
    assert canon_bstate.state == canon_state

    # Calling canonical on already canonical state returns self
    assert canon_bstate.canonical() is canon_bstate


def test_available_changes() -> None:
    """Available changes are empty at budget 0 and non-empty otherwise."""
    init = initial_state()
    # At initial state (empty, budget 4), exactly 1 change: ADD_TERM
    avail = available_changes(init)
    assert len(avail) == 1
    assert avail[0].kind == Kind.ADD_TERM

    # At budget 0, available_changes returns empty tuple
    b0 = BudgetedState(empty9(), 0)
    assert available_changes(b0) == ()


def test_step_consumption_and_budget_decrement() -> None:
    """Each performed change strictly uses 1 budget unit."""
    s0 = initial_state()
    assert s0.budget == 4

    add_t = Change(Kind.ADD_TERM)
    rec1 = attempt(s0, add_t)
    assert rec1.performed
    assert rec1.budget_used == 1
    s1 = rec1.outcome
    assert s1.budget == 3
    assert s1.n == 1

    add_r = Change(Kind.ADD_ASSERTION, "r", 0, 0)
    rec2 = attempt(s1, add_r)
    assert rec2.performed
    assert rec2.budget_used == 1
    s2 = rec2.outcome
    assert s2.budget == 2
    assert s2.n == 1
    assert s2.m == 1


def test_attempt_at_budget_zero_changes_nothing() -> None:
    """When budget is 0, any attempt changes nothing and uses 0 budget."""
    s = BudgetedState(empty9(), 0)
    add_t = Change(Kind.ADD_TERM)

    # Via perform_change directly
    out = perform_change(s, add_t)
    assert out == s

    # Via attempt record
    rec = attempt(s, add_t)
    assert not rec.performed
    assert rec.budget_used == 0
    assert rec.outcome == s
    assert rec.source == s


def test_canonical_budgeted_helper() -> None:
    """Helper canonical_budgeted creates a canonical BudgetedState."""
    b = canonical_budgeted(empty9(), 2)
    assert b.budget == 2
    assert b.state == empty9()


def test_full_exploration() -> None:
    """Full exploration from (empty, 4) visits exactly 46 states across 5 waves."""
    expl = explore(term_bound=4, max_rounds=100)
    assert len(expl.depth) == 46
    assert len(expl.waves) == 5

    # Check state counts by budget
    counts = {b: len(states) for b, states in expl.by_budget.items()}
    expected = {4: 1, 3: 1, 2: 3, 1: 9, 0: 32}
    assert counts == expected

    # Budget 4 has depth 0, budget 3 has depth 1, ..., budget 0 has depth 4
    for bstate, d in expl.depth.items():
        assert d == INITIAL_BUDGET - bstate.budget

    # No frontier exits with term_bound=4
    assert len(expl.frontier) == 0

    # Attempts at budget 0 were tracked
    assert expl.attempts_at_budget_zero > 0
    assert expl.attempts_count > expl.performed_count


def test_exploration_with_tight_term_bound() -> None:
    """With term_bound=3, attempts to add a 4th term are flagged on frontier."""
    expl = explore(term_bound=3, max_rounds=100)
    assert len(expl.frontier) > 0
    for src, c in expl.frontier:
        assert c.kind == Kind.ADD_TERM
        assert src.n == 3


def test_exploration_with_max_rounds() -> None:
    """Limiting max_rounds truncates exploration accordingly."""
    expl = explore(max_rounds=2)
    assert len(expl.waves) == 3  # round 0, 1, 2
    assert len(expl.depth) == 1 + 1 + 3


def test_independent_census() -> None:
    """Independent mathematical census matches exploration counts at every budget."""
    census = independent_census_counts()
    census_alias = census_by_budget()
    assert census == census_alias
    assert census == {4: 1, 3: 1, 2: 3, 1: 9, 0: 32}
    assert sum(census.values()) == 46


def test_comparison_with_parent() -> None:
    """Parent comparison verifies wave sizes and revisited lower sizes."""
    expl = explore()
    comp = compare_with_parent(expl)
    assert comp["census_matches"] is True
    assert comp["total_budgeted_states"] == 46
    assert comp["max_steps"] == MAX_CHANGES

    # Check revisited states
    revisited = comp["revisited_lower_sizes"]
    assert isinstance(revisited, dict)
    # At budget 1 (k=3), 1 state is revisited at size 1: (terms=1, mults=0)
    assert revisited[1] == [(1, 0)]
    # At budget 0 (k=4), 3 states are revisited at size 2:
    # 2-term empty (2, 0), 1-term 0r0 (1, 1), 1-term 0s0 (1, 1)
    assert (2, 0) in revisited[0]
    assert (1, 1) in revisited[0]
    assert len(revisited[0]) == 3


def test_falsifier_vs_hypothesis_resolution() -> None:
    """Test resolution between hypothesis and falsifier.

    Falsifier claim:
    'At every recorded budget, the reachable states are the parent's states at the same round.'

    Under BFS discovery wave (where parent round k = states of cost k):
    - At round 1 (budget 3): parent wave = 1 state, budget 3 = 1 state. (Matches)
    - At round 2 (budget 2): parent wave = 3 states, budget 2 = 3 states. (Matches)
    - At round 3 (budget 1): parent wave = 8 states (all size 3).
      Budget 1 = 9 states (8 size 3 + 1 size 1).
      The sets of underlying states are NOT identical under BFS discovery wave!
    - At round 4 (budget 0): parent wave = 29 states (all size 4).
      Budget 0 = 32 states (29 size 4 + 3 size 2).
      The sets are NOT identical!
    - At round 5: parent reaches 104 states. Budgeted system reaches 0 states!
      Reachability terminates at budget 0.
    """
    expl = explore()

    # Budget 1 underlying states
    b1_states = {s.state for s in expl.by_budget[1]}
    assert len(b1_states) == 9

    # Check that 1-term empty is in budget 1 states
    one_term_empty = canonical9(DState(1, (0,), (0,)))
    assert one_term_empty in b1_states

    # In parent Ninth, 1-term empty has size 1, so in parent BFS depth is 1, not 3
    # Therefore under BFS discovery definition, the falsifier is refuted at round 3!
    assert any(s.n == 1 and s.m == 0 for s in b1_states)

    # Under k-step path reachability (Reach9 empty s k):
    # In Ninth, Reach9 empty s 3 holds for all 9 states (sizes 1 and 3).
    # However, beyond round 4 (k >= 5), parent reachability continues,
    # while budgeted reachability is strictly capped at 4 steps.
    assert set(expl.waves[-1]) == set(expl.by_budget[0])
    assert len(expl.waves[-1]) == len(expl.by_budget[0])
    # No wave 5
    assert len(expl.waves) == 5


def test_evidence_generation_and_check(tmp_path: Path) -> None:
    """Test evidence writing, manifest generation, and byte-identical check."""
    import evidence

    # Write evidence
    out_dir = tmp_path / "evidence"
    files = evidence.write_evidence(out_dir)
    assert len(files) == 5

    manifest = out_dir / "MANIFEST.sha256"
    assert manifest.exists()

    # Verify evidence succeeds
    ok, msg = evidence.verify_evidence(out_dir)
    assert ok is True
    assert "Byte-identical regeneration verified" in msg

    # Test missing manifest
    manifest.unlink()
    ok_no_man, msg_no_man = evidence.verify_evidence(out_dir)
    assert ok_no_man is False
    assert "Manifest missing" in msg_no_man

    # Re-write manifest
    evidence.write_evidence(out_dir)

    # Test missing evidence file
    (out_dir / "summary.json").unlink()
    ok_missing, msg_missing = evidence.verify_evidence(out_dir)
    assert ok_missing is False
    assert "Expected file summary.json missing" in msg_missing

    # Re-write and test corrupted file
    evidence.write_evidence(out_dir)
    (out_dir / "summary.json").write_text("corrupted content\n", encoding="utf-8")
    ok_corrupt, msg_corrupt = evidence.verify_evidence(out_dir)
    assert ok_corrupt is False
    assert "Byte mismatch in summary.json" in msg_corrupt


def test_evidence_cli(tmp_path: Path) -> None:
    """Test evidence CLI entrypoint with and without --check."""
    import evidence

    out_dir = tmp_path / "cli_ev"
    # CLI generate
    ret = evidence.main(["--out", str(out_dir)])
    assert ret == 0

    # CLI check pass
    ret_check = evidence.main(["--check", "--out", str(out_dir)])
    assert ret_check == 0

    # Corrupt file -> CLI check fail
    (out_dir / "summary.json").write_text("corrupt\n", encoding="utf-8")
    ret_check_fail = evidence.main(["--check", "--out", str(out_dir)])
    assert ret_check_fail == 1


```
