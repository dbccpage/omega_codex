# code bundle for atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation

Part 1. Unique sources: 5.

## `atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation/Derivation.lean.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation/Derivation.lean`
- sha256: `21fb5767214db42ad69f12ed74804af5a1a5f84be93829d713a54d561461b4f1`
- words: 1439

```lean
/-!
# Problem 05: Refusal Memory Formalization

Parent derivation: seventeenth (code/seventeenth/, lean4/Seventeenth/).

Seed change:
    "A refused change is recorded and changes nothing. Its written form is
    kept with that result; the next attempt at the same written change is
    performed even if it makes some `xrx` asserted."

This file formalizes:
1. Graph states `St` and loop predicate `HasLoop`.
2. The four kinds of changes `Change` and base obstruction `ObstructedM1`.
3. `RefusalSt`: a state carrying a refusal record.
4. Step transitions `StepRM`:
   - `unobstructed`: normal execution.
   - `refusal`: records the refused change and changes nothing about the graph.
   - `override`: executed on repeated attempt, performing the change even if it asserts some `xrx`.
5. Theorems:
   - `refusal_preserves_state`: a refused change changes nothing about the graph.
   - `refusal_accumulates_record`: the written change is kept with that result.
   - `givenA_loopfree`: the given state asserts no loop.
   - `two_step_reaches_loop`: in two steps, the refusal-then-override sequence reaches a loop state.
   - `two_step_reaches_add_loop`: adding a loop is also reached in two steps.
   - `perform_unobstructed_loopfree`: unobstructed changes from givenA preserve loop-freeness.
   - `rootA_one_step_no_loop`: no one-step transition from rootA can assert a loop.
   - `two_attempt_difference`: the two-step path produces a loop state unreachable in one step from what is given.

Standard axioms only: `propext`, `Quot.sound`, `Classical.choice`. No `sorry`, `admit`, or custom `axiom`.
-/

namespace Problem05

/-- Graph state: terms list, assertions list, distinguished names `a` and `b`. -/
structure St where
  T : List Nat
  A : List (Nat × Nat)
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- Whether a state asserts some loop `xrx`. -/
def HasLoop (s : St) : Prop :=
  ∃ x, (x, x) ∈ s.A

/-- State asserts no loop `xrx`. -/
def LoopFree (s : St) : Prop :=
  ∀ x, (x, x) ∉ s.A

/-- The four kinds of changes. -/
inductive Change where
  | addTerm (t : Nat)
  | addAssertion (x y : Nat)
  | remove (p : Nat × Nat)
  | identify (u v : Nat)
  deriving DecidableEq, Repr

/-- M1: The change would make some `xrx` asserted. -/
def ObstructedM1 (s : St) : Change → Prop
  | Change.addTerm _ => False
  | Change.addAssertion x y => x = y
  | Change.remove _ => False
  | Change.identify u v => (u, v) ∈ s.A ∨ (v, u) ∈ s.A

/-- Replacing term `v` with `u` in an endpoint. -/
def mergeEndpoints (u v : Nat) (t : Nat) : Nat :=
  if t = v then u else t

/-- Performing a change on a state. -/
def perform (s : St) : Change → St
  | Change.addTerm t => ⟨t :: s.T, s.A, s.a, s.b⟩
  | Change.addAssertion x y => ⟨s.T, (x, y) :: s.A, s.a, s.b⟩
  | Change.remove p => ⟨s.T, s.A.filter (· ≠ p), s.a, s.b⟩
  | Change.identify u v =>
    let newA := s.A.map (fun (x, y) => (mergeEndpoints u v x, mergeEndpoints u v y))
    let newT := s.T.filter (· ≠ v)
    ⟨newT, newA, mergeEndpoints u v s.a, mergeEndpoints u v s.b⟩

/-- A result carrying a base state and a refusal record. -/
structure RefusalSt where
  st : St
  refused : List Change
  deriving DecidableEq, Repr

/-- Step transition under Problem 05 refusal memory semantics. -/
inductive StepRM (rs : RefusalSt) : RefusalSt → Type where
  | unobstructed (c : Change) (hnot : ¬ ObstructedM1 rs.st c) :
      StepRM rs ⟨perform rs.st c, []⟩
  | refusal (c : Change) (hobs : ObstructedM1 rs.st c) (hnot_in : c ∉ rs.refused) :
      StepRM rs ⟨rs.st, c :: rs.refused⟩
  | override (c : Change) (hin : c ∈ rs.refused) :
      StepRM rs ⟨perform rs.st c, []⟩

/-- Multi-step reachability. -/
inductive ReachRM : RefusalSt → RefusalSt → Nat → Prop where
  | refl (rs : RefusalSt) : ReachRM rs rs 0
  | step {rs1 rs2 rs3 : RefusalSt} {n : Nat} :
      ReachRM rs1 rs2 n → StepRM rs2 rs3 → ReachRM rs1 rs3 (n + 1)

/-!
## Foundational Theorems
-/

/-- Theorem 1: A refused change changes nothing about the graph state. -/
theorem refusal_preserves_state (s : St) (R : List Change) (c : Change) :
    (⟨s, c :: R⟩ : RefusalSt).st = s := by
  rfl

/-- Theorem 2: The refused written change is kept with that result. -/
theorem refusal_accumulates_record (s : St) (R : List Change) (c : Change) :
    c ∈ (⟨s, c :: R⟩ : RefusalSt).refused := by
  simp

/-- The given beginning: `a=0`, `b=1`, `arb` asserted. -/
def givenA : St := ⟨[0, 1], [(0, 1)], 0, 1⟩

/-- The initial refusal state: what is given, empty refusal memory. -/
def rootA : RefusalSt := ⟨givenA, []⟩

/-- `givenA` asserts no loop. -/
theorem givenA_loopfree : LoopFree givenA := by
  intro x hx
  simp [givenA] at hx
  omega

/-- The identification of `0` and `1` in `givenA`. -/
def ident01 : Change := Change.identify 0 1

/-- `ident01` is obstructed on `givenA`. -/
theorem ident01_obstructed : ObstructedM1 givenA ident01 := by
  dsimp [ObstructedM1, ident01, givenA]
  left
  simp

/-- Performing `ident01` merges `0` and `1` and asserts `(0, 0)`. -/
theorem perform_ident01_has_loop : HasLoop (perform givenA ident01) := by
  dsimp [HasLoop, perform, givenA, ident01, mergeEndpoints]
  refine ⟨0, ?_⟩
  simp

/-- Adding `0r0` is obstructed on `givenA`. -/
def addLoop00 : Change := Change.addAssertion 0 0

theorem addLoop00_obstructed : ObstructedM1 givenA addLoop00 := by
  dsimp [ObstructedM1, addLoop00]

theorem perform_addLoop00_has_loop : HasLoop (perform givenA addLoop00) := by
  dsimp [HasLoop, perform, givenA, addLoop00]
  refine ⟨0, ?_⟩
  simp

/-- In 1 step from `rootA`, an attempt at `ident01` leads to a refusal state asserting NO loop. -/
def step1_ident01_refusal :
    StepRM rootA ⟨givenA, [ident01]⟩ :=
  StepRM.refusal ident01 ident01_obstructed (by simp [rootA])

theorem step1_ident01_loopfree : LoopFree (⟨givenA, [ident01]⟩ : RefusalSt).st :=
  givenA_loopfree

/-- In step 2, the repeated attempt at `ident01` triggers the override. -/
def step2_ident01_override :
    StepRM ⟨givenA, [ident01]⟩ ⟨perform givenA ident01, []⟩ :=
  StepRM.override ident01 (by simp)

/-- Main Reachability Theorem:
    A loop state is reachable in 2 steps from what is given via refusal memory. -/
theorem two_step_reaches_loop :
    ReachRM rootA ⟨perform givenA ident01, []⟩ 2 ∧
    HasLoop (perform givenA ident01) := by
  have r1 : ReachRM rootA ⟨givenA, [ident01]⟩ 1 :=
    ReachRM.step (ReachRM.refl rootA) step1_ident01_refusal
  have r2 : ReachRM rootA ⟨perform givenA ident01, []⟩ 2 :=
    ReachRM.step r1 step2_ident01_override
  exact ⟨r2, perform_ident01_has_loop⟩

/-- The same holds for adding `0r0`: reached in 2 steps via refusal memory. -/
theorem two_step_reaches_add_loop :
    ReachRM rootA ⟨perform givenA addLoop00, []⟩ 2 ∧
    HasLoop (perform givenA addLoop00) := by
  have s1 : StepRM rootA ⟨givenA, [addLoop00]⟩ :=
    StepRM.refusal addLoop00 addLoop00_obstructed (by simp [rootA])
  have s2 : StepRM ⟨givenA, [addLoop00]⟩ ⟨perform givenA addLoop00, []⟩ :=
    StepRM.override addLoop00 (by simp)
  have r1 := ReachRM.step (ReachRM.refl rootA) s1
  have r2 := ReachRM.step r1 s2
  exact ⟨r2, perform_addLoop00_has_loop⟩

/-- Helper: perform an unobstructed step on givenA produces no loop. -/
theorem perform_unobstructed_loopfree (c : Change) (hu : ¬ ObstructedM1 givenA c) :
    LoopFree (perform givenA c) := by
  intro x hx
  cases c with
  | addTerm t =>
    dsimp [perform, givenA] at hx
    simp at hx
    omega
  | addAssertion u v =>
    dsimp [perform, givenA] at hx
    simp at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
    · exact hu rfl
    · omega
  | remove p =>
    dsimp [perform, givenA] at hx
    have hmem := (List.mem_filter.1 hx).1
    simp at hmem
    omega
  | identify u v =>
    dsimp [ObstructedM1] at hu
    dsimp [perform, givenA] at hx
    simp [mergeEndpoints] at hx
    rcases hx with ⟨h1, h2⟩
    by_cases h0v : 0 = v
    · by_cases h1v : 1 = v
      · omega
      · rw [if_pos h0v] at h1
        rw [if_neg h1v] at h2
        subst h0v h1 h2
        apply hu
        right
        simp [givenA]
    · by_cases h1v : 1 = v
      · rw [if_neg h0v] at h1
        rw [if_pos h1v] at h2
        subst h1v h1 h2
        apply hu
        left
        simp [givenA]
      · rw [if_neg h0v] at h1
        rw [if_neg h1v] at h2
        omega

/-- In 1 step from rootA, NO state with a loop can be reached. -/
theorem rootA_one_step_no_loop (rs' : RefusalSt) (step : StepRM rootA rs') :
    ¬ HasLoop rs'.st := by
  cases step with
  | unobstructed c hnot =>
    intro ⟨x, hx⟩
    exact perform_unobstructed_loopfree c hnot x hx
  | refusal c _ _ =>
    intro ⟨x, hx⟩
    exact givenA_loopfree x hx
  | override c hin =>
    cases hin

/-- Two-Attempt Difference:
    A loop state is impossible in one step from rootA, but exists in two steps. -/
theorem two_attempt_difference :
    (∀ rs', StepRM rootA rs' → ¬ HasLoop rs'.st) ∧
    (∃ rs'', ReachRM rootA rs'' 2 ∧ HasLoop rs''.st) :=
  ⟨rootA_one_step_no_loop, ⟨⟨perform givenA ident01, []⟩, two_step_reaches_loop.1, two_step_reaches_loop.2⟩⟩

#print axioms two_step_reaches_loop
#print axioms two_attempt_difference

end Problem05

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation/evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation/evidence.py`
- sha256: `32ea947d5baa375e91e646891a6d74c1d18aab9d9e0830419b997cb0cc613674`
- words: 812

```python
"""Deterministic evidence generator for Problem 05: Refusal Memory.

Parent derivation: seventeenth.

Artifacts generated:
1. `summary.json`: exploration totals, round distributions, loop discovery rounds.
2. `comparison.json`: seventeenth A-replace vs Problem 05 refusal memory vs seventeenth A-perform.
3. `frontier.json`: exact bounded frontier cuts and unexpanded counts.
4. `census.json`: independent census counts.
5. `MANIFEST.sha256`: cryptographic hashes of generated artifacts.

Supports `--check` flag to regenerate into a temporary directory and verify byte-identity.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import sys
import tempfile
from pathlib import Path
from typing import Sequence

HERE = Path(__file__).resolve().parent
ROOT = Path(__file__).resolve().parents[4]
if str(HERE) not in sys.path:  # pragma: no cover
    sys.path.insert(0, str(HERE))
if str(ROOT / "code") not in sys.path:  # pragma: no cover
    sys.path.insert(0, str(ROOT / "code"))

from model import (
    Closure,
    RefusalState,
    closure,
    independent_census,
    loopfree_census,
)
from seventeenth.explore import closure_perform as seventeenth_closure_perform
from seventeenth.explore import closure_unobstructed as seventeenth_closure_replace
from xry.state import Sameness, given

EVIDENCE_FILES = (
    "summary.json",
    "comparison.json",
    "frontier.json",
    "census.json",
)


def compute_sha256(path: Path) -> str:
    """Compute hex SHA-256 digest of a file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def generate_all_evidence(out_dir: Path) -> list[Path]:
    """Generate all evidence artifacts into `out_dir`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    written: list[Path] = []

    # 1. Summary of explorations across settings
    summary_data: dict[str, object] = {}
    runs: dict[str, Closure] = {}

    for bra in (False, True):
        for sameness in (Sameness.ANCHORED, Sameness.FREE):
            run_key = f"bra_{bra}_{sameness.value}"
            start = given(bra, sameness)
            # Explore under refusal memory: bound 3, 4 rounds
            cl = closure(start, bound=3, rounds=4, enter_obstructed=False, keep_log=True)
            runs[run_key] = cl

            # Count by round
            by_round: dict[int, int] = {}
            for s, r in cl.depth.items():
                by_round[r] = by_round.get(r, 0) + 1

            # First loop round
            loop_rounds = [r for s, r in cl.depth.items() if s.has_loop]
            first_loop_round = min(loop_rounds) if loop_rounds else None

            # First oneLoop round
            one_loop_rounds = [
                r for s, r in cl.depth.items() if s.n == 1 and s.has_loop
            ]
            first_oneloop_round = min(one_loop_rounds) if one_loop_rounds else None

            summary_data[run_key] = {
                "total_results": len(cl.depth),
                "by_round": {str(k): v for k, v in sorted(by_round.items())},
                "first_loop_round": first_loop_round,
                "first_oneloop_round": first_oneloop_round,
                "frontier_count": len(cl.frontier),
                "unexpanded_count": len(cl.unexpanded),
            }

    p_summary = out_dir / "summary.json"
    p_summary.write_text(json.dumps(summary_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_summary)

    # 2. Comparison with seventeenth
    comparison_data: dict[str, object] = {}
    for bra in (False, True):
        for sameness in (Sameness.ANCHORED, Sameness.FREE):
            cfg = f"bra_{bra}_{sameness.value}"
            start = given(bra, sameness)
            # Seventeenth A-replace (refusal without memory)
            seventeenth_rep = seventeenth_closure_replace(start, bound=3, rounds=4)
            # Problem 05 refusal memory
            p05_rep = closure(start, bound=3, rounds=4, enter_obstructed=False)
            # Seventeenth A-perform (perform immediately)
            seventeenth_perf = seventeenth_closure_perform(start, bound=3, rounds=4)

            # Check loop states reached
            sev_rep_loops = [s for s in seventeenth_rep.depth if s.loops]
            p05_loops = [s for s in p05_rep.depth if s.has_loop]
            sev_perf_loops = [s for s in seventeenth_perf.depth if s.loops]

            # Round of oneLoop
            oneloop_sev_rep = None
            for replacement_state, r in seventeenth_rep.depth.items():
                if replacement_state.n == 1 and replacement_state.loops:
                    oneloop_sev_rep = r
                    break

            oneloop_p05 = None
            for memory_state, r in p05_rep.depth.items():
                if memory_state.n == 1 and memory_state.has_loop:
                    oneloop_p05 = r
                    break

            oneloop_sev_perf = None
            for performed_state, r in seventeenth_perf.depth.items():
                if performed_state.n == 1 and performed_state.loops:
                    oneloop_sev_perf = r
                    break

            comparison_data[cfg] = {
                "seventeenth_replace": {
                    "total_states": len(seventeenth_rep.depth),
                    "loop_states_count": len(sev_rep_loops),
                    "oneloop_round": oneloop_sev_rep,
                },
                "problem05_refusal_memory": {
                    "total_states": len(p05_rep.depth),
                    "loop_states_count": len(p05_loops),
                    "oneloop_round": oneloop_p05,
                },
                "seventeenth_perform": {
                    "total_states": len(seventeenth_perf.depth),
                    "loop_states_count": len(sev_perf_loops),
                    "oneloop_round": oneloop_sev_perf,
                },
                "falsifier_agrees_with_seventeenth": (
                    len(p05_loops) == len(sev_rep_loops) and oneloop_p05 == oneloop_sev_rep
                ),
            }

    p_comp = out_dir / "comparison.json"
    p_comp.write_text(json.dumps(comparison_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_comp)

    # 3. Frontier and unexpanded details
    frontier_data: dict[str, object] = {}
    for run_key, cl in runs.items():
        frontier_data[run_key] = {
            "frontier_sample": list(cl.frontier[:10]),
            "frontier_total": len(cl.frontier),
            "unexpanded_sample": list(cl.unexpanded[:10]),
            "unexpanded_total": len(cl.unexpanded),
        }
    p_frontier = out_dir / "frontier.json"
    p_frontier.write_text(json.dumps(frontier_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_frontier)

    # 4. Independent census counts
    census_data: dict[str, object] = {
        "anchored_bound_1": len(independent_census(bound=1, sameness=Sameness.ANCHORED)),
        "anchored_bound_2": len(independent_census(bound=2, sameness=Sameness.ANCHORED)),
        "free_bound_1": len(independent_census(bound=1, sameness=Sameness.FREE)),
        "free_bound_2": len(independent_census(bound=2, sameness=Sameness.FREE)),
        "loopfree_anchored_bound_1": len(loopfree_census(bound=1, sameness=Sameness.ANCHORED)),
        "loopfree_anchored_bound_2": len(loopfree_census(bound=2, sameness=Sameness.ANCHORED)),
        "loopfree_free_bound_1": len(loopfree_census(bound=1, sameness=Sameness.FREE)),
        "loopfree_free_bound_2": len(loopfree_census(bound=2, sameness=Sameness.FREE)),
    }
    p_census = out_dir / "census.json"
    p_census.write_text(json.dumps(census_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_census)

    # 5. MANIFEST.sha256
    lines: list[str] = []
    for name in sorted(EVIDENCE_FILES):
        p = out_dir / name
        digest = compute_sha256(p)
        lines.append(f"{digest}  {name}\n")
    p_manifest = out_dir / "MANIFEST.sha256"
    p_manifest.write_text("".join(lines), encoding="utf-8", newline="\n")
    written.append(p_manifest)

    return written


def verify_check(evidence_dir: Path) -> bool:
    """Verify evidence against a fresh regeneration in a temporary directory."""
    temp_dir = Path(tempfile.mkdtemp(prefix="evidence_check_"))
    try:
        generate_all_evidence(temp_dir)
        for name in EVIDENCE_FILES + ("MANIFEST.sha256",):
            orig_path = evidence_dir / name
            gen_path = temp_dir / name
            if not orig_path.exists():
                print(f"Check failed: missing expected file {orig_path}")
                return False
            if compute_sha256(orig_path) != compute_sha256(gen_path):
                print(f"Check failed: hash mismatch on {name}")
                return False
        return True
    finally:
        shutil.rmtree(temp_dir, ignore_errors=True)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        default=HERE / "evidence",
        help="Directory to write evidence files",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Check byte-identical regeneration against committed evidence",
    )
    args = parser.parse_args(argv)

    if args.check:
        ok = verify_check(args.out)
        if ok:
            print("Evidence check passed: byte-identical regeneration verified.")
            return 0
        else:
            print("Evidence check failed.")
            return 1

    generate_all_evidence(args.out)
    print(f"Generated {len(EVIDENCE_FILES) + 1} evidence files in {args.out}")
    return 0


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation/model.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation/model.py`
- sha256: `aad80eeed08bc13e07be04a2bbe8fa2af26c0597e3bc799a471b41144be7beda`
- words: 1291

```python
"""Typed Python model for Problem 05: Refusal Memory.

Parent derivation: seventeenth (code/seventeenth/, lean4/Seventeenth/).

Seed change:
    "A refused change is recorded and changes nothing. Its written form is
    kept with that result; the next attempt at the same written change is
    performed even if it makes some `xrx` asserted."

Key concepts:
- `RefusalState`: carries a base seventeenth `State` and a `frozenset[Change]`
  representing the written forms of refused changes kept with that result.
- Obstruction: M1 (base obstruction: assertions that would become `xrx`) and
  M2 (outcome has `xrx`).
- Answer readings:
  - `replace` (A-replace + memory): First attempt at an obstructed change is
    refused and recorded with the state, changing no terms/assertions. The next
    attempt at that same change triggers the override and is performed even if
    it asserts some `xrx`.
  - `perform` (A-perform): Every change is performed immediately on attempt 1.
- Sameness:
  - ANCHORED: terms `a` and `b` preserved.
  - FREE: all term permutations.
  Two results differing only in term writing are the same result. Canonicalization
  minimizes over valid term permutations acting on both graph and refusal record.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass
from enum import Enum
from itertools import permutations
from pathlib import Path
from typing import Iterable, Sequence

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT / "code") not in sys.path:  # pragma: no cover
    sys.path.insert(0, str(ROOT / "code"))

from seventeenth.loop import has_xrx as seventeenth_has_xrx, obstructed_m1
from xry.changes import Change, Kind, changes, obstruction, perform
from xry.state import (
    GIVEN_ASSERTIONS,
    GIVEN_TERMS,
    Sameness,
    State,
    _rewrite_mask,
    _rewritings,
    canonical as canonical_base,
    given,
    letter,
)


class RecordScope(Enum):
    """How the refusal memory behaves across transitions."""

    LOCAL = "local"  # kept strictly with that result; fresh results begin empty
    CARRIED = "carried"  # carried to successor states if still valid


@dataclass(frozen=True)
class RefusalState:
    """A result carrying a base seventeenth graph state and a refusal record."""

    state: State
    refused: frozenset[Change] = frozenset()

    def __post_init__(self) -> None:
        # Validate that all changes in refused mention valid terms of state
        for c in self.refused:
            if c.x >= self.state.n or c.y >= self.state.n:
                raise ValueError("refused change mentions term not in state")

    @property
    def n(self) -> int:
        return self.state.n

    @property
    def m(self) -> int:
        return self.state.m

    @property
    def has_loop(self) -> bool:
        return bool(self.state.loops)

    def key(self) -> str:
        """Deterministic string key for this refusal state."""
        base_key = self.state.key()
        if not self.refused:
            return base_key
        sorted_refused = sorted(c.written(self.state) for c in self.refused)
        return f"{base_key}|refused:[{'; '.join(sorted_refused)}]"

    def added(self) -> tuple[int, int]:
        """(terms added to given, assertions added to given)."""
        return self.state.n - GIVEN_TERMS, self.state.m - GIVEN_ASSERTIONS


def rewrite_change(c: Change, p: tuple[int, ...]) -> Change:
    """Map a change under term permutation `p`."""
    if c.kind is Kind.ADD_TERM:
        return c
    if c.kind is Kind.IDENTIFY:
        u, v = p[c.x], p[c.y]
        return Change(Kind.IDENTIFY, min(u, v), max(u, v))
    return Change(c.kind, p[c.x], p[c.y])


def rewrite_refusal_state(s: RefusalState, p: tuple[int, ...]) -> RefusalState:
    """Apply permutation `p` to both base state and refusal record."""
    n = s.state.n
    names = None if s.state.names is None else (p[s.state.names[0]], p[s.state.names[1]])
    new_state = State.of(n, ((p[x], p[y]) for x, y in s.state.pairs), names)
    new_refused = frozenset(rewrite_change(c, p) for c in s.refused)
    return RefusalState(new_state, new_refused)


def canonical_refusal(s: RefusalState) -> RefusalState:
    """Canonical representative under the state's sameness convention."""
    n = s.state.n
    best_tuple: tuple[int, int, int, tuple[tuple[str, int, int], ...]] | None = None
    best_state: RefusalState | None = None

    for p, tables in _rewritings(n):
        if s.state.names is not None:
            a = p[s.state.names[0]]
            b = p[s.state.names[1]]
        else:
            a, b = 0, 0
        mask = _rewrite_mask(s.state.mask, tables)
        perm_refused = tuple(
            sorted(
                (c.kind.value, c.x, c.y)
                for c in (rewrite_change(c_orig, p) for c_orig in s.refused)
            )
        )
        cand = (mask, a, b, perm_refused)
        if best_tuple is None or cand < best_tuple:
            best_tuple = cand
            names = (a, b) if s.state.names is not None else None
            rewritten_state = State(n, mask, names)
            rewritten_refused = frozenset(rewrite_change(c, p) for c in s.refused)
            best_state = RefusalState(rewritten_state, rewritten_refused)

    assert best_state is not None
    return best_state


@dataclass(frozen=True)
class StepOutcome:
    """Result of attempting a change on a RefusalState."""

    target: RefusalState
    is_refusal: bool
    is_override: bool
    obstructed: bool


def attempt_step(
    s: RefusalState,
    c: Change,
    *,
    enter_obstructed: bool = False,
    scope: RecordScope = RecordScope.LOCAL,
) -> StepOutcome:
    """Attempt change `c` on refusal state `s`.

    If `enter_obstructed` is True (A-perform reading):
        Every change is performed immediately, ignoring refusal memory.
    If `enter_obstructed` is False (A-replace with memory):
        - If unobstructed: performed normally.
        - If obstructed and `c` not in `s.refused`:
            Refused: state changes nothing, `c` is added to refusal memory.
        - If obstructed and `c` in `s.refused`:
            Override: performed even if it makes some `xrx` asserted.
    """
    blocked = obstructed_m1(s.state, c)

    if enter_obstructed:
        # A-perform: always perform immediately
        out_state = perform(s.state, c)
        return StepOutcome(
            target=canonical_refusal(RefusalState(out_state, frozenset())),
            is_refusal=False,
            is_override=False,
            obstructed=blocked,
        )

    if not blocked:
        # Unobstructed change: perform
        out_state = perform(s.state, c)
        if scope is RecordScope.LOCAL:
            next_refused: frozenset[Change] = frozenset()
        else:
            # Carry valid refused changes
            carried = set()
            for r in s.refused:
                if r.x < out_state.n and r.y < out_state.n:
                    carried.add(r)
            next_refused = frozenset(carried)
        return StepOutcome(
            target=canonical_refusal(RefusalState(out_state, next_refused)),
            is_refusal=False,
            is_override=False,
            obstructed=False,
        )

    # Obstructed change under refusal reading
    if c not in s.refused:
        # First attempt: refused! Changes nothing, kept with this result.
        new_refused = s.refused | {c}
        return StepOutcome(
            target=canonical_refusal(RefusalState(s.state, new_refused)),
            is_refusal=True,
            is_override=False,
            obstructed=True,
        )

    # Repeated attempt: override fires!
    out_state = perform(s.state, c)
    if scope is RecordScope.LOCAL:
        next_refused = frozenset()
    else:
        carried = {r for r in s.refused if r != c and r.x < out_state.n and r.y < out_state.n}
        next_refused = frozenset(carried)
    return StepOutcome(
        target=canonical_refusal(RefusalState(out_state, next_refused)),
        is_refusal=False,
        is_override=True,
        obstructed=True,
    )


@dataclass(frozen=True)
class StepRecord:
    """One logged attempted change."""

    reading: str
    round: int
    state: str
    change: str
    obstructed: bool
    outcome: str
    is_refusal: bool
    is_override: bool


@dataclass
class Closure:
    """States reached by round, exact frontier, and step log."""

    depth: dict[RefusalState, int]
    frontier: tuple[str, ...]
    log: tuple[StepRecord, ...] = ()
    unexpanded: tuple[str, ...] = ()


def closure(
    start_state: State,
    bound: int,
    rounds: int,
    *,
    enter_obstructed: bool = False,
    scope: RecordScope = RecordScope.LOCAL,
    keep_log: bool = False,
) -> Closure:
    """Breadth-first exploration of results.

    Cut when outcome terms exceed `bound` (placed in frontier).
    """
    if rounds < 0 or bound < start_state.n:
        raise ValueError("bound below start or negative rounds")

    root = canonical_refusal(RefusalState(start_state, frozenset()))
    depth: dict[RefusalState, int] = {root: 0}
    wave = [root]
    frontier: list[str] = []
    log: list[StepRecord] = []
    reading = "perform" if enter_obstructed else "replace_memory"

    for round_index in range(1, rounds + 1):
        found: list[RefusalState] = []
        for curr in wave:
            for c in changes(curr.state):
                outcome = attempt_step(curr, c, enter_obstructed=enter_obstructed, scope=scope)
                if outcome.target.n > bound:
                    frontier.append(f"{curr.key()}|{c.written(curr.state)}|terms")
                    continue
                if outcome.target not in depth:
                    depth[outcome.target] = round_index
                    found.append(outcome.target)
                if keep_log:
                    log.append(
                        StepRecord(
                            reading=reading,
                            round=round_index,
                            state=curr.key(),
                            change=c.written(curr.state),
                            obstructed=outcome.obstructed,
                            outcome=outcome.target.key(),
                            is_refusal=outcome.is_refusal,
                            is_override=outcome.is_override,
                        )
                    )
        # Sort found wave deterministically
        wave = sorted(found, key=lambda s: (s.state.n, s.state.m, s.key()))

    unexpanded = tuple(sorted(s.key() for s in wave))
    return Closure(depth, tuple(sorted(set(frontier))), tuple(log), unexpanded)


def independent_census(bound: int, sameness: Sameness) -> set[RefusalState]:
    """Independent enumeration of all canonical refusal states within `bound` terms."""
    if bound < 1:
        raise ValueError("bound must be at least 1")
    out: set[RefusalState] = set()

    for n in range(1, bound + 1):
        total_pairs = [(x, y) for x in range(n) for y in range(n)]
        name_options: tuple[tuple[int, int] | None, ...]
        if sameness is Sameness.ANCHORED:
            name_options = tuple((a, b) for a in range(n) for b in range(n))
        else:
            name_options = (None,)

        for mask in range(1 << (n * n)):
            for names in name_options:
                base = State(n, mask, names)
                # Find all possible obstructed changes on base
                obs_changes = [c for c in changes(base) if obstructed_m1(base, c)]
                # Number of subsets of obstructed changes:
                num_subsets = 1 << len(obs_changes)
                for bits in range(num_subsets):
                    subset = frozenset(
                        obs_changes[i] for i in range(len(obs_changes)) if (bits >> i) & 1
                    )
                    out.add(canonical_refusal(RefusalState(base, subset)))
    return out


def loopfree_census(bound: int, sameness: Sameness) -> set[RefusalState]:
    """Census restricted to base states asserting no `xrx` and empty refusal memory."""
    all_states = independent_census(bound, sameness)
    return {s for s in all_states if not s.has_loop and not s.refused}

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation/test_derivation.py`
- sha256: `0cab94c5afb468c0b05614be0d623c79d03beab8eeaf9a62ea81204c797d5f8d`
- words: 1199

```python
"""Pytest suite for Problem 05: Refusal Memory.

Tests:
- Refusal recording: First attempt at an obstructed change changes nothing about
  terms or assertions and keeps written change in refusal memory.
- Override step: Repeated attempt at that same change performs the change even if
  it makes some `xrx` asserted.
- Loop creation on second attempt: Loop states like `oneLoop` and `added_loop`
  are reached at round 2, whereas seventeenth A-replace never reaches them, and
  A-perform reaches them at round 1.
- Canonicalization under ANCHORED and FREE sameness.
- RecordScope (LOCAL and CARRIED).
- Exploration, exact frontier, and independent census.
- 100% coverage of model.py.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from model import (
    Closure,
    RecordScope,
    RefusalState,
    StepOutcome,
    attempt_step,
    canonical_refusal,
    closure,
    independent_census,
    loopfree_census,
    rewrite_change,
    rewrite_refusal_state,
)
from seventeenth.loop import has_xrx
from xry.changes import Change, Kind, changes
from xry.state import Sameness, State, canonical, given


def test_refusal_state_properties() -> None:
    s = State.of(2, [(0, 1)], (0, 1))
    c = Change(Kind.IDENTIFY, 0, 1)
    rs = RefusalState(s, frozenset([c]))
    assert rs.n == 2
    assert rs.m == 1
    assert not rs.has_loop
    assert "refused:" in rs.key()
    assert rs.added() == (0, 0)

    # Empty refusal key
    rs_empty = RefusalState(s, frozenset())
    assert rs_empty.key() == s.key()

    # Invalid term raises ValueError
    bad_change = Change(Kind.ADD_ASSERTION, 0, 5)
    with pytest.raises(ValueError, match="not in state"):
        RefusalState(s, frozenset([bad_change]))


def test_rewrite_change_all_kinds() -> None:
    p = (2, 0, 1)
    c_term = Change(Kind.ADD_TERM)
    assert rewrite_change(c_term, p) == c_term

    c_ident = Change(Kind.IDENTIFY, 0, 1)
    # p[0]=2, p[1]=0 -> min=0, max=2
    assert rewrite_change(c_ident, p) == Change(Kind.IDENTIFY, 0, 2)

    c_add = Change(Kind.ADD_ASSERTION, 0, 1)
    assert rewrite_change(c_add, p) == Change(Kind.ADD_ASSERTION, 2, 0)

    c_rem = Change(Kind.REMOVE, 1, 0)
    assert rewrite_change(c_rem, p) == Change(Kind.REMOVE, 0, 2)


def test_refusal_recording_on_first_attempt() -> None:
    """First attempt at obstructed change is refused and kept with result."""
    start = given(False, Sameness.ANCHORED)
    rs = RefusalState(start, frozenset())
    c_ident = Change(Kind.IDENTIFY, 0, 1)

    outcome = attempt_step(rs, c_ident, enter_obstructed=False)
    assert outcome.obstructed
    assert outcome.is_refusal
    assert not outcome.is_override
    # Terms and assertions unchanged
    assert outcome.target.state == start
    # Written form kept in refused set
    assert c_ident in outcome.target.refused
    assert len(outcome.target.refused) == 1
    assert not outcome.target.has_loop


def test_override_step_on_second_attempt_creates_loop() -> None:
    """Second attempt at the same written change performs override, creating loop."""
    start = given(False, Sameness.ANCHORED)
    c_ident = Change(Kind.IDENTIFY, 0, 1)
    rs_refused = RefusalState(start, frozenset([c_ident]))

    outcome = attempt_step(rs_refused, c_ident, enter_obstructed=False)
    assert outcome.obstructed
    assert not outcome.is_refusal
    assert outcome.is_override
    # One-term outcome asserting a loop (oneLoop)
    assert outcome.target.n == 1
    assert outcome.target.m == 1
    assert outcome.target.has_loop
    assert outcome.target.state.has(0, 0)


def test_override_for_add_loop_assertion() -> None:
    """Adding ara is obstructed, refused on attempt 1, performed on attempt 2."""
    start = given(False, Sameness.ANCHORED)
    c_loop = Change(Kind.ADD_ASSERTION, 0, 0)
    rs = RefusalState(start, frozenset())

    # Attempt 1: refused
    out1 = attempt_step(rs, c_loop, enter_obstructed=False)
    assert out1.is_refusal
    assert not out1.target.has_loop

    # Attempt 2: override
    out2 = attempt_step(out1.target, c_loop, enter_obstructed=False)
    assert out2.is_override
    assert out2.target.has_loop
    assert out2.target.state.has(0, 0)
    assert out2.target.n == 2


def test_unobstructed_step_performs_normally() -> None:
    """Unobstructed changes (remove, add term, legal assertion) perform normally."""
    start = given(False, Sameness.ANCHORED)
    c_add_term = Change(Kind.ADD_TERM)
    rs = RefusalState(start, frozenset([Change(Kind.IDENTIFY, 0, 1)]))

    # LOCAL scope clears refusal record on transition
    out_local = attempt_step(rs, c_add_term, scope=RecordScope.LOCAL)
    assert not out_local.obstructed
    assert not out_local.is_refusal
    assert not out_local.is_override
    assert out_local.target.n == 3
    assert len(out_local.target.refused) == 0

    # CARRIED scope preserves valid refused changes
    out_carried = attempt_step(rs, c_add_term, scope=RecordScope.CARRIED)
    assert out_carried.target.n == 3
    assert Change(Kind.IDENTIFY, 0, 1) in out_carried.target.refused

    # CARRIED scope with override drops the executed change
    rs_for_override = RefusalState(
        start, frozenset([Change(Kind.IDENTIFY, 0, 1), Change(Kind.ADD_ASSERTION, 0, 0)])
    )
    out_override_carried = attempt_step(
        rs_for_override, Change(Kind.IDENTIFY, 0, 1), scope=RecordScope.CARRIED
    )
    assert out_override_carried.is_override
    # 0r0 mentions term 0 which exists in 1-term state
    assert Change(Kind.ADD_ASSERTION, 0, 0) in out_override_carried.target.refused
    assert Change(Kind.IDENTIFY, 0, 1) not in out_override_carried.target.refused


def test_enter_obstructed_reading() -> None:
    """Under enter_obstructed=True (A-perform), changes are performed immediately."""
    start = given(False, Sameness.ANCHORED)
    c_ident = Change(Kind.IDENTIFY, 0, 1)
    rs = RefusalState(start, frozenset())

    outcome = attempt_step(rs, c_ident, enter_obstructed=True)
    assert outcome.obstructed
    assert not outcome.is_refusal
    assert not outcome.is_override
    assert outcome.target.has_loop
    assert outcome.target.n == 1


def test_canonical_refusal_free_and_anchored() -> None:
    """Canonicalization under FREE permutes terms to least representation."""
    s = State.of(3, [(0, 1), (1, 2)], None)
    c1 = Change(Kind.ADD_ASSERTION, 0, 0)
    c2 = Change(Kind.ADD_ASSERTION, 2, 2)
    rs1 = RefusalState(s, frozenset([c1]))
    canon1 = canonical_refusal(rs1)
    assert isinstance(canon1, RefusalState)

    # Test rewrite_refusal_state with names and without names
    p = (1, 0, 2)
    rewritten = rewrite_refusal_state(rs1, p)
    assert rewritten.state.n == 3
    assert Change(Kind.ADD_ASSERTION, 1, 1) in rewritten.refused

    s_anchored = State.of(3, [(0, 1), (1, 2)], (0, 1))
    rs_anchored = RefusalState(s_anchored, frozenset([c1]))
    rewritten_anchored = rewrite_refusal_state(rs_anchored, p)
    assert rewritten_anchored.state.names == (1, 0)

    # Test CARRIED scope when term count decreases (identification) dropping invalid change
    s2 = State.of(3, [(0, 1)], (0, 1))
    c_out_of_bounds_after_merge = Change(Kind.ADD_ASSERTION, 2, 2)
    rs_drop = RefusalState(s2, frozenset([c_out_of_bounds_after_merge]))
    # identify 1 and 2 (reducing terms from 3 to 2)
    out_drop = attempt_step(rs_drop, Change(Kind.IDENTIFY, 1, 2), scope=RecordScope.CARRIED)
    assert out_drop.target.n == 2
    assert c_out_of_bounds_after_merge not in out_drop.target.refused


def test_closure_exploration_and_falsifier_resolution() -> None:
    """Closure under refusal memory reaches loop states at round 2, falsifying agreement with seventeenth."""
    start = given(False, Sameness.ANCHORED)

    # Explore under refusal memory
    cl = closure(start, bound=2, rounds=3, enter_obstructed=False, keep_log=True)
    assert cl.depth[canonical_refusal(RefusalState(start, frozenset()))] == 0

    # In round 1, refusal states are reached
    refusal_states = [s for s, d in cl.depth.items() if d == 1 and s.refused]
    assert len(refusal_states) > 0
    assert all(not s.has_loop for s in refusal_states)

    # In round 2, loop states ARE reached!
    loop_states_round2 = [s for s, d in cl.depth.items() if d == 2 and s.has_loop]
    assert len(loop_states_round2) > 0

    # Compare with A-perform (enter_obstructed=True):
    # Under A-perform, loop states are reached at round 1
    cl_perform = closure(start, bound=2, rounds=3, enter_obstructed=True, keep_log=True)
    loop_states_perform_r1 = [s for s, d in cl_perform.depth.items() if d == 1 and s.has_loop]
    assert len(loop_states_perform_r1) > 0

    # Agreement fails:
    # 1. Under seventeenth A-replace: 0 loop states are ever reached.
    # 2. In Problem 05 refusal memory: loop states are reached at round 2.
    # 3. Under seventeenth A-perform: loop states are reached at round 1.
    assert len(loop_states_round2) > 0
    assert (
        canonical_refusal(RefusalState(State.of(1, [(0, 0)], (0, 0)), frozenset()))
        in cl.depth
    )
    assert (
        cl.depth[canonical_refusal(RefusalState(State.of(1, [(0, 0)], (0, 0)), frozenset()))]
        == 2
    )

    # Check frontier and unexpanded
    assert isinstance(cl.frontier, tuple)
    assert len(cl.unexpanded) > 0
    assert len(cl.log) > 0


def test_closure_validation_errors() -> None:
    start = given(False, Sameness.ANCHORED)
    with pytest.raises(ValueError, match="bound below start or negative rounds"):
        closure(start, bound=1, rounds=2)
    with pytest.raises(ValueError, match="bound below start or negative rounds"):
        closure(start, bound=2, rounds=-1)


def test_independent_census() -> None:
    census_anchored = independent_census(bound=1, sameness=Sameness.ANCHORED)
    assert len(census_anchored) > 0

    census_free = independent_census(bound=1, sameness=Sameness.FREE)
    assert len(census_free) > 0

    loopfree = loopfree_census(bound=1, sameness=Sameness.FREE)
    assert all(not s.has_loop and not s.refused for s in loopfree)

    with pytest.raises(ValueError, match="at least 1"):
        independent_census(bound=0, sameness=Sameness.FREE)


def test_both_beginnings_and_sameness_options() -> None:
    for bra in (False, True):
        for sameness in (Sameness.ANCHORED, Sameness.FREE):
            start = given(bra, sameness)
            cl = closure(start, bound=2, rounds=2, enter_obstructed=False)
            assert len(cl.depth) > 0


def test_evidence_generation_and_check(tmp_path: Path) -> None:
    from evidence import generate_all_evidence, main, verify_check
    written = generate_all_evidence(tmp_path)
    assert len(written) == 5
    assert (tmp_path / "MANIFEST.sha256").exists()
    assert verify_check(tmp_path)

    # Test main CLI generate
    assert main(["--out", str(tmp_path)]) == 0

    # Test main CLI check success
    assert main(["--out", str(tmp_path), "--check"]) == 0

    # Test missing file in check
    (tmp_path / "summary.json").unlink()
    assert not verify_check(tmp_path)
    assert main(["--out", str(tmp_path), "--check"]) == 1

    # Test hash mismatch in check
    generate_all_evidence(tmp_path)
    (tmp_path / "summary.json").write_text("corrupted\n", encoding="utf-8")
    assert not verify_check(tmp_path)
    assert main(["--out", str(tmp_path), "--check"]) == 1

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation/__init__.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/05-refusal-memory/derivation/__init__.py`
- sha256: `163fa11756575ab14ca632d3ff69ef8b7322e6ca0d266b2ada6722dede94fcc5`
- words: 7

```python
"""Derivation package for Problem 05: Refusal Memory."""

```
