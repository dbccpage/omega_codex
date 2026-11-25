# code bundle for atlas/archive/040_genesis_ongoing/meta/next_ten/03-given-first-change/derivation

Part 1. Unique sources: 4.

## `atlas/archive/040_genesis_ongoing/meta/next_ten/03-given-first-change/derivation/Derivation.lean.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/03-given-first-change/derivation/Derivation.lean`
- sha256: `1e5d42f30a0549ba03930d5b212d7d56f1982e25136302447a1405d71d6031dd`
- words: 1459

```lean
/-!
# Problem 03: Given First Change — Lean 4 Formal Derivation

Seed edit from Ninth seed:
"Given: one change adding a term has been made, and its outcome is the beginning.
Nothing else is given."

In the ninth derivation, the beginning was `empty` (0 terms, 0 assertions).
The first change from `empty` can only add a term.
In Problem 03, that first change has already occurred.
The beginning state `root03` has exactly 1 term and 0 assertions.

Formalized here:
1. `DState`: two-relation directed multigraph representation.
2. `root03`: beginning state obtained by adding a term to `empty`.
3. Well-formedness and non-emptiness of `root03`.
4. Step transitions: IDENTIFY, REMOVE (r and s), ADD_TERM, ADD_ASSERTION (r and s).
5. Non-emptiness invariant: every step on a state with n ≥ 1 preserves n ≥ 1.
6. The empty state is never reachable from `root03`.
7. Refutation of the candidate falsifier and resolution of the hypothesis.
-/

set_option linter.unusedVariables false

@[ext]
structure DState where
  n : Nat
  r : Nat → Nat → Nat
  s : Nat → Nat → Nat

namespace DState

/-- Well-formedness: all positive multiplicity assertions reference indices < n. -/
def WF (st : DState) : Prop :=
  ∀ x y, (st.r x y > 0 ∨ st.s x y > 0) → x < st.n ∧ y < st.n

/-- The empty state with 0 terms and 0 assertions. -/
def empty : DState :=
  ⟨0, fun _ _ => 0, fun _ _ => 0⟩

theorem empty_wf : empty.WF := by
  intro x y h
  rcases h with hr | hs <;> contradiction

/-- Adding a term to a state increases term count by 1 and extends grids with 0. -/
def addTerm (st : DState) : DState :=
  ⟨st.n + 1,
   fun x y => if x < st.n ∧ y < st.n then st.r x y else 0,
   fun x y => if x < st.n ∧ y < st.n then st.s x y else 0⟩

/-- The beginning state of Problem 03: the outcome of adding a term to empty. -/
def root03 : DState := addTerm empty

theorem root03_n : root03.n = 1 := rfl

theorem root03_r (x y : Nat) : root03.r x y = 0 := by
  dsimp [root03, addTerm, empty]

theorem root03_s (x y : Nat) : root03.s x y = 0 := by
  dsimp [root03, addTerm, empty]

/-- The beginning state has at least one term. -/
theorem root03_nonempty : root03.n > 0 := by
  dsimp [root03_n]
  omega

/-- The beginning state is well-formed. -/
theorem root03_wf : root03.WF := by
  intro x y h
  rw [root03_r x y, root03_s x y] at h
  rcases h with hr | hs <;> contradiction

/-! ## Step Operations -/

def addAssertionR (st : DState) (x y : Nat) : DState :=
  ⟨st.n, fun u v => if u = x ∧ v = y then st.r u v + 1 else st.r u v, st.s⟩

def addAssertionS (st : DState) (x y : Nat) : DState :=
  ⟨st.n, st.r, fun u v => if u = x ∧ v = y then st.s u v + 1 else st.s u v⟩

def removeAssertionR (st : DState) (x y : Nat) : DState :=
  ⟨st.n, fun u v => if u = x ∧ v = y then st.r u v - 1 else st.r u v, st.s⟩

def removeAssertionS (st : DState) (x y : Nat) : DState :=
  ⟨st.n, st.r, fun u v => if u = x ∧ v = y then st.s u v - 1 else st.s u v⟩

def mergedIndex (x y t : Nat) : Nat :=
  if t = y then (if x < y then x else x - 1)
  else if t < y then t else t - 1

/-- Identification sums every source assertion into its renamed pair. -/
def mergedMultiplicity (n : Nat) (M : Nat → Nat → Nat) (x y u v : Nat) : Nat :=
  (List.range n).foldl (fun acc a =>
    acc + (List.range n).foldl (fun inner b =>
      if mergedIndex x y a = u ∧ mergedIndex x y b = v
      then inner + M a b else inner) 0) 0

def identifyTerms (st : DState) (x y : Nat) : DState :=
  ⟨st.n - 1,
   mergedMultiplicity st.n st.r x y,
   mergedMultiplicity st.n st.s x y⟩

/-! ## Step Relation -/

inductive Step : DState → DState → Prop
  | addTerm (st : DState) : Step st (addTerm st)
  | addR (st : DState) (x y : Nat) (hx : x < st.n) (hy : y < st.n) :
      Step st (addAssertionR st x y)
  | addS (st : DState) (x y : Nat) (hx : x < st.n) (hy : y < st.n) :
      Step st (addAssertionS st x y)
  | removeR (st : DState) (x y : Nat) (hpos : st.r x y > 0) :
      Step st (removeAssertionR st x y)
  | removeS (st : DState) (x y : Nat) (hpos : st.s x y > 0) :
      Step st (removeAssertionS st x y)
  | identify (st : DState) (x y : Nat) (hx : x < st.n) (hy : y < st.n) (hne : x ≠ y) :
      Step st (identifyTerms st x y)

/-- The outcome of one change adding a term to empty is root03. -/
theorem root03_is_add_term_outcome : Step empty root03 :=
  Step.addTerm empty

/-! ## Non-Emptiness Preservation Invariant -/

/-- Every single step on a state with at least one term yields a state with at least one term. -/
theorem step_nonempty {st u : DState} (h : Step st u) (hne : st.n > 0) : u.n > 0 := by
  cases h with
  | addTerm =>
    dsimp [addTerm]
    omega
  | addR x y hx hy =>
    dsimp [addAssertionR]
    exact hne
  | addS x y hx hy =>
    dsimp [addAssertionS]
    exact hne
  | removeR x y hpos =>
    dsimp [removeAssertionR]
    exact hne
  | removeS x y hpos =>
    dsimp [removeAssertionS]
    exact hne
  | identify x y hx hy hne_xy =>
    dsimp [identifyTerms]
    have : st.n ≥ 2 := by omega
    omega

/-! ## Multi-Step Reachability -/

inductive Reach : DState → DState → Nat → Prop
  | refl (st : DState) : Reach st st 0
  | step {st u v : DState} {k : Nat} (h1 : Step st u) (h2 : Reach u v k) : Reach st v (k + 1)

/-- Any sequence of steps from a nonempty state reaches only nonempty states. -/
theorem reach_nonempty {st u : DState} {k : Nat} (h : Reach st u k) (hne : st.n > 0) : u.n > 0 := by
  induction h with
  | refl s => exact hne
  | step h1 h2 ih =>
    have hu_ne : _ > 0 := step_nonempty h1 hne
    exact ih hu_ne

/-! ## Unreachability of the Empty State -/

/-- The empty state is never reachable from root03 in k steps. -/
theorem empty_not_reachable_from_root03 (k : Nat) : ¬ Reach root03 empty k := by
  intro h
  have h_ne := reach_nonempty h root03_nonempty
  dsimp [empty] at h_ne
  contradiction

/-- The empty state is not a result in Problem 03. -/
theorem empty_not_result03 : ¬ ∃ k, Reach root03 empty k := by
  rintro ⟨k, h⟩
  exact empty_not_reachable_from_root03 k h

/-! ## Counting Assertions and Size -/

def sumRow (m : Nat) (f : Nat → Nat) : Nat :=
  match m with
  | 0 => 0
  | k + 1 => sumRow k f + f k

def sumGrid (r c : Nat) (M : Nat → Nat → Nat) : Nat :=
  match r with
  | 0 => 0
  | k + 1 => sumGrid k c M + sumRow c (M k)

def totalAssertions (st : DState) : Nat :=
  sumGrid st.n st.n st.r + sumGrid st.n st.n st.s

def size (st : DState) : Nat :=
  st.n + totalAssertions st

theorem root03_total : totalAssertions root03 = 0 := by
  dsimp [totalAssertions, root03, addTerm, empty, sumGrid, sumRow]

theorem root03_size : size root03 = 1 := by
  dsimp [size, root03_n]
  rw [root03_total]

/-! ## Falsifier Refutation and Hypothesis Resolution -/

/-- The candidate falsifier "The empty result and one-term result have the ninth's
    rounds after aligning beginnings" is refuted because the empty state is unreachable
    at any round from root03. -/
theorem falsifier_refuted :
    ¬ ∃ k, Reach root03 empty k :=
  empty_not_result03

/-- Candidate hypothesis "A given change shifts reachability and cost without a given assertion":
    root03 has 0 given assertions, yet the empty state is strictly excluded from results. -/
theorem hypothesis_supported_empty_excluded :
    totalAssertions root03 = 0 ∧ ¬ ∃ k, Reach root03 empty k :=
  ⟨root03_total, empty_not_result03⟩

end DState

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/03-given-first-change/derivation/evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/03-given-first-change/derivation/evidence.py`
- sha256: `2e593ee5e4f3b7af1bdb7ce7d99bb8734e311daaf1b52e0f629edd4613f5008c`
- words: 583

```python
"""Deterministic evidence generator for Problem 03: given first change adding a term.

Generates evidence artifacts into an `evidence/` subdirectory:
1. `exploration_summary.json`: BFS exploration totals and independent orbit census verification.
2. `comparison_with_ninth.json`: Comparison with Ninth parent derivation.
3. `census_counts.csv`: Independent orbit counts by terms and assertions within bound.
4. `reachable_states_sample.csv`: Catalog of explored states showing cost shift of -1.
5. `MANIFEST.sha256`: Cryptographic checksums of generated evidence files.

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

# Ensure derivation directory is on sys.path
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:  # pragma: no cover
    sys.path.insert(0, str(HERE))

from model import (  # noqa: E402
    GIVEN_ASSERTIONS,
    GIVEN_SIZE,
    GIVEN_TERMS,
    compare_with_ninth,
    cost,
    cost_ninth,
    cost_shift,
    counts_within,
    explore,
    order,
    verify_exploration_completeness,
)

EVIDENCE_FILES = (
    "exploration_summary.json",
    "comparison_with_ninth.json",
    "census_counts.csv",
    "reachable_states_sample.csv",
)


def compute_sha256(path: Path) -> str:
    """Compute hex SHA-256 digest of a file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_evidence(out_dir: Path) -> list[Path]:
    """Generate all evidence files into out_dir and return their paths."""
    out_dir.mkdir(parents=True, exist_ok=True)
    bound = 3
    rounds = 4

    expl = explore(bound=bound, rounds=rounds, keep_log=True)
    completeness = verify_exploration_completeness(expl)
    comp = compare_with_ninth(bound=bound, rounds=rounds)
    expected_census = counts_within(bound=bound, rounds=rounds)

    written: list[Path] = []

    # 1. exploration_summary.json
    summary_data = {
        "given_terms": GIVEN_TERMS,
        "given_assertions": GIVEN_ASSERTIONS,
        "given_size": GIVEN_SIZE,
        "bound_terms": bound,
        "rounds": rounds,
        "total_results_explored": len(expl.depth),
        "total_results_expected": completeness["total_expected"],
        "census_complete": completeness["complete"],
        "empty_explored": completeness["empty_explored"],
        "new_per_round": expl.new_per_round,
        "attempts_per_round": expl.attempts_per_round,
        "xrx_per_round": expl.xrx_per_round,
        "xsx_per_round": expl.xsx_per_round,
        "frontier_exits_count": len(expl.frontier),
        "disagreements": completeness["disagreements"],
    }
    p_summary = out_dir / "exploration_summary.json"
    p_summary.write_text(json.dumps(summary_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_summary)

    # 2. comparison_with_ninth.json
    comp_data = {
        "root_03_n": comp.root_03.n,
        "root_03_m": comp.root_03.m,
        "root_ninth_n": comp.root_ninth.n,
        "root_ninth_m": comp.root_ninth.m,
        "empty_reachable_in_03": comp.empty_reachable_in_03,
        "empty_reachable_in_ninth": comp.empty_reachable_in_ninth,
        "round_03_of_one_term": comp.round_03_of_one_term,
        "round_ninth_of_one_term": comp.round_ninth_of_one_term,
        "round_03_new_per_round": comp.round_03_new_per_round,
        "round_ninth_new_per_round": comp.round_ninth_new_per_round,
        "cost_shifts": comp.cost_shifts,
        "falsifier_holds": comp.falsifier_holds,
        "hypothesis_supported": comp.hypothesis_supported,
    }
    p_comp = out_dir / "comparison_with_ninth.json"
    p_comp.write_text(json.dumps(comp_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    written.append(p_comp)

    # 3. census_counts.csv
    p_census = out_dir / "census_counts.csv"
    with open(p_census, "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["terms", "assertions", "expected_orbit_count"])
        for k in sorted(expected_census.keys(), key=lambda x: tuple(map(int, x.split("/")))):
            n_str, t_str = k.split("/")
            writer.writerow([int(n_str), int(t_str), expected_census[k]])
    written.append(p_census)

    # 4. reachable_states_sample.csv
    p_sample = out_dir / "reachable_states_sample.csv"
    with open(p_sample, "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow([
            "index",
            "round_03",
            "terms",
            "r_mults",
            "s_mults",
            "size",
            "cost_03",
            "cost_ninth",
            "cost_shift",
            "r_tuple",
            "s_tuple",
        ])
        for idx, s in enumerate(sorted(expl.depth.keys(), key=order)[:50]):
            r_sum = sum(s.r)
            s_sum = sum(s.s)
            writer.writerow([
                idx,
                expl.depth[s],
                s.n,
                r_sum,
                s_sum,
                s.size,
                cost(s),
                cost_ninth(s),
                cost_shift(s),
                " ".join(map(str, s.r)),
                " ".join(map(str, s.s)),
            ])
    written.append(p_sample)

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

## `atlas/archive/040_genesis_ongoing/meta/next_ten/03-given-first-change/derivation/model.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/03-given-first-change/derivation/model.py`
- sha256: `c474733877f0b0fc2ac5f5e36c92e2cdec8f78459be19bbad313a08bfba94258`
- words: 1398

```python
"""Typed Python model for Problem 03: given first change adding a term.

Seed:
    "Given: one change adding a term has been made, and its outcome is the
    beginning. Nothing else is given."

Under the parent derivation (ninth), the initial state is empty (0 terms, 0 assertions).
The only legal change from the empty state is adding a term.
In this derivation, that first change has already occurred before round zero.
The beginning state has exactly 1 term and 0 assertions.
"""

from __future__ import annotations

import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Any

# Ensure repository code/ is accessible for imports
_REPO_ROOT = Path(__file__).resolve().parents[4]
_CODE_DIR = _REPO_ROOT / "code"
if str(_CODE_DIR) not in sys.path:  # pragma: no cover
    sys.path.insert(0, str(_CODE_DIR))

from eighth.changes import Change, Kind, changes, is_change, makes_some_loop, perform
from ninth.changes import attempt_counts as ninth_attempt_counts
from ninth.changes import is_addition
from ninth.explore import Attempt, Exit, Exploration, count_shortest_sequences, order, performed, sequences_exact
from ninth.orbits import count_results, layer_counts as ninth_layer_counts
from ninth.state import DState, canonical, empty, has_term, same, written

__all__ = [
    "GIVEN_ASSERTIONS",
    "GIVEN_SIZE",
    "GIVEN_TERMS",
    "ComparisonResult",
    "added",
    "attempt_counts",
    "beginning",
    "compare_with_ninth",
    "cost",
    "cost_ninth",
    "cost_shift",
    "counts_within",
    "explore",
    "is_beginning",
    "layer_counts",
    "mutual",
    "order",
    "reachable",
    "reachable_from_beginning",
    "verify_exploration_completeness",
]

#: The seed gives 1 term and 0 assertions as the outcome of the given first change.
GIVEN_TERMS: int = 1
GIVEN_ASSERTIONS: int = 0
GIVEN_SIZE: int = 1


def beginning() -> DState:
    """The beginning state: one term, 0 assertions in both relations, no names."""
    return DState(1, (0,), (0,), None)


def is_beginning(state: DState) -> bool:
    """Check if state is isomorphic to the beginning state."""
    return state.names is None and state.n == 1 and state.m == 0


def added(state: DState) -> tuple[int, int]:
    """How many terms and assertions (both relations, with multiplicity) state adds to what is given.

    Given: 1 term and 0 assertions.
    A state with n terms (n >= 1) and m assertions adds (n - 1) terms and m assertions.
    """
    if state.names is not None:
        raise ValueError("a state carries no names")
    if state.n < GIVEN_TERMS:
        raise ValueError("state has fewer terms than given beginning")
    return state.n - GIVEN_TERMS, state.m - GIVEN_ASSERTIONS


def attempt_counts(state: DState) -> tuple[int, int, int, int]:
    """How many changes state has; how many additions; how many make some xrx, some xsx asserted.

    Delegates to ninth's attempt_counts since the four change rules are unchanged.
    """
    return ninth_attempt_counts(state)


def cost(state: DState) -> int | None:
    """Fewest changes from the beginning to state: size(state) - GIVEN_SIZE.

    Returns None if state is unreachable (e.g. empty state with 0 terms).
    """
    if state.names is not None:
        raise ValueError("a state carries no names")
    if not has_term(state):
        # Empty state is never reachable from a state with a term
        return None
    return state.size - GIVEN_SIZE


def cost_ninth(state: DState) -> int:
    """Fewest changes from ninth's empty root to state: its size."""
    if state.names is not None:
        raise ValueError("a state carries no names")
    return state.size


def cost_shift(state: DState) -> int | None:
    """The shift in cost between Problem 03 and Ninth: cost_03(state) - cost_ninth(state).

    For every reachable state (n >= 1), this is exactly -1.
    For the empty state, this is None (unreachable).
    """
    c = cost(state)
    if c is None:
        return None
    return c - cost_ninth(state)


def reachable(s: DState, t: DState) -> bool:
    """Is t reachable from s by changes of the seed?

    Every change on a state with a term preserves having at least one term.
    From a state with a term, t is reachable if and only if t has at least one term.
    """
    if s.names is not None or t.names is not None:
        raise ValueError("a state carries no names")
    return (not has_term(s)) or has_term(t)


def reachable_from_beginning(t: DState) -> bool:
    """Is t reachable from the beginning state? Exactly when t has at least one term."""
    return reachable(beginning(), t)


def mutual(s: DState, t: DState) -> bool:
    """Do s and t reach each other? For states with terms, reachability is mutual."""
    return reachable(s, t) and reachable(t, s)


def explore(
    bound: int = 3,
    rounds: int = 6,
    keep_log: bool = False,
    start: DState | None = None,
) -> Exploration:
    """Explore from start (default: beginning()) for rounds rounds, keeping states with at most bound terms.

    Round r attempts every change on every result first reached in round r - 1.
    """
    if start is None:
        start = beginning()
    if start.names is not None:
        raise ValueError("a state carries no names")
    if start.n > bound:
        raise ValueError("the bound is below the start")
    if bound < 1:
        raise ValueError("the bound admits at least one term")
    if rounds < 0:
        raise ValueError("the number of rounds is not negative")

    root = canonical(start)
    depth = {root: 0}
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
        for state in wave:
            for change in changes(state):
                out = perform(state, change)
                xrx = makes_some_loop(state, change, "r")
                xsx = makes_some_loop(state, change, "s")
                attempts_known += 1
                xrx_known += int(xrx)
                xsx_known += int(xsx)
                if out.n > bound:
                    frontier.append(Exit(state, change))
                    if keep_log:
                        log.append(Attempt(state, change, None, True, xrx, xsx))
                else:
                    can_out = canonical(out)
                    if can_out not in depth:
                        depth[can_out] = r
                        found.append(can_out)
                    if keep_log:
                        log.append(Attempt(state, change, can_out, False, xrx, xsx))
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


def layer_counts(upto: int) -> list[int]:
    """Number of results at each round 0..upto from beginning() without term bound.

    Since size(beginning()) == 1, a result reached in round r has size r + 1.
    All states of size r + 1 have n >= 1, so they are all reachable from beginning().
    Therefore layer_counts(upto)[r] == ninth_layer_counts(upto + 1)[r + 1].
    """
    ninth_layers = ninth_layer_counts(upto + 1)
    return [ninth_layers[r + 1] for r in range(upto + 1)]


def counts_within(bound: int, rounds: int) -> dict[str, int]:
    """Expected results by 'terms/total' within bound terms and rounds rounds from beginning().

    A state with n terms and total t has cost (n + t) - 1.
    It is within rounds rounds if (n + t) - 1 <= rounds, i.e., t <= rounds + 1 - n.
    Here n ranges from 1 to min(bound, rounds + 1). (n=0 is never reached).
    """
    out: dict[str, int] = {}
    for n in range(1, min(bound, rounds + 1) + 1):
        deg = rounds + 1 - n
        counts = count_results(n, deg)
        for t, c in enumerate(counts):
            out[f"{n}/{t}"] = c
    return out


def verify_exploration_completeness(expl: Exploration) -> dict[str, Any]:
    """Verify that exploration from beginning() matches the independent orbit census."""
    actual_counts: Counter[str] = Counter()
    for s in expl.depth:
        actual_counts[f"{s.n}/{s.m}"] += 1

    expected_counts = counts_within(expl.bound, expl.rounds)
    disagreements = {}
    all_keys = set(actual_counts.keys()) | set(expected_counts.keys())
    for k in sorted(all_keys):
        act = actual_counts.get(k, 0)
        exp = expected_counts.get(k, 0)
        if act != exp:
            disagreements[k] = {"actual": act, "expected": exp}

    # Verify no empty state was explored
    empty_explored = any(s.n == 0 for s in expl.depth)

    return {
        "complete": len(disagreements) == 0 and not empty_explored,
        "total_explored": len(expl.depth),
        "total_expected": sum(expected_counts.values()),
        "empty_explored": empty_explored,
        "disagreements": disagreements,
    }


@dataclass(frozen=True)
class ComparisonResult:
    """Comparison between Problem 03 derivation and parent Ninth derivation."""

    root_03: DState
    root_ninth: DState
    empty_reachable_in_03: bool
    empty_reachable_in_ninth: bool
    round_03_of_one_term: int
    round_ninth_of_one_term: int
    round_03_new_per_round: list[int]
    round_ninth_new_per_round: list[int]
    cost_shifts: dict[str, int | None]
    falsifier_holds: bool
    hypothesis_supported: bool


def compare_with_ninth(bound: int = 3, rounds: int = 6) -> ComparisonResult:
    """Compare exploration from beginning() with exploration from Ninth's empty root."""
    from ninth.explore import explore as explore_ninth

    expl_03 = explore(bound=bound, rounds=rounds)
    expl_ninth = explore_ninth(start=empty(), bound=bound, rounds=rounds)

    one_term_state = canonical(beginning())
    empty_state = empty()

    empty_in_03 = empty_state in expl_03.depth
    empty_in_ninth = empty_state in expl_ninth.depth

    round_03_one_term = expl_03.depth[one_term_state]
    round_ninth_one_term = expl_ninth.depth[one_term_state]

    # Cost shifts on sampled states
    sample_shifts: dict[str, int | None] = {}
    sample_shifts["empty"] = cost_shift(empty_state)
    sample_shifts["one_term"] = cost_shift(one_term_state)

    for s in sorted(expl_03.depth.keys(), key=order)[:10]:
        sample_shifts[f"n={s.n},m={s.m}"] = cost_shift(s)

    # Falsifier: "The empty result and one-term result have the ninth's rounds after aligning beginnings."
    # In Ninth: empty is round 0, one-term is round 1.
    # In 03: one-term is round 0, empty is unreachable (not present).
    # If beginnings are aligned (round 0), in Ninth one-term is at round 1, whereas in 03 it is at round 0.
    # Furthermore empty is not in any round.
    falsifier_holds = (empty_in_03 and expl_03.depth.get(empty_state) == 0 and round_03_one_term == 1)

    hypothesis_supported = (not empty_in_03) and (round_03_one_term == 0) and (not falsifier_holds)

    return ComparisonResult(
        root_03=expl_03.start,
        root_ninth=expl_ninth.start,
        empty_reachable_in_03=empty_in_03,
        empty_reachable_in_ninth=empty_in_ninth,
        round_03_of_one_term=round_03_one_term,
        round_ninth_of_one_term=round_ninth_one_term,
        round_03_new_per_round=expl_03.new_per_round,
        round_ninth_new_per_round=expl_ninth.new_per_round,
        cost_shifts=sample_shifts,
        falsifier_holds=falsifier_holds,
        hypothesis_supported=hypothesis_supported,
    )

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/03-given-first-change/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/03-given-first-change/derivation/test_derivation.py`
- sha256: `c0330bbb320857555d9582c10acff3153792355c23d72f2df57ade71456ae2cd`
- words: 1078

```python
"""Unit and property tests for Problem 03 derivation.

Testing:
- New root: beginning() has exactly 1 term and 0 assertions.
- Added terms and assertions relative to beginning.
- Attempt counts on beginning and other states.
- Reachability: empty state is unreachable from beginning; states with >= 1 term are reachable.
- Cost shifts: cost_03(s) = size(s) - 1 = cost_ninth(s) - 1 for reachable states; None for empty.
- Exploration completeness against independent orbit counts.
- Comparison with ninth derivation: hypothesis resolution vs falsifier.
"""

from __future__ import annotations

import sys
from pathlib import Path
import pytest

# Ensure derivation package and repo code are accessible
_DERIV_DIR = Path(__file__).resolve().parent
_REPO_ROOT = Path(__file__).resolve().parents[4]
_CODE_DIR = _REPO_ROOT / "code"

for d in (str(_DERIV_DIR), str(_CODE_DIR)):
    if d not in sys.path:
        sys.path.insert(0, d)

from eighth.changes import Change, Kind
from ninth.state import DState, canonical, empty
import model


def test_beginning_properties() -> None:
    """The given beginning has exactly 1 term and 0 assertions."""
    b = model.beginning()
    assert b.n == 1
    assert b.m == 0
    assert b.r == (0,)
    assert b.s == (0,)
    assert b.names is None
    assert model.is_beginning(b)

    # Empty state is not beginning
    assert not model.is_beginning(empty())

    # State with assertions is not beginning
    with_assert = DState(1, (1,), (0,), None)
    assert not model.is_beginning(with_assert)


def test_added_metrics() -> None:
    """A result records how many terms and assertions it adds to what is given."""
    b = model.beginning()
    assert model.added(b) == (0, 0)

    # 2 terms, 1 assertion in r, 2 assertions in s
    s2 = DState(2, (1, 0, 0, 0), (0, 1, 1, 0), None)
    assert model.added(s2) == (1, 3)

    # Error conditions
    named = DState(1, (0,), (0,), (0, 0))
    with pytest.raises(ValueError, match="a state carries no names"):
        model.added(named)

    empty_st = empty()
    with pytest.raises(ValueError, match="state has fewer terms than given beginning"):
        model.added(empty_st)


def test_attempt_counts() -> None:
    """Attempt counts match eighth/ninth rules."""
    b = model.beginning()
    total, additions, xrx, xsx = model.attempt_counts(b)
    # n=1, m=0: C(1,2)=0 identifications, 0 removals, 1 + 2(1)^2 = 3 additions
    assert total == 3
    assert additions == 3
    assert xrx == 1  # adding ara makes xrx loop
    assert xsx == 1  # adding asa makes xsx loop


def test_reachability() -> None:
    """Reachability is governed by having a term."""
    b = model.beginning()
    emp = empty()
    s2 = DState(2, (0, 0, 0, 0), (0, 0, 0, 0), None)

    # From beginning, empty is not reachable
    assert not model.reachable(b, emp)
    assert not model.reachable_from_beginning(emp)

    # From beginning, states with terms are reachable
    assert model.reachable(b, b)
    assert model.reachable_from_beginning(b)
    assert model.reachable(b, s2)
    assert model.reachable_from_beginning(s2)

    # Mutual reachability among states with terms
    assert model.mutual(b, s2)
    assert model.mutual(s2, b)

    # From empty state, everything is reachable
    assert model.reachable(emp, emp)
    assert model.reachable(emp, b)
    assert not model.mutual(emp, b)

    # Names error
    named = DState(1, (0,), (0,), (0, 0))
    with pytest.raises(ValueError, match="a state carries no names"):
        model.reachable(named, b)
    with pytest.raises(ValueError, match="a state carries no names"):
        model.reachable(b, named)


def test_cost_and_cost_shift() -> None:
    """Cost is size - 1 for states with terms, None for empty."""
    b = model.beginning()
    emp = empty()
    assert model.cost(b) == 0
    assert model.cost_ninth(b) == 1
    assert model.cost_shift(b) == -1

    assert model.cost(emp) is None
    assert model.cost_ninth(emp) == 0
    assert model.cost_shift(emp) is None

    # State with 2 terms, 3 assertions: size = 5
    s2 = DState(2, (1, 0, 0, 0), (0, 1, 1, 0), None)
    assert model.cost(s2) == 4
    assert model.cost_ninth(s2) == 5
    assert model.cost_shift(s2) == -1

    # Error handling for names
    named = DState(1, (0,), (0,), (0, 0))
    with pytest.raises(ValueError, match="a state carries no names"):
        model.cost(named)
    with pytest.raises(ValueError, match="a state carries no names"):
        model.cost_ninth(named)


def test_explore_validation() -> None:
    """explore validates its arguments correctly."""
    named = DState(1, (0,), (0,), (0, 0))
    with pytest.raises(ValueError, match="a state carries no names"):
        model.explore(start=named)

    b = model.beginning()
    with pytest.raises(ValueError, match="the bound is below the start"):
        model.explore(bound=0, start=b)

    with pytest.raises(ValueError, match="the bound admits at least one term"):
        model.explore(bound=0, start=empty())

    with pytest.raises(ValueError, match="the number of rounds is not negative"):
        model.explore(rounds=-1)


def test_exploration_results_and_completeness() -> None:
    """Exploration from beginning matches orbit census."""
    expl = model.explore(bound=3, rounds=4, keep_log=True)
    assert expl.start == canonical(model.beginning())
    assert expl.new_per_round[0] == 1  # beginning at round 0
    assert expl.new_per_round[1] == 3  # size 2 states: 1 term with 1 r-loop, 1 term with 1 s-loop, 2 terms 0 assert

    # Verify log was populated
    assert len(expl.log) > 0
    # Verify frontier exits were recorded
    assert len(expl.frontier) > 0

    # Completeness verification
    result = model.verify_exploration_completeness(expl)
    assert result["complete"] is True
    assert result["empty_explored"] is False
    assert result["disagreements"] == {}
    assert result["total_explored"] == result["total_expected"]


def test_verify_exploration_completeness_mismatch() -> None:
    """verify_exploration_completeness detects synthetic corruption."""
    expl = model.explore(bound=2, rounds=2)
    # Artificially inject empty state
    expl.depth[empty()] = 99
    res = model.verify_exploration_completeness(expl)
    assert res["complete"] is False
    assert res["empty_explored"] is True
    assert "0/0" in res["disagreements"]


def test_layer_counts() -> None:
    """layer_counts matches shifted ninth layer counts."""
    layers = model.layer_counts(upto=5)
    # Ninth layer counts from k=1 are: 1, 3, 8, 29, 104, 420
    assert layers[0] == 1
    assert layers[1] == 3
    assert layers[2] == 8
    assert layers[3] == 29
    assert layers[4] == 104
    assert layers[5] == 420


def test_counts_within() -> None:
    """counts_within generates expected terms/total keys."""
    cw = model.counts_within(bound=2, rounds=2)
    # Bound 2, rounds 2: sizes up to rounds + 1 = 3
    # n=1: t <= 2 -> 1/0, 1/1, 1/2
    # n=2: t <= 1 -> 2/0, 2/1
    # n=0 should not be present
    assert "0/0" not in cw
    assert "1/0" in cw
    assert "1/1" in cw
    assert "1/2" in cw
    assert "2/0" in cw
    assert "2/1" in cw


def test_compare_with_ninth() -> None:
    """Comparison with ninth derivation confirms hypothesis and falsifies the falsifier."""
    comp = model.compare_with_ninth(bound=3, rounds=4)
    assert comp.empty_reachable_in_03 is False
    assert comp.empty_reachable_in_ninth is True
    assert comp.round_03_of_one_term == 0
    assert comp.round_ninth_of_one_term == 1
    assert comp.falsifier_holds is False
    assert comp.hypothesis_supported is True
    assert comp.cost_shifts["empty"] is None
    assert comp.cost_shifts["one_term"] == -1


def test_evidence_workflow(tmp_path: Path) -> None:
    """Test evidence generation and verification, including fault injection."""
    import evidence

    # Generate evidence
    out_dir = tmp_path / "evidence"
    files = evidence.write_evidence(out_dir)
    assert len(files) == 5
    assert (out_dir / "MANIFEST.sha256").exists()

    # Verify normal pass
    ok, msg = evidence.verify_evidence(out_dir)
    assert ok is True
    assert "Byte-identical" in msg

    # Verify missing manifest
    no_manifest_dir = tmp_path / "empty_dir"
    no_manifest_dir.mkdir()
    ok_no_man, msg_no_man = evidence.verify_evidence(no_manifest_dir)
    assert ok_no_man is False
    assert "Manifest missing" in msg_no_man

    # Verify missing expected file
    (out_dir / "exploration_summary.json").unlink()
    ok_missing, msg_missing = evidence.verify_evidence(out_dir)
    assert ok_missing is False
    assert "missing in" in msg_missing

    # Verify corrupted content
    (out_dir / "exploration_summary.json").write_text("corrupted", encoding="utf-8")
    ok_corrupt, msg_corrupt = evidence.verify_evidence(out_dir)
    assert ok_corrupt is False
    assert "Byte mismatch" in msg_corrupt

    # Test main CLI entrypoints
    cli_out = tmp_path / "cli_evidence"
    res_gen = evidence.main(["--out", str(cli_out)])
    assert res_gen == 0

    res_check = evidence.main(["--out", str(cli_out), "--check"])
    assert res_check == 0

```
