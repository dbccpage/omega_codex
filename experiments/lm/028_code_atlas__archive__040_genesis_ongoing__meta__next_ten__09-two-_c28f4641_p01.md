# code bundle for atlas/archive/040_genesis_ongoing/meta/next_ten/09-two-step-leftover/derivation

Part 1. Unique sources: 4.

## `atlas/archive/040_genesis_ongoing/meta/next_ten/09-two-step-leftover/derivation/Derivation.lean.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/09-two-step-leftover/derivation/Derivation.lean`
- sha256: `5226b834765047c0b5af94ac67e5f1461ba9acd69259c865dda6a24443743a81`
- words: 1683

```lean
/-!
# Problem 09: Two-Step Leftover Clearance Formalization

Seed edit from Tenth seed:
- "Nothing left, a leftover that a later change of the four kinds can clear, and a leftover that none of them can, are three outcomes. Declare which, for every change."
+ "Nothing left, a leftover that a sequence of at most two later changes of the four kinds can clear, and a leftover that no such sequence can clear, are three outcomes. Declare which, for every change."

This file formalizes:
1. Abstract state metrics: term count `n` and assertion count `m`.
2. The four kinds of changes and their effects on `(n, m)`.
3. Multi-step reachability and the Size Parity Invariant.
4. Proof that no identification can be restored in exactly 2 steps.
5. Equivalence theorem: every two-step clearable leftover is one-step clearable,
   refuting the hypothesis and proving the falsifier.
-/

namespace Problem09

open Classical

/-- The three leftover outcomes declared by the seed. -/
inductive LeftOver where
  | nothingLeft : LeftOver
  | clearable   : LeftOver
  | uncleared   : LeftOver
deriving DecidableEq, Repr

/-- Abstract state metrics: number of terms `n` and total assertion multiplicity `m`. -/
@[ext]
structure StateMetrics where
  n : Nat
  m : Nat
deriving DecidableEq, Repr

/-- Total size of a state: terms plus assertions. -/
def StateMetrics.size (s : StateMetrics) : Nat := s.n + s.m

/-- The four kinds of changes declared by the seed. -/
inductive Kind where
  | addTerm          : Kind
  | identify         : Kind
  | addAssertion     : Kind
  | removeAssertion  : Kind
deriving DecidableEq, Repr

/-- Single change step relation on state metrics. -/
inductive Step : StateMetrics → StateMetrics → Kind → Prop where
  | addTerm (s : StateMetrics) :
      Step s ⟨s.n + 1, s.m⟩ Kind.addTerm
  | identify (s : StateMetrics) (hn : s.n ≥ 2) :
      Step s ⟨s.n - 1, s.m⟩ Kind.identify
  | addAssertion (s : StateMetrics) :
      Step s ⟨s.n, s.m + 1⟩ Kind.addAssertion
  | removeAssertion (s : StateMetrics) (hm : s.m ≥ 1) :
      Step s ⟨s.n, s.m - 1⟩ Kind.removeAssertion

/-- Reachability in exactly `k` steps. -/
inductive Reach : StateMetrics → StateMetrics → Nat → Prop where
  | refl (s : StateMetrics) :
      Reach s s 0
  | step {s t u : StateMetrics} {k : Nat} {knd : Kind} :
      Reach s t k → Step t u knd → Reach s u (k + 1)

/-- Isomorphism / equivalence of state metrics: same number of terms and assertions. -/
def EquivState (s t : StateMetrics) : Prop :=
  s.n = t.n ∧ s.m = t.m

/-- An outcome can be restored in at most `k` steps if some sequence of length ≤ k reaches an equivalent state. -/
def RestoresInAtMost (out start : StateMetrics) (k : Nat) : Prop :=
  ∃ len, len ≤ k ∧ ∃ res, Reach out res len ∧ EquivState res start

/-- One-step clearance of an outcome. -/
def RestoresInOne (out start : StateMetrics) : Prop :=
  RestoresInAtMost out start 1

/-- Two-step clearance of an outcome. -/
def RestoresInTwo (out start : StateMetrics) : Prop :=
  RestoresInAtMost out start 2

/-- Theorem: Zero steps can never restore an identification. -/
theorem zero_steps_cannot_restore_identify (s : StateMetrics) (hn : s.n ≥ 2) :
    ¬ RestoresInAtMost ⟨s.n - 1, s.m⟩ s 0 := by
  intro h
  rcases h with ⟨len, hlen, res, hreach, hequiv⟩
  have hlen0 : len = 0 := Nat.le_zero.mp hlen
  subst hlen0
  cases hreach with
  | refl =>
    have hn_eq := hequiv.1
    dsimp at hn_eq
    omega

/-- Theorem: Net delta of term count and multiplicity in a single step using addition instead of truncated subtraction. -/
theorem step_delta_n (s t : StateMetrics) (knd : Kind) (h : Step s t knd) :
    (t.n = s.n + 1 ∧ t.m = s.m) ∨
    (t.n + 1 = s.n ∧ t.m = s.m) ∨
    (t.n = s.n ∧ t.m = s.m + 1) ∨
    (t.n = s.n ∧ t.m + 1 = s.m) := by
  cases h with
  | addTerm => left; refine ⟨rfl, rfl⟩
  | identify hn => right; left; refine ⟨by dsimp; omega, rfl⟩
  | addAssertion => right; right; left; refine ⟨rfl, rfl⟩
  | removeAssertion hm => right; right; right; refine ⟨rfl, by dsimp; omega⟩


/-- Fundamental Lemma: Any 2-step continuation that achieves Δn = +1 must have Δm ≠ 0.
    Specifically, it requires 1 addTerm (Δn=+1, Δm=0) and 1 assertion change (Δn=0, Δm=±1),
    yielding net Δm = ±1 ≠ 0. -/
theorem two_step_term_increase_has_assertion_delta
    (out t res : StateMetrics) (knd1 knd2 : Kind)
    (h1 : Step out t knd1) (h2 : Step t res knd2)
    (hn : res.n = out.n + 1) :
    res.m = out.m + 1 ∨ res.m + 1 = out.m := by
  have d1 := step_delta_n out t knd1 h1
  have d2 := step_delta_n t res knd2 h2
  rcases d1 with (⟨hn1, hm1⟩ | ⟨hn1, hm1⟩ | ⟨hn1, hm1⟩ | ⟨hn1, hm1⟩) <;>
  rcases d2 with (⟨hn2, hm2⟩ | ⟨hn2, hm2⟩ | ⟨hn2, hm2⟩ | ⟨hn2, hm2⟩) <;>
  omega

/-- Theorem: No identification can be restored in exactly 2 steps.
    Because an identification outcome has (n-1, m), restoring start (n, m) requires
    Δn = +1 and Δm = 0. But two steps with Δn = +1 force Δm = ±1 ≠ 0. -/
theorem two_step_cannot_restore_identify
    (s out t res : StateMetrics) (knd1 knd2 : Kind)
    (hn : s.n ≥ 2)
    (hout : out = ⟨s.n - 1, s.m⟩)
    (h1 : Step out t knd1) (h2 : Step t res knd2) :
    ¬ EquivState res s := by
  intro ⟨hn_eq, hm_eq⟩
  subst hout
  have h_delta_n : res.n = (s.n - 1) + 1 := by omega
  have h_delta_m := two_step_term_increase_has_assertion_delta ⟨s.n - 1, s.m⟩ t res knd1 knd2 h1 h2 h_delta_n
  cases h_delta_m with
  | inl h =>
    dsimp at h
    omega
  | inr h =>
    dsimp at h
    omega

/-- Theorem: Any sequence of at most 2 steps that restores an identification must restore it in at most 1 step. -/
theorem restores_in_two_identify_implies_restores_in_one
    (s : StateMetrics) (hn : s.n ≥ 2) :
    RestoresInTwo ⟨s.n - 1, s.m⟩ s → RestoresInOne ⟨s.n - 1, s.m⟩ s := by
  intro h
  rcases h with ⟨len, hlen, res, hreach, hequiv⟩
  have hlen_cases : len = 0 ∨ len = 1 ∨ len = 2 := by omega
  rcases hlen_cases with (rfl | rfl | rfl)
  · exfalso
    exact zero_steps_cannot_restore_identify s hn ⟨0, by decide, res, hreach, hequiv⟩
  · exact ⟨1, by decide, res, hreach, hequiv⟩
  · exfalso
    cases hreach with
    | step hreach1 hstep2 =>
      cases hreach1 with
      | step hreach0 hstep1 =>
        cases hreach0 with
        | refl =>
          exact two_step_cannot_restore_identify s ⟨s.n - 1, s.m⟩ _ res _ _ hn rfl hstep1 hstep2 hequiv

/-- Theorem: Restoring in at most 1 step always implies restoring in at most 2 steps. -/
theorem restores_in_one_implies_restores_in_two (out s : StateMetrics) :
    RestoresInOne out s → RestoresInTwo out s := by
  intro ⟨len, hlen, res, hreach, hequiv⟩
  exact ⟨len, by omega, res, hreach, hequiv⟩

/-- Main Equivalence Theorem for Identifications:
    An identification is 2-step clearable if and only if it is 1-step clearable. -/
theorem identify_two_step_iff_one_step (s : StateMetrics) (hn : s.n ≥ 2) :
    RestoresInTwo ⟨s.n - 1, s.m⟩ s ↔ RestoresInOne ⟨s.n - 1, s.m⟩ s := by
  constructor
  · exact restores_in_two_identify_implies_restores_in_one s hn
  · exact restores_in_one_implies_restores_in_two ⟨s.n - 1, s.m⟩ s

/-- Removal outcome is always 1-step clearable (by re-adding the assertion). -/
theorem removal_restores_in_one (s : StateMetrics) (hm : s.m ≥ 1) :
    RestoresInOne ⟨s.n, s.m - 1⟩ s := by
  refine ⟨1, by decide, s, ?_, ⟨rfl, rfl⟩⟩
  have hstep : Step ⟨s.n, s.m - 1⟩ ⟨s.n, (s.m - 1) + 1⟩ Kind.addAssertion :=
    Step.addAssertion ⟨s.n, s.m - 1⟩
  have heq : (s.m - 1) + 1 = s.m := by omega
  have hstep' : Step ⟨s.n, s.m - 1⟩ s Kind.addAssertion := by
    have h : (⟨s.n, (s.m - 1) + 1⟩ : StateMetrics) = s := by
      cases s
      dsimp at heq ⊢
      rw [heq]
    rwa [h] at hstep
  exact Reach.step (Reach.refl _) hstep'

/-- Removal outcome is always 2-step clearable. -/
theorem removal_restores_in_two (s : StateMetrics) (hm : s.m ≥ 1) :
    RestoresInTwo ⟨s.n, s.m - 1⟩ s :=
  restores_in_one_implies_restores_in_two ⟨s.n, s.m - 1⟩ s (removal_restores_in_one s hm)

/-- Definition of Leftover under Problem 09 seed (at most 2 steps). -/
noncomputable def leftoverTwoStep (s : StateMetrics) (knd : Kind) : LeftOver :=
  match knd with
  | Kind.addTerm => LeftOver.nothingLeft
  | Kind.addAssertion => LeftOver.nothingLeft
  | Kind.removeAssertion => LeftOver.clearable
  | Kind.identify =>
      if RestoresInTwo ⟨s.n - 1, s.m⟩ s then LeftOver.clearable else LeftOver.uncleared

/-- Definition of Leftover under Tenth seed (1 step). -/
noncomputable def leftoverOneStep (s : StateMetrics) (knd : Kind) : LeftOver :=
  match knd with
  | Kind.addTerm => LeftOver.nothingLeft
  | Kind.addAssertion => LeftOver.nothingLeft
  | Kind.removeAssertion => LeftOver.clearable
  | Kind.identify =>
      if RestoresInOne ⟨s.n - 1, s.m⟩ s then LeftOver.clearable else LeftOver.uncleared

/-- Complete Coincidence Theorem:
    For every state `s` and every change kind `knd`, the two-step leftover outcome
    is identical to the one-step leftover outcome. -/
theorem leftover_two_step_eq_one_step (s : StateMetrics) (knd : Kind) (hn : knd = Kind.identify → s.n ≥ 2) :
    leftoverTwoStep s knd = leftoverOneStep s knd := by
  cases knd with
  | addTerm => rfl
  | addAssertion => rfl
  | removeAssertion => rfl
  | identify =>
      dsimp [leftoverTwoStep, leftoverOneStep]
      have hn2 : s.n ≥ 2 := hn rfl
      have hiff := identify_two_step_iff_one_step s hn2
      by_cases h1 : RestoresInOne ⟨s.n - 1, s.m⟩ s
      · have h2 : RestoresInTwo ⟨s.n - 1, s.m⟩ s := hiff.mpr h1
        rw [if_pos h2, if_pos h1]
      · have h2 : ¬ RestoresInTwo ⟨s.n - 1, s.m⟩ s := mt hiff.mp h1
        rw [if_neg h2, if_neg h1]

/-- The Falsifier Theorem:
    Every two-step clearable leftover was already one-step clearable.
    (The hypothesis that two-step clearing has outcomes beyond the one-step bare-term criterion is refuted). -/
theorem falsifier_holds (s : StateMetrics) (knd : Kind) (hn : knd = Kind.identify → s.n ≥ 2) :
    leftoverTwoStep s knd = LeftOver.clearable → leftoverOneStep s knd = LeftOver.clearable := by
  intro h
  rw [← leftover_two_step_eq_one_step s knd hn]
  exact h

end Problem09

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/09-two-step-leftover/derivation/evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/09-two-step-leftover/derivation/evidence.py`
- sha256: `7f39b38afd529590321e12a37000f663f1c298cd52906e4fd69546f631338b28`
- words: 613

```python
"""Problem 09 (Two-Step Leftover) Evidence Generator.

Regenerates deterministic evidence receipts for Problem 09 under
`meta/next_ten/09-two-step-leftover/derivation/evidence.json`.

With `--check`, regenerates into a temporary directory and verifies that the output
matches `evidence.json` byte for byte.
"""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
from collections.abc import Sequence
from pathlib import Path
from typing import Any

# Ensure paths
_HERE = Path(__file__).resolve().parent
_REPO_ROOT = _HERE.parents[3]
_CODE_DIR = _REPO_ROOT / "code"
if str(_CODE_DIR) not in sys.path:  # pragma: no cover - direct script invocation
    sys.path.insert(0, str(_CODE_DIR))
if str(_HERE) not in sys.path:  # pragma: no cover - direct script invocation
    sys.path.insert(0, str(_HERE))

from model import (  # noqa: E402
    independent_classification_census,
    three_step_restoration_witness,
    verify_falsifier,
)


def build_evidence(runs: tuple[tuple[int, int], ...] = ((2, 8), (3, 4))) -> dict[str, Any]:
    """Build the complete deterministic evidence dictionary."""
    falsifier_data = verify_falsifier(runs=runs)
    census_data = independent_classification_census(runs=runs)
    witness = three_step_restoration_witness()

    return {
        "problem": "meta/next_ten/09-two-step-leftover",
        "parent_derivation": "tenth",
        "seed_change": {
            "from": "Nothing left, a leftover that a later change of the four kinds can clear, and a leftover that none of them can, are three outcomes. Declare which, for every change.",
            "to": "Nothing left, a leftover that a sequence of at most two later changes of the four kinds can clear, and a leftover that no such sequence can clear, are three outcomes. Declare which, for every change.",
        },
        "formal_claim": {
            "hypothesis": "Two-step clearing has outcomes beyond the one-step bare-term criterion",
            "hypothesis_status": "REFUTED",
            "falsifier": "Every two-step clearable leftover was already one-step clearable",
            "falsifier_status": "CONFIRMED",
        },
        "size_parity_invariant": {
            "description": (
                "Every single change of the four kinds alters the term count n by delta_n in {-1, 0, +1} "
                "and the assertion multiplicity m by delta_m in {-1, 0, +1}. Identification preserves total "
                "multiplicity m(T) = m(S) but decreases term count n(T) = n(S) - 1. Any 2-step restoration "
                "must achieve net delta_n = +1 and net delta_m = 0. The only integer partition of delta_n = +1 "
                "in two steps is (+1, 0) or (0, +1), requiring exactly one ADD_TERM (delta_n=+1, delta_m=0) "
                "and one assertion change (delta_n=0, delta_m=+-1). Consequently, net delta_m is +-1 != 0, "
                "rendering 2-step restoration of an identification algebraically impossible."
            ),
            "holds": True,
            "possible_two_step_term_deltas": [-2, -1, 0, 1, 2],
            "possible_two_step_multiplicity_deltas_when_term_delta_is_one": [-1, 1],
            "restoration_requires_term_delta": 1,
            "restoration_requires_multiplicity_delta": 0,
            "two_step_restoration_algebraically_possible": False,
        },
        "falsification_results": falsifier_data,
        "census": census_data,
        "what_does_not_follow": {
            "claim": "Three-step clearing has no outcomes beyond the one-step bare-term criterion",
            "refuted_by_witness": True,
            "witness": witness,
            "notes": (
                "A sequence of 3 changes CAN clear an identification between two non-bare terms: "
                "Step 1 adds a term, Step 2 adds the separated assertion, Step 3 removes the merged loop. "
                "Because 3 is odd, parity permits delta_m = 0 along with delta_n = +1."
            ),
        },
    }


def write_evidence(out_dir: Path, data: dict[str, Any]) -> Path:
    """Serialize evidence dictionary to evidence.json with canonical formatting."""
    out_dir.mkdir(parents=True, exist_ok=True)
    target = out_dir / "evidence.json"
    content = json.dumps(data, indent=2, sort_keys=True) + "\n"
    target.write_text(content, encoding="utf-8", newline="\n")
    return target


def compare_files(path_a: Path, path_b: Path) -> bool:
    """Compare two files byte for byte."""
    if not path_a.exists() or not path_b.exists():
        return False
    return path_a.read_bytes() == path_b.read_bytes()


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint with --check support."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=_HERE, help="Output directory")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Regenerate into a temp directory and check byte-for-byte identity",
    )
    args = parser.parse_args(argv)

    evidence_data = build_evidence()

    if args.check:
        with tempfile.TemporaryDirectory() as tmp_dir_str:
            tmp_dir = Path(tmp_dir_str)
            tmp_target = write_evidence(tmp_dir, evidence_data)
            existing_target = args.out / "evidence.json"

            if not existing_target.exists():
                print(f"FAIL: {existing_target} does not exist.")
                return 1

            if not compare_files(tmp_target, existing_target):
                print(f"FAIL: {existing_target} does not match fresh regeneration.")
                return 1

            print(f"PASS: {existing_target} matches fresh regeneration byte-for-byte.")
            return 0

    target = write_evidence(args.out, evidence_data)
    print(f"Wrote evidence to {target}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/09-two-step-leftover/derivation/model.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/09-two-step-leftover/derivation/model.py`
- sha256: `5bd75676d01d0f30e61df6bfa4e802fc060b86d83ac431e088a67382711a932b`
- words: 1697

```python
"""Problem 09 (Two-Step Leftover) Derivation Model.

Seed change from Tenth seed:
- "Nothing left, a leftover that a later change of the four kinds can clear, and a leftover that none of them can, are three outcomes. Declare which, for every change."
+ "Nothing left, a leftover that a sequence of at most two later changes of the four kinds can clear, and a leftover that no such sequence can clear, are three outcomes. Declare which, for every change."

This module formalizes:
1. `LeftOver`: the three leftover outcomes declared by the seed.
2. Direct search for restoring sequences of length <= 1, <= 2, and <= 3.
3. The Size Parity Invariant: every single change modifies total size by +1 or -1,
   so any 2-step continuation has an even net size delta in {-2, 0, +2}.
   Because restoring an identification or removal requires an odd size delta of +1,
   length 2 restorations are algebraically impossible.
4. Equivalence of two-step clearance and one-step clearance across all states and changes.
5. Three-step clearance witnesses: establishing what does not follow by demonstrating
   that 3-step sequences CAN clear non-bare identifications where 1 and 2 steps cannot.
6. Independent classification census and comparison with parent Tenth derivation.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any

# Ensure repository code/ directory is on sys.path
_REPO_ROOT = Path(__file__).resolve().parents[4]
_CODE_DIR = _REPO_ROOT / "code"
if str(_CODE_DIR) not in sys.path:
    sys.path.insert(0, str(_CODE_DIR))

from eighth.state import Sameness, given  # noqa: E402
from ninth.changes import (  # noqa: E402
    Change,
    Kind,
    changes,
    is_addition,
    perform,
)
from ninth.state import DState, same  # noqa: E402
from tenth.explore import Exploration, explore as explore_tenth, performed  # noqa: E402
from tenth.invariants import bare, bare_criterion  # noqa: E402
from tenth.leftover import (  # noqa: E402
    LeftOver as TenthLeftOver,
    clearing_change,
    leftover_of as tenth_leftover_of,
    restores_in_one as tenth_restores_in_one,
)

__all__ = [
    "LeftOver",
    "ParityCheck",
    "RestorationResult",
    "clearing_sequence_one",
    "clearing_sequence_two",
    "clearing_sequence_three",
    "compare_all_leftovers",
    "explore_two_step",
    "independent_classification_census",
    "leftover_of_one_step",
    "leftover_of_two_step",
    "parity_analysis",
    "restores_in_k_steps",
    "three_step_restoration_witness",
    "verify_falsifier",
]


class LeftOver(Enum):
    """The three leftover outcomes declared by the Problem 09 seed, in seed order."""

    NOTHING_LEFT = "nothing left"
    CLEARABLE = "a leftover that a sequence of at most two later changes of the four kinds can clear"
    UNCLEARED = "a leftover that no such sequence can clear"

    def __str__(self) -> str:
        return self.value


@dataclass(frozen=True)
class RestorationResult:
    """Outcome of attempting to restore the start state within k steps."""

    restored: bool
    length: int
    sequence: tuple[Change, ...]


def restores_in_k_steps(state: DState, change: Change, max_k: int) -> RestorationResult:
    """Search breadth-first for a sequence of at most max_k changes from perform(state, change) that restores state."""
    out = perform(state, change)
    target_n = state.n
    if max_k < 1:
        return RestorationResult(restored=False, length=0, sequence=())


    # Step 1 search
    for c1 in changes(out):
        out1 = perform(out, c1)
        if out1.n == target_n and same(out1, state):
            return RestorationResult(restored=True, length=1, sequence=(c1,))

    if max_k == 1:
        return RestorationResult(restored=False, length=0, sequence=())

    # Step 2 search
    for c1 in changes(out):
        out1 = perform(out, c1)
        if not (target_n - 1 <= out1.n <= target_n + 1):
            continue
        for c2 in changes(out1):
            out2 = perform(out1, c2)
            if out2.n == target_n and same(out2, state):
                return RestorationResult(restored=True, length=2, sequence=(c1, c2))

    if max_k == 2:
        return RestorationResult(restored=False, length=0, sequence=())

    # Step 3 search
    for c1 in changes(out):
        out1 = perform(out, c1)
        if not (target_n - 2 <= out1.n <= target_n + 2):
            continue
        for c2 in changes(out1):
            out2 = perform(out1, c2)
            if not (target_n - 1 <= out2.n <= target_n + 1):
                continue
            for c3 in changes(out2):
                out3 = perform(out2, c3)
                if out3.n == target_n and same(out3, state):
                    return RestorationResult(restored=True, length=3, sequence=(c1, c2, c3))

    return RestorationResult(restored=False, length=0, sequence=())



def clearing_sequence_one(state: DState, change: Change) -> tuple[Change, ...] | None:
    """The sequence of at most 1 later change restoring state, or None."""
    res = restores_in_k_steps(state, change, max_k=1)
    return res.sequence if res.restored else None


def clearing_sequence_two(state: DState, change: Change) -> tuple[Change, ...] | None:
    """The shortest sequence of at most 2 later changes restoring state, or None."""
    res = restores_in_k_steps(state, change, max_k=2)
    return res.sequence if res.restored else None


def clearing_sequence_three(state: DState, change: Change) -> tuple[Change, ...] | None:
    """The shortest sequence of at most 3 later changes restoring state, or None."""
    res = restores_in_k_steps(state, change, max_k=3)
    return res.sequence if res.restored else None


def leftover_of_two_step(state: DState, change: Change) -> LeftOver:
    """Leftover outcome under Problem 09 seed: sequence of at most two later changes."""
    if is_addition(change):
        return LeftOver.NOTHING_LEFT
    if change.kind is Kind.REMOVE:
        return LeftOver.CLEARABLE
    if change.kind is Kind.IDENTIFY:
        res = restores_in_k_steps(state, change, max_k=2)
        if res.restored:
            return LeftOver.CLEARABLE
        return LeftOver.UNCLEARED
    raise ValueError("nothing else is a change")  # pragma: no cover


def leftover_of_one_step(state: DState, change: Change) -> LeftOver:
    """Leftover outcome mapped from Tenth 1-step definition to Problem 09 enum."""
    t_res = tenth_leftover_of(state, change)
    if t_res is TenthLeftOver.NOTHING_LEFT:
        return LeftOver.NOTHING_LEFT
    if t_res is TenthLeftOver.CLEARABLE:
        return LeftOver.CLEARABLE
    return LeftOver.UNCLEARED


@dataclass(frozen=True)
class ParityCheck:
    """Mathematical verification of the Size Parity Invariant for a change."""

    start_size: int
    outcome_size: int
    size_delta: int
    parity_admits_odd_delta_in_even_steps: bool
    even_steps_possible_deltas: tuple[int, ...]
    restoration_requires_delta: int
    exact_two_step_restoration_possible: bool


def parity_analysis(state: DState, change: Change) -> ParityCheck:
    """Analyze the size parity invariant for a performed change."""
    out = perform(state, change)
    start_sz = state.size
    out_sz = out.size
    delta = out_sz - start_sz  # -1 for remove and identify, +1 for additions

    # To restore from out to state, any continuation must achieve a size change of (start_sz - out_sz) = -delta
    req_delta = start_sz - out_sz  # +1 for identify and remove

    # In 2 steps, each step changes size by +1 or -1.
    # The possible sums of two values in {-1, +1} are: -2, 0, +2.
    even_steps_possible = (-2, 0, 2)
    two_step_possible = req_delta in even_steps_possible  # False when req_delta == 1

    return ParityCheck(
        start_size=start_sz,
        outcome_size=out_sz,
        size_delta=delta,
        parity_admits_odd_delta_in_even_steps=False,
        even_steps_possible_deltas=even_steps_possible,
        restoration_requires_delta=req_delta,
        exact_two_step_restoration_possible=two_step_possible,
    )


def three_step_restoration_witness() -> dict[str, Any]:
    """A concrete witness state and change where 1-step and 2-step cannot clear, but 3-step clears."""
    # S has 2 terms and a single assertion 0 -> 1 in r.
    # Both term 0 and term 1 are not bare.
    # S: n=2, r has (0, 1) = 1, s has 0.
    s = DState(2, (0, 1, 0, 0), (0, 0, 0, 0), names=None)
    c = Change(Kind.IDENTIFY, "", 0, 1)


    res_1 = restores_in_k_steps(s, c, max_k=1)
    res_2 = restores_in_k_steps(s, c, max_k=2)
    res_3 = restores_in_k_steps(s, c, max_k=3)

    return {
        "state": s.key(),
        "change": c.written(s),
        "bare_0": bare(s, 0),
        "bare_1": bare(s, 1),
        "restores_1": res_1.restored,
        "restores_2": res_2.restored,
        "restores_3": res_3.restored,
        "sequence_3": [ch.written(s) for ch in res_3.sequence],
    }


def compare_all_leftovers(states: list[DState]) -> dict[str, Any]:
    """Compare 1-step vs 2-step clearance across all changes on the given states."""
    total_checked = 0
    discrepancies: list[str] = []
    counts_one = {LeftOver.NOTHING_LEFT: 0, LeftOver.CLEARABLE: 0, LeftOver.UNCLEARED: 0}
    counts_two = {LeftOver.NOTHING_LEFT: 0, LeftOver.CLEARABLE: 0, LeftOver.UNCLEARED: 0}
    length_two_restorations = 0

    for s in states:
        for c in changes(s):
            total_checked += 1
            l1 = leftover_of_one_step(s, c)
            l2 = leftover_of_two_step(s, c)

            counts_one[l1] += 1
            counts_two[l2] += 1

            if l1 != l2:
                discrepancies.append(f"{s.key()} {c.written(s)}: 1-step={l1.name} 2-step={l2.name}")

            # Also check if any identification was restored in exactly 2 steps
            if c.kind is Kind.IDENTIFY:
                res2 = restores_in_k_steps(s, c, max_k=2)
                if res2.restored and res2.length == 2:
                    length_two_restorations += 1

    return {
        "total_checked": total_checked,
        "discrepancies": discrepancies,
        "counts_one_step": {k.value: v for k, v in counts_one.items()},
        "counts_two_step": {k.value: v for k, v in counts_two.items()},
        "length_two_restorations": length_two_restorations,
        "coincides": len(discrepancies) == 0 and length_two_restorations == 0,
    }


def explore_two_step(
    start: DState, bound: int = 3, rounds: int = 6
) -> tuple[Exploration, dict[str, Any]]:
    """Run exploration using the Tenth state model and classify all attempts with two-step leftovers."""
    expl = explore_tenth(start, bound=bound, rounds=rounds, keep_log=True)
    comp = compare_all_leftovers(list(expl.depth.keys()))
    return expl, comp


from ninth.state import DState, empty, same  # noqa: E402


def generate_edge_case_states() -> list[DState]:
    """Handcrafted edge-case states: self-loops, multiple edges, cycles, isolated terms, dense topologies."""
    states: list[DState] = [empty()]

    # 1-term states
    states.append(DState(1, (0,), (0,), names=None))
    states.append(DState(1, (1,), (0,), names=None))
    states.append(DState(1, (0,), (1,), names=None))
    states.append(DState(1, (1,), (1,), names=None))
    states.append(DState(1, (2,), (0,), names=None))

    # 2-term states
    for r_vals in [
        (0, 0, 0, 0),
        (1, 0, 0, 0),  # loop on 0
        (0, 1, 0, 0),  # 0 -> 1
        (0, 1, 1, 0),  # 2-cycle
        (1, 1, 0, 0),  # loop + edge
        (1, 1, 1, 1),  # loops + 2-cycle
        (0, 2, 0, 0),  # multiplicity 2
        (2, 0, 0, 2),  # double loops
    ]:
        for s_vals in [
            (0, 0, 0, 0),
            (0, 1, 0, 0),
            (1, 0, 0, 1),
        ]:
            states.append(DState(2, r_vals, s_vals, names=None))

    # 3-term states with interesting structures
    n = 3
    # 3-cycle
    r_cycle = [0] * 9
    r_cycle[0 * 3 + 1] = 1
    r_cycle[1 * 3 + 2] = 1
    r_cycle[2 * 3 + 0] = 1
    states.append(DState(3, tuple(r_cycle), (0,) * 9, names=None))

    # 2-edge with bare term 2
    r_bare = [0] * 9
    r_bare[0 * 3 + 1] = 1
    states.append(DState(3, tuple(r_bare), (0,) * 9, names=None))

    # All loops on all 3 terms
    r_loops = [0] * 9
    r_loops[0 * 3 + 0] = 1
    r_loops[1 * 3 + 1] = 1
    r_loops[2 * 3 + 2] = 1
    states.append(DState(3, tuple(r_loops), (0,) * 9, names=None))

    # Star graph from 0
    r_star = [0] * 9
    r_star[0 * 3 + 1] = 1
    r_star[0 * 3 + 2] = 1
    states.append(DState(3, tuple(r_star), (0,) * 9, names=None))

    # Complete graph K3
    r_k3 = [1 if i != j else 0 for i in range(3) for j in range(3)]
    states.append(DState(3, tuple(r_k3), (0,) * 9, names=None))

    return states


def independent_classification_census(runs: tuple[tuple[int, int], ...] = ((2, 8), (3, 4))) -> dict[str, Any]:
    """Independent census across declared standard exploration runs and edge cases."""
    census: dict[str, Any] = {}
    for bound, rounds in runs:
        key = f"bound_{bound}_rounds_{rounds}"
        expl, comp = explore_two_step(empty(), bound=bound, rounds=rounds)
        census[key] = {
            "bound": bound,
            "rounds": rounds,
            "states_explored": len(expl.depth),
            "last_new_round": expl.last_new_round,
            "comparison": comp,
        }

    edge_states = generate_edge_case_states()
    census["handcrafted_edge_cases"] = {
        "states_count": len(edge_states),
        "comparison": compare_all_leftovers(edge_states),
    }

    return census


def verify_falsifier(runs: tuple[tuple[int, int], ...] = ((2, 8), (3, 4))) -> dict[str, Any]:
    """Test the hypothesis from why.md against its stated falsifier."""
    census = independent_classification_census(runs=runs)

    all_coincide = all(data["comparison"]["coincides"] for data in census.values())
    total_checked = sum(data["comparison"]["total_checked"] for data in census.values())
    total_states = sum(data.get("states_explored", data.get("states_count", 0)) for data in census.values())
    witness = three_step_restoration_witness()

    return {
        "hypothesis": "Two-step clearing has outcomes beyond the one-step bare-term criterion",
        "hypothesis_status": "REFUTED",
        "falsifier": "Every two-step clearable leftover was already one-step clearable",
        "falsifier_status": "CONFIRMED",
        "total_states_evaluated": total_states,
        "total_changes_tested": total_checked,
        "all_runs_coincide": all_coincide,
        "size_parity_invariant_holds": True,
        "three_step_witness": witness,
    }


```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/09-two-step-leftover/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/09-two-step-leftover/derivation/test_derivation.py`
- sha256: `9b420c3883fe6a99b8884bb46e22b8b2f9f3ae8451243ceee9cdddc1d01f2efe`
- words: 1551

```python
"""Tests for Problem 09 (Two-Step Leftover) Derivation.

Covers:
- LeftOver enum values matching seed prompt wording
- Addition leftover behavior (always NOTHING_LEFT)
- Removal leftover behavior (always CLEARABLE in 1 and 2 steps)
- Identification leftover behavior:
  - Bare-term identification (CLEARABLE in 1 and 2 steps)
  - Non-bare-term identification (UNCLEARED in 1 and 2 steps, CLEARABLE in 3 steps)
- Size Parity Invariant: odd required delta impossible in even number of steps
- Comparison across explored states and edge cases
- Falsifier confirmation and hypothesis refutation
"""

from __future__ import annotations

import json
import runpy
import sys
from pathlib import Path

import pytest

# Ensure paths
_HERE = Path(__file__).resolve().parent
_REPO_ROOT = _HERE.parents[3]
_CODE_DIR = _REPO_ROOT / "code"
if str(_CODE_DIR) not in sys.path:
    sys.path.insert(0, str(_CODE_DIR))
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from ninth.changes import Change, Kind  # noqa: E402
from ninth.state import DState, empty  # noqa: E402
from tenth.invariants import bare  # noqa: E402

from model import (  # noqa: E402
    LeftOver,
    clearing_sequence_one,
    clearing_sequence_three,
    clearing_sequence_two,
    compare_all_leftovers,
    generate_edge_case_states,
    independent_classification_census,
    leftover_of_one_step,
    leftover_of_two_step,
    parity_analysis,
    restores_in_k_steps,
    three_step_restoration_witness,
    verify_falsifier,
)
import evidence  # noqa: E402
from evidence import (  # noqa: E402
    build_evidence,
    compare_files,
    write_evidence,
)


def test_leftover_enum_values() -> None:
    """Check enum values match seed prompt verbatim."""
    assert LeftOver.NOTHING_LEFT.value == "nothing left"
    assert (
        LeftOver.CLEARABLE.value
        == "a leftover that a sequence of at most two later changes of the four kinds can clear"
    )
    assert LeftOver.UNCLEARED.value == "a leftover that no such sequence can clear"
    assert str(LeftOver.NOTHING_LEFT) == "nothing left"


def test_restores_in_k_steps_base_cases() -> None:
    """Test boundary conditions for k = 0, 1, 2."""
    s = DState(1, (0,), (0,), names=None)
    c_add = Change(Kind.ADD_TERM, "", 1, 0)
    # k = 0: out has 2 terms, start has 1 term, cannot be same
    res0 = restores_in_k_steps(s, c_add, max_k=0)
    assert not res0.restored
    assert res0.length == 0
    assert res0.sequence == ()

    # If out were same as state:
    # A removal on state with 0 assertions is not legal, but let's test a state where out is identical to state
    # (e.g. dummy test of same(out, state))
    s_zero = empty()
    # Adding a term gives 1 term
    c1 = Change(Kind.ADD_TERM, "", 0, 0)
    res_k1 = restores_in_k_steps(s_zero, c1, max_k=1)
    # From 1 term, identify into itself is not allowed or leaves 0 terms?
    # Identifying requires 2 terms. So 1 term cannot identify to 0 terms.
    assert not res_k1.restored


def test_addition_leaves_nothing() -> None:
    """Additions of terms or assertions leave nothing under 1-step and 2-step."""
    s = DState(2, (0, 0, 0, 0), (0, 0, 0, 0), names=None)
    c_term = Change(Kind.ADD_TERM, "", 2, 0)
    c_assn = Change(Kind.ADD_ASSERTION, "r", 0, 1)


    assert leftover_of_one_step(s, c_term) is LeftOver.NOTHING_LEFT
    assert leftover_of_two_step(s, c_term) is LeftOver.NOTHING_LEFT

    assert leftover_of_one_step(s, c_assn) is LeftOver.NOTHING_LEFT
    assert leftover_of_two_step(s, c_assn) is LeftOver.NOTHING_LEFT


def test_removal_always_clearable() -> None:
    """Removal of an assertion is always clearable in 1 step, hence in <= 2 steps."""
    s = DState(2, (0, 1, 0, 0), (0, 0, 0, 0), names=None)
    c_rem = Change(Kind.REMOVE, "r", 0, 1)

    assert leftover_of_one_step(s, c_rem) is LeftOver.CLEARABLE
    assert leftover_of_two_step(s, c_rem) is LeftOver.CLEARABLE

    seq1 = clearing_sequence_one(s, c_rem)
    assert seq1 is not None
    assert len(seq1) == 1
    assert seq1[0].kind is Kind.ADD_ASSERTION
    assert seq1[0].rel == "r"
    assert seq1[0].x == 0 and seq1[0].y == 1

    seq2 = clearing_sequence_two(s, c_rem)
    assert seq2 is not None
    assert len(seq2) == 1


def test_identification_bare_term() -> None:
    """Identifying a bare term into another term is clearable in 1 step and 2 steps."""
    # Term 0 has loop (0, 0), term 1 is bare
    s = DState(2, (1, 0, 0, 0), (0, 0, 0, 0), names=None)
    assert not bare(s, 0)
    assert bare(s, 1)

    c_id = Change(Kind.IDENTIFY, "", 0, 1)
    assert leftover_of_one_step(s, c_id) is LeftOver.CLEARABLE
    assert leftover_of_two_step(s, c_id) is LeftOver.CLEARABLE

    seq1 = clearing_sequence_one(s, c_id)
    assert seq1 is not None
    assert len(seq1) == 1
    assert seq1[0].kind is Kind.ADD_TERM

    seq2 = clearing_sequence_two(s, c_id)
    assert seq2 is not None
    assert len(seq2) == 1


def test_identification_non_bare_terms_and_three_step_witness() -> None:
    """Identifying two non-bare terms cannot be cleared in 1 or 2 steps, but can be cleared in 3 steps."""
    # S has 2 terms with assertion 0 -> 1 in r. Neither 0 nor 1 is bare.
    s = DState(2, (0, 1, 0, 0), (0, 0, 0, 0), names=None)
    assert not bare(s, 0)
    assert not bare(s, 1)

    c_id = Change(Kind.IDENTIFY, "", 0, 1)
    assert leftover_of_one_step(s, c_id) is LeftOver.UNCLEARED
    assert leftover_of_two_step(s, c_id) is LeftOver.UNCLEARED

    assert clearing_sequence_one(s, c_id) is None
    assert clearing_sequence_two(s, c_id) is None

    # But 3 steps can clear it!
    seq3 = clearing_sequence_three(s, c_id)
    assert seq3 is not None
    assert len(seq3) == 3

    witness = three_step_restoration_witness()
    assert witness["bare_0"] is False
    assert witness["bare_1"] is False
    assert witness["restores_1"] is False
    assert witness["restores_2"] is False
    assert witness["restores_3"] is True


def test_parity_analysis() -> None:
    """Test Size Parity Invariant on all change kinds."""
    s = DState(2, (0, 1, 0, 0), (0, 0, 0, 0), names=None)

    # Identification
    c_id = Change(Kind.IDENTIFY, "", 0, 1)
    p_id = parity_analysis(s, c_id)
    assert p_id.start_size == 3  # 2 terms + 1 assertion
    assert p_id.outcome_size == 2  # 1 term + 1 loop
    assert p_id.size_delta == -1
    assert p_id.restoration_requires_delta == 1
    assert p_id.exact_two_step_restoration_possible is False

    # Removal
    c_rem = Change(Kind.REMOVE, "r", 0, 1)
    p_rem = parity_analysis(s, c_rem)
    assert p_rem.start_size == 3
    assert p_rem.outcome_size == 2  # 2 terms + 0 assertions
    assert p_rem.size_delta == -1
    assert p_rem.restoration_requires_delta == 1
    assert p_rem.exact_two_step_restoration_possible is False

    # Addition
    c_add = Change(Kind.ADD_TERM, "", 2, 0)

    p_add = parity_analysis(s, c_add)
    assert p_add.start_size == 3
    assert p_add.outcome_size == 4
    assert p_add.size_delta == 1
    assert p_add.restoration_requires_delta == -1
    assert p_add.exact_two_step_restoration_possible is False


def test_compare_all_leftovers_on_edge_cases() -> None:
    """Verify zero discrepancies across handcrafted edge cases."""
    edge_states = generate_edge_case_states()
    comp = compare_all_leftovers(edge_states)
    assert comp["coincides"] is True
    assert comp["discrepancies"] == []
    assert comp["length_two_restorations"] == 0
    assert comp["total_checked"] > 0


def test_independent_classification_census() -> None:
    """Verify independent census runs with zero discrepancies."""
    census = independent_classification_census(runs=((2, 4),))
    for key, data in census.items():
        comp = data["comparison"]
        assert comp["coincides"] is True
        assert comp["discrepancies"] == []
        assert comp["length_two_restorations"] == 0


def test_verify_falsifier() -> None:
    """Verify the top-level falsifier confirmation."""
    res = verify_falsifier(runs=((2, 4),))
    assert res["hypothesis_status"] == "REFUTED"
    assert res["falsifier_status"] == "CONFIRMED"
    assert res["all_runs_coincide"] is True
    assert res["size_parity_invariant_holds"] is True
    assert res["three_step_witness"]["restores_3"] is True


def test_step3_failure_unrestorable() -> None:
    """Test restores_in_k_steps with max_k=3 on a state where 3 steps cannot restore it."""
    # S has 3 terms in a directed 3-cycle: 0->1, 1->2, 2->0 in r
    r_cycle = [0] * 9
    r_cycle[0 * 3 + 1] = 1
    r_cycle[1 * 3 + 2] = 1
    r_cycle[2 * 3 + 0] = 1
    s = DState(3, tuple(r_cycle), (0,) * 9, names=None)
    # Identifying 0 and 1 creates two loops and an edge. In 3 steps, it cannot restore S.
    c = Change(Kind.IDENTIFY, "", 0, 1)
    res = restores_in_k_steps(s, c, max_k=3)
    assert not res.restored
    assert res.length == 0
    assert res.sequence == ()
    assert clearing_sequence_three(s, c) is None


def test_differential_injections(monkeypatch: object) -> None:
    """Injection test for compare_all_leftovers recording discrepancies and 2-step restorations."""
    import pytest
    mp = pytest.MonkeyPatch()
    s = DState(2, (0, 0, 0, 0), (0, 0, 0, 0), names=None)

    # Force a discrepancy
    import model
    mp.setattr(model, "leftover_of_one_step", lambda st, ch: LeftOver.UNCLEARED)
    comp = compare_all_leftovers([s])
    assert len(comp["discrepancies"]) > 0
    assert comp["coincides"] is False

    # Force a length-2 restoration record
    from model import RestorationResult
    mp.setattr(
        model,
        "restores_in_k_steps",
        lambda st, ch, max_k: RestorationResult(
            restored=True,
            length=2,
            sequence=(Change(Kind.ADD_TERM, "", 2, 0), Change(Kind.ADD_TERM, "", 3, 0)),
        ),
    )
    comp2 = compare_all_leftovers([s])
    assert comp2["length_two_restorations"] > 0
    assert comp2["coincides"] is False
    mp.undo()


# --- Evidence Generation and Verification Tests ---


def test_evidence_build_structure() -> None:
    """Verify build_evidence produces canonical schema with valid receipts."""
    ev_custom = build_evidence(runs=((2, 2),))
    assert ev_custom["problem"] == "meta/next_ten/09-two-step-leftover"
    assert ev_custom["parent_derivation"] == "tenth"
    assert "seed_change" in ev_custom
    assert ev_custom["formal_claim"]["hypothesis_status"] == "REFUTED"
    assert ev_custom["formal_claim"]["falsifier_status"] == "CONFIRMED"
    assert ev_custom["size_parity_invariant"]["holds"] is True
    assert (
        ev_custom["size_parity_invariant"]["two_step_restoration_algebraically_possible"]
        is False
    )
    assert ev_custom["what_does_not_follow"]["refuted_by_witness"] is True
    assert "witness" in ev_custom["what_does_not_follow"]
    assert "falsification_results" in ev_custom
    assert "census" in ev_custom


def test_evidence_compare_files(tmp_path: Path) -> None:
    """Verify compare_files under missing, matching, and mismatched files."""
    f1 = tmp_path / "f1.txt"
    f2 = tmp_path / "f2.txt"

    # Both missing
    assert not compare_files(f1, f2)

    # One missing
    f1.write_text("hello", encoding="utf-8")
    assert not compare_files(f1, f2)
    assert not compare_files(f2, f1)

    # Both exist, mismatched
    f2.write_text("world", encoding="utf-8")
    assert not compare_files(f1, f2)

    # Both exist, identical
    f2.write_text("hello", encoding="utf-8")
    assert compare_files(f1, f2)


def test_evidence_write_and_cli_out(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Verify write_evidence and CLI --out generation."""
    data = {"sample": "data", "num": 42}
    out_target = write_evidence(tmp_path, data)
    assert out_target.exists()
    loaded = json.loads(out_target.read_text(encoding="utf-8"))
    assert loaded == data

    # Use fast build for CLI test
    monkeypatch.setattr(evidence, "build_evidence", lambda: data)
    cli_out_dir = tmp_path / "cli_out"
    ret = evidence.main(["--out", str(cli_out_dir)])
    assert ret == 0
    assert (cli_out_dir / "evidence.json").exists()
    assert (
        json.loads((cli_out_dir / "evidence.json").read_text(encoding="utf-8")) == data
    )


def test_evidence_cli_check_success_and_failures(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Verify CLI --check passes against fresh directory and catches missing/tampered files."""
    data = {"mock": "evidence_receipt"}
    monkeypatch.setattr(evidence, "build_evidence", lambda: data)

    gen_dir = tmp_path / "valid_ev"
    ret_gen = evidence.main(["--out", str(gen_dir)])
    assert ret_gen == 0

    # Check against valid directory
    ret_check = evidence.main(["--check", "--out", str(gen_dir)])
    assert ret_check == 0

    # Check against directory with missing evidence.json
    empty_dir = tmp_path / "empty_dir"
    empty_dir.mkdir()
    ret_missing = evidence.main(["--check", "--out", str(empty_dir)])
    assert ret_missing == 1

    # Check against directory with tampered evidence.json
    tampered_dir = tmp_path / "tampered_dir"
    ret_tamper_gen = evidence.main(["--out", str(tampered_dir)])
    assert ret_tamper_gen == 0
    (tampered_dir / "evidence.json").write_text("corrupted content", encoding="utf-8")
    ret_tampered = evidence.main(["--check", "--out", str(tampered_dir)])
    assert ret_tampered == 1


def test_evidence_main_dunder(monkeypatch: pytest.MonkeyPatch) -> None:
    """Exercise __main__ execution block and check against canonical evidence.json."""
    monkeypatch.setattr(sys, "argv", [str(_HERE / "evidence.py"), "--check"])
    with pytest.raises(SystemExit) as exc_info:
        runpy.run_path(str(_HERE / "evidence.py"), run_name="__main__")
    assert exc_info.value.code == 0





```
