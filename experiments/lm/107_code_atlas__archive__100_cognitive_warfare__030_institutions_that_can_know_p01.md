# code bundle for atlas/archive/100_cognitive_warfare/030_institutions_that_can_know

Part 1. Unique sources: 14.

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/verify_deposit.py.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/verify_deposit.py`
- sha256: `b51801c46711783a2a9f22fb8bd4e4786dbd24cbc8b7a1b88992e51e387a1aee`
- words: 22

```python
#!/usr/bin/env python3
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent / 'tools'))
from verify_package import main
if __name__ == '__main__':
    raise SystemExit(main())

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/build/lib/institutional_reasoning.py.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/build/lib/institutional_reasoning.py`
- sha256: `4de979a8906a50f677229e1f44d469b5c7508370b3ff626f3eebea1483904ee2`
- words: 567
- also_byte_identical:
  - `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/code/institutional_reasoning.py`
  - `atlas/archive/100_cognitive_warfare/180_research/2026_10_23_institutions/supplied_packet/institutional_reasoning.py`

```python
"""Finite examples for Institutions That Can Know, version 0.1.

Python 3.10+, standard library only. These utilities check finite models;
they do not authenticate real evidence, grant authority, or run an AI council.
"""
from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass
from enum import Enum
from typing import Callable, Hashable, Iterable, Mapping, Sequence, TypeVar

X = TypeVar('X', bound=Hashable)
Y = TypeVar('Y', bound=Hashable)
Z = TypeVar('Z', bound=Hashable)


def _domain(records: Iterable[X]) -> tuple[X, ...]:
    """Materialize a finite nonempty domain without silently merging records."""
    result = tuple(records)
    if not result:
        raise ValueError('The admitted domain must be nonempty.')
    if len(set(result)) != len(result):
        raise ValueError('Duplicate domain records are not admitted.')
    return result


def recovery_decoder(
    records: Iterable[X],
    compression: Callable[[X], Y],
    question: Callable[[X], Z],
) -> dict[Y, Z] | None:
    """Return the exact finite decoder, or None for a witnessed collision.

    Assumes the supplied functions are deterministic. Only the given domain
    is checked; the function makes no assertion about unseen records.
    """
    table: dict[Y, Z] = {}
    for record in _domain(records):
        y, answer = compression(record), question(record)
        if y in table and table[y] != answer:
            return None
        table[y] = answer
    return table


def minimum_fixed_side_bits(
    records: Iterable[X],
    compression: Callable[[X], Y],
    profile: Callable[[X], Z],
) -> int:
    """Exact Proposition 3 bound; excludes codebook/specification cost."""
    fibers: dict[Y, set[Z]] = defaultdict(set)
    for record in _domain(records):
        fibers[compression(record)].add(profile(record))
    maximum = max(map(len, fibers.values()))
    return (maximum - 1).bit_length()  # Exact ceil(log2(maximum)).


def side_information_code(
    records: Iterable[X],
    compression: Callable[[X], Y],
    profile: Callable[[X], Z],
) -> tuple[int, dict[X, int], dict[tuple[Y, int], Z]]:
    """Construct a code attaining the finite bound, with shared codebooks.

    Indices depend on first occurrence in the supplied ordered domain.
    This is not a claim of optimal runtime or compact codebook storage.
    """
    domain = _domain(records)
    indices: dict[Y, dict[Z, int]] = defaultdict(dict)
    encoder: dict[X, int] = {}
    decoder: dict[tuple[Y, int], Z] = {}
    for record in domain:
        y, value = compression(record), profile(record)
        local = indices[y]
        if value not in local:
            local[value] = len(local)
        code = local[value]
        encoder[record] = code
        decoder[y, code] = value
    bits = (max(map(len, indices.values())) - 1).bit_length()
    return bits, encoder, decoder


class ComparisonStatus(str, Enum):
    FOUND = 'comparison_found'
    NO_ADMITTED_COMPARISON = 'no_admitted_comparison'
    CERTIFIED_NON_EQUIVALENT = 'certified_non_equivalent'


def bounded_search(candidates: Sequence[bool]) -> ComparisonStatus:
    """Failure in a supplied candidate list is not an impossibility proof."""
    return (ComparisonStatus.FOUND if any(candidates)
            else ComparisonStatus.NO_ADMITTED_COMPARISON)


def invariant_separates(
    left: Z, right: Z, *, invariant_preservation_verified: bool
) -> ComparisonStatus:
    """Model a relative certificate; the Boolean is a fixture, not a verifier."""
    if not invariant_preservation_verified:
        return ComparisonStatus.NO_ADMITTED_COMPARISON
    if left != right:
        return ComparisonStatus.CERTIFIED_NON_EQUIVALENT
    # Equal invariants need not be a complete equivalence test.
    return ComparisonStatus.NO_ADMITTED_COMPARISON


def jointly_acceptable(action_sets: Sequence[set[str]]) -> set[str]:
    if not action_sets:
        raise ValueError('At least one participant is required.')
    return set.intersection(*(set(actions) for actions in action_sets))


@dataclass(frozen=True)
class FixtureMandate:
    """Sandbox record only: external verification is not implemented here."""
    mandate_id: str
    executor: str
    allowed_actions: frozenset[str]
    expires_at: int
    externally_verified: bool = False


def permitted_in_fixture(
    action: str, executor: str, now: int, mandate: FixtureMandate | None
) -> bool:
    """No votes or persuasive findings can substitute for the fixture mandate."""
    return bool(
        mandate is not None
        and mandate.mandate_id
        and mandate.externally_verified
        and mandate.executor == executor
        and action in mandate.allowed_actions
        and now < mandate.expires_at
    )


def reachable(graph: Mapping[str, Iterable[str]], start: str, target: str) -> bool:
    """Directed finite reachability; missing node entries have no outgoing edges."""
    queue = deque([start])
    seen = {start}
    while queue:
        node = queue.popleft()
        if node == target:
            return True
        for neighbor in graph.get(node, ()):
            if neighbor not in seen:
                seen.add(neighbor)
                queue.append(neighbor)
    return False

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/code/__init__.py.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/code/__init__.py`
- sha256: `fe54612a21fc42fb8678aedf4845b880a499b6f4c8d793a28080e4e24ab0d6a8`
- words: 7

```python
"""Finite institutional-reasoning companion; no live council integration."""

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/code/tests/test_institutional_reasoning.py.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/code/tests/test_institutional_reasoning.py`
- sha256: `03fa09fa59070ef6af3e94dab78edb1d8c69d31b005a692347a33a8fd9d82066`
- words: 493
- also_byte_identical:
  - `atlas/archive/100_cognitive_warfare/180_research/2026_10_23_institutions/supplied_packet/test_institutional_reasoning.py`

```python
"""Run with: python -m unittest -v test_institutional_reasoning.py"""
import itertools
import unittest

from institutional_reasoning import (
    ComparisonStatus, FixtureMandate, bounded_search, invariant_separates,
    jointly_acceptable, minimum_fixed_side_bits, permitted_in_fixture,
    reachable, recovery_decoder, side_information_code,
)


class InstitutionalReasoningTests(unittest.TestCase):
    def test_recoverability_exhaustive_against_decoder_search(self):
        domain = (0, 1, 2)
        checked = 0
        for c in itertools.product(range(2), repeat=3):
            labels = sorted(set(c))
            for q in itertools.product(range(3), repeat=3):
                brute = any(
                    all(dict(zip(labels, out))[c[x]] == q[x] for x in domain)
                    for out in itertools.product(range(3), repeat=len(labels))
                )
                got = recovery_decoder(domain, c.__getitem__, q.__getitem__)
                self.assertEqual(got is not None, brute)
                checked += 1
        self.assertEqual(checked, 216)

    def test_source_dependency_is_lost_by_vote_count(self):
        records = ('two_independent_witnesses', 'one_witness_copied_twice')
        self.assertIsNone(recovery_decoder(records, lambda _: 2, lambda x: x))

    def test_sum_is_recoverable_from_sum(self):
        domain = tuple(itertools.product((0, 1), repeat=3))
        self.assertEqual(recovery_decoder(domain, sum, sum), {0: 0, 1: 1, 2: 2, 3: 3})

    def test_order_is_not_recoverable_from_sum(self):
        domain = tuple(itertools.product((0, 1), repeat=3))
        self.assertIsNone(recovery_decoder(domain, sum, lambda x: x))

    def test_side_information_bound_and_construction(self):
        domain = tuple(itertools.product((0, 1), repeat=3))
        bits, encoder, decoder = side_information_code(domain, sum, lambda x: x)
        self.assertEqual(bits, 2)
        self.assertEqual(minimum_fixed_side_bits(domain, sum, lambda x: x), bits)
        for x in domain:
            self.assertLess(encoder[x], 2 ** bits)
            self.assertEqual(decoder[sum(x), encoder[x]], x)
        # One bit cannot distinguish the three records whose sum is one.
        self.assertGreater(len([x for x in domain if sum(x) == 1]), 2)

    def test_zero_bits_when_profile_survives(self):
        domain = tuple(itertools.product((0, 1), repeat=3))
        self.assertEqual(minimum_fixed_side_bits(domain, sum, sum), 0)

    def test_side_bound_exhaustive_against_assignment_search(self):
        domain = (0, 1, 2)
        checked = 0
        for c in itertools.product(range(2), repeat=3):
            for q in itertools.product(range(3), repeat=3):
                predicted = minimum_fixed_side_bits(domain, c.__getitem__, q.__getitem__)
                brute_min = None
                for bits in range(3):
                    for side in itertools.product(range(2 ** bits), repeat=3):
                        if recovery_decoder(domain, lambda x: (c[x], side[x]), q.__getitem__) is not None:
                            brute_min = bits
                            break
                    if brute_min is not None:
                        break
                self.assertEqual(predicted, brute_min)
                checked += 1
        self.assertEqual(checked, 216)

    def test_nonempty_unique_domain_validation(self):
        with self.assertRaises(ValueError):
            recovery_decoder([], lambda x: x, lambda x: x)
        with self.assertRaises(ValueError):
            minimum_fixed_side_bits([1, 1], lambda x: x, lambda x: x)

    def test_local_projections_match_but_joint_constraints_fail(self):
        triples = tuple(itertools.product((0, 1), repeat=3))
        constraints = (
            lambda t: t[0] == t[1],
            lambda t: t[1] == t[2],
            lambda t: t[2] != t[0],
        )
        for pair in itertools.combinations(constraints, 2):
            self.assertTrue(any(all(p(t) for p in pair) for t in triples))
        self.assertFalse(any(all(p(t) for p in constraints) for t in triples))
        relations = ({(0, 0), (1, 1)}, {(0, 0), (1, 1)}, {(0, 1), (1, 0)})
        for relation in relations:
            for axis in (0, 1):
                self.assertEqual({t[axis] for t in relation}, {0, 1})

    def test_failed_search_is_not_non_equivalence(self):
        self.assertEqual(bounded_search([False, False]), ComparisonStatus.NO_ADMITTED_COMPARISON)
        self.assertNotEqual(bounded_search([]), ComparisonStatus.CERTIFIED_NON_EQUIVALENT)

    def test_relative_invariant_requires_preservation(self):
        self.assertEqual(invariant_separates(1, 2, invariant_preservation_verified=False),
                         ComparisonStatus.NO_ADMITTED_COMPARISON)
        self.assertEqual(invariant_separates(1, 2, invariant_preservation_verified=True),
                         ComparisonStatus.CERTIFIED_NON_EQUIVALENT)
        self.assertEqual(invariant_separates(1, 1, invariant_preservation_verified=True),
                         ComparisonStatus.NO_ADMITTED_COMPARISON)

    def test_joint_action_does_not_merge_reasons(self):
        reasons = {'engineering': 'suspected_fault', 'operations': 'inventory_check'}
        actions = jointly_acceptable([{'temporary_shutdown', 'repair'}, {'temporary_shutdown', 'recount'}])
        self.assertEqual(actions, {'temporary_shutdown'})
        self.assertNotEqual(reasons['engineering'], reasons['operations'])

    def test_no_joint_action_can_be_reported_honestly(self):
        self.assertEqual(jointly_acceptable([{'continue'}, {'stop'}]), set())
        with self.assertRaises(ValueError):
            jointly_acceptable([])

    def test_proposal_does_not_authorize_execution(self):
        self.assertFalse(permitted_in_fixture('shutdown', 'operator', 10, None))
        unsigned = FixtureMandate('M1', 'operator', frozenset({'shutdown'}), 20)
        self.assertFalse(permitted_in_fixture('shutdown', 'operator', 10, unsigned))

    def test_mandate_scope_executor_and_expiry(self):
        mandate = FixtureMandate('M1', 'operator', frozenset({'shutdown'}), 20, True)
        self.assertTrue(permitted_in_fixture('shutdown', 'operator', 10, mandate))
        self.assertFalse(permitted_in_fixture('delete_records', 'operator', 10, mandate))
        self.assertFalse(permitted_in_fixture('shutdown', 'outsider', 10, mandate))
        self.assertFalse(permitted_in_fixture('shutdown', 'operator', 20, mandate))

    def test_access_cut_preserves_records_but_loses_reachability(self):
        records = {'archive': 'original evidence remains unchanged'}
        before = {'requester': ('translator',), 'translator': ('archive',)}
        after = {'requester': (), 'translator': ('archive',)}
        self.assertTrue(reachable(before, 'requester', 'archive'))
        self.assertFalse(reachable(after, 'requester', 'archive'))
        self.assertIn('archive', records)

    def test_alternative_route_repairs_access(self):
        graph = {'requester': ('new_translator',), 'new_translator': ('archive',)}
        self.assertTrue(reachable(graph, 'requester', 'archive'))


if __name__ == '__main__':
    unittest.main()

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/lean4/Census.lean.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/lean4/Census.lean`
- sha256: `29eaefac23981e86a0ebd796c0da322e099f5d09189f52051aba91e9a14b7adb`
- words: 35

```lean
-- All explicitly named theorems in the proof modules.
import Core

#print axioms InstitutionalReasoning.relative_non_identification
#print axioms InstitutionalReasoning.recoverable_iff_fiber_constant
#print axioms InstitutionalReasoning.profile_fiber_constant_iff
#print axioms InstitutionalReasoning.profile_recoverable_iff
#print axioms InstitutionalReasoning.side_recovery_iff
#print axioms InstitutionalReasoning.distinct_answers_require_distinct_side_codes
#print axioms InstitutionalReasoning.joint_constraint_obstruction
#print axioms InstitutionalReasoning.joint_action_respects_each_constraint

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/lean4/Core.lean.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/lean4/Core.lean`
- sha256: `4a5a109a1aa8ebc4d1a4842437360db71865e3d3c17782b6fd810127d92032d4`
- words: 772

```lean
/- Institutions That Can Know, version 0.1.0.
Recovery is relative to declared functions on a source domain. These proofs do
not assert truth of records, operational authorization, or empirical efficacy. -/
namespace InstitutionalReasoning

universe u v w t

def Image {X : Type u} {Y : Type v} (C : X → Y) :=
  {y : Y // ∃ x, C x = y}

def compress {X : Type u} {Y : Type v} (C : X → Y) (x : X) : Image C :=
  ⟨C x, x, rfl⟩

def FiberConstant {X : Type u} {Y : Type v} {Z : Type w}
    (C : X → Y) (q : X → Z) : Prop :=
  ∀ x x', C x = C x' → q x = q x'

def Recoverable {X : Type u} {Y : Type v} {Z : Type w}
    (C : X → Y) (q : X → Z) : Prop :=
  ∃ d : Image C → Z, ∀ x, d (compress C x) = q x

/-- Proposition 1 requires the admitted relation to preserve the invariant. -/
theorem relative_non_identification {P : Type u} {V : Type v}
    (admitted : P → P → Prop) (J : P → V)
    (preserves : ∀ a b, admitted a b → J a = J b)
    (a b : P) (separates : J a ≠ J b) : ¬ admitted a b := by
  intro h
  exact separates (preserves a b h)

/-- Proposition 2, on the actual image, without a nonempty codomain premise. -/
theorem recoverable_iff_fiber_constant {X : Type u} {Y : Type v} {Z : Type w}
    (C : X → Y) (q : X → Z) : Recoverable C q ↔ FiberConstant C q := by
  constructor
  · rintro ⟨d, hd⟩ x x' h
    have he : compress C x = compress C x' := Subtype.ext h
    exact (hd x).symm.trans ((congrArg d he).trans (hd x'))
  · intro h
    classical
    refine ⟨fun y => q (Classical.choose y.property), ?_⟩
    intro x
    apply h
    exact Classical.choose_spec (compress C x).property

theorem profile_fiber_constant_iff {X : Type u} {Y : Type v} {Z : Type w}
    {I : Type t} (C : X → Y) (q : I → X → Z) :
    FiberConstant C (fun x i => q i x) ↔ ∀ i, FiberConstant C (q i) := by
  constructor
  · intro h i x x' hc
    exact congrFun (h x x' hc) i
  · intro h x x' hc
    funext i
    exact h i x x' hc

theorem profile_recoverable_iff {X : Type u} {Y : Type v} {Z : Type w}
    {I : Type t} (C : X → Y) (q : I → X → Z) :
    Recoverable C (fun x i => q i x) ↔ ∀ i, FiberConstant C (q i) := by
  exact (recoverable_iff_fiber_constant C _).trans (profile_fiber_constant_iff C q)

/-- A side record refines exactly the fibers which its values distinguish. -/
theorem side_recovery_iff {X : Type u} {Y : Type v} {Z : Type w} {S : Type t}
    (C : X → Y) (side : X → S) (q : X → Z) :
    Recoverable (fun x => (C x, side x)) q ↔
      ∀ x x', C x = C x' → side x = side x' → q x = q x' := by
  rw [recoverable_iff_fiber_constant]
  constructor
  · intro h x x' hc hs
    exact h x x' (Prod.ext hc hs)
  · intro h x x' he
    exact h x x' (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- The separation step of Proposition 3; not the general cardinality bound. -/
theorem distinct_answers_require_distinct_side_codes
    {X : Type u} {Y : Type v} {Z : Type w} {S : Type t}
    (C : X → Y) (side : X → S) (q : X → Z)
    (recovers : Recoverable (fun x => (C x, side x)) q)
    (x x' : X) (same_summary : C x = C x') (different_answer : q x ≠ q x') :
    side x ≠ side x' := by
  intro same_side
  exact different_answer ((side_recovery_iff C side q).mp recovers x x' same_summary same_side)

theorem joint_constraint_obstruction {A : Type u} (a b c : A)
    (hab : a = b) (hbc : b = c) (hca : c ≠ a) : False := by
  exact hca (hab.trans hbc).symm

/-- Intersection membership gives each constraint, not execution authority. -/
theorem joint_action_respects_each_constraint {I : Type u} {A : Type v}
    (acceptable : I → A → Prop) (a : A) (joint : ∀ i, acceptable i a)
    (i : I) : acceptable i a := by
  exact joint i

end InstitutionalReasoning

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/lean4/FullCensus.lean.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/lean4/FullCensus.lean`
- sha256: `4c62b3d3878ffbaa2e34a49b1558598afdd2eb89a7679b149dd72601a8398813`
- words: 70

```lean
import Core
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`Core]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains env.header.moduleNames[idx.toNat]! then
        let axioms ← collectAxioms name
        if axioms.isEmpty then
          logInfo m!"'{name}' does not depend on any axioms"
        else
          let names := String.intercalate ", " (axioms.toList.map toString)
          logInfo m!"'{name}' depends on axioms: [{names}]"

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/lean4/lakefile.lean.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/lean4/lakefile.lean`
- sha256: `4f9962cf1414deb6a822e144e21ad064f2bb7a9ba1e321bcd2c7a06593375d68`
- words: 21

```lean
import Lake
open Lake DSL

package «institutions_that_can_know» where
  version := v!"0.1.0"

@[default_target]
lean_lib «Core» where
  srcDir := "."
  roots := #[`Core]

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/build_docx.py.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/build_docx.py`
- sha256: `640037a044fb5c1f6aa0fceb4b236e59aea6857c82d5d08f181b3b79dcb78f4c`
- words: 341

```python
#!/usr/bin/env python3
"""Build the DOCX from the checked manuscript and compare its math AST."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import paper_spine


def math_tokens(source):
    """Limited typesetting normalization for this edition, not algebraic rewriting."""
    source = re.sub(r'\\(mathcal|bar)\s+([A-Za-z])', r'\\\1{\2}', source)
    for name in ("CanAnswer", "Auth", "Var", "joint", "eff"):
        source = source.replace(r"\operatorname{" + name + "}", name)
        source = source.replace(r"\mathrm{" + name + "}", name)
    source = source.replace("{CanAnswer}", "CanAnswer")
    aliases = {"to": r"\rightarrow", "ne": r"\neq", "lbrack": "[",
               "rbrack": "]", "square": "▫"}
    source = re.sub(r'\\([A-Za-z]+)', lambda m: aliases.get(m[1], m[0]), source)
    source = re.sub(r'\\(?:bigl|bigr|left|right|qquad|quad)(?![A-Za-z])', '', source)
    source = re.sub(r'\s+', '', source)
    return re.sub(r'([_^])([A-Za-z0-9])', r'\1{\2}', source)


def compare_docx_math(expected, actual):
    left = [n['c'] for _, n in paper_spine.formulas(expected)]
    right = [n['c'] for _, n in paper_spine.formulas(actual)]
    if len(left) != len(right):
        raise ValueError("DOCX formula occurrence count changed")
    differences = []
    for i, (a, b) in enumerate(zip(left, right), 1):
        if a[0] != b[0] or math_tokens(a[1]) != math_tokens(b[1]):
            raise ValueError(f"DOCX math mismatch at {i}: {a!r} / {b!r}")
        if paper_spine.normalized(a[1]) != paper_spine.normalized(b[1]):
            differences.append({'occurrence': i, 'source_tex': a[1], 'docx_roundtrip_tex': b[1]})
    return {'occurrences': len(left), 'typesetting_differences': differences,
            'normalizations': 'Whitespace; single-token script braces; arrow/inequality/bracket aliases; delimiter sizing; math spacing; square end-proof glyph; font wrappers for five explicitly named identifiers. No arithmetic, operand-order, or grouping rewrite.',
            'scope': 'Token agreement under listed typesetting normalizations; not symbolic proof or visual glyph equivalence.'}


def build():
    checked = paper_spine.check(ROOT)
    md = paper_spine.manuscript(ROOT)
    rows, body = paper_spine.header_body(md.read_text(encoding="utf-8"))
    source = "\n\n".join([rows[0], *rows[1:], body])
    with tempfile.TemporaryDirectory(prefix="institutions-docx-") as directory:
        target = Path(directory) / "paper.docx"
        result = subprocess.run(["pandoc", "--sandbox", "-f", paper_spine.READER,
                                 "-t", "docx", "-o", str(target)], input=source,
                                text=True, encoding="utf-8", capture_output=True, timeout=120)
        if result.returncode:
            raise ValueError(result.stderr)
        result = subprocess.run(["pandoc", "--sandbox", "-f", "docx", "-t", "json", str(target)],
                                text=True, encoding="utf-8", capture_output=True, timeout=120)
        if result.returncode:
            raise ValueError(result.stderr)
        comparison = compare_docx_math(checked["ast"], json.loads(result.stdout))
        data = target.read_bytes()
    output = md.with_suffix(".docx")
    output.write_bytes(data)
    receipt = {"schema": "institutions.docx.v1", "manuscript_sha256": checked["manuscript_sha256"],
               "artifact": output.name, "sha256": hashlib.sha256(data).hexdigest(),
               "builder_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               "ordered_math_roundtrip": "PASS_under_listed_typesetting_normalizations", **comparison}
    (ROOT / "docs/docx_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print("PASS: DOCX built; all math occurrences agree under documented typesetting normalizations")


if __name__ == "__main__":
    build()

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/check_contract.py.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/check_contract.py`
- sha256: `d0566434037bfc703ba6de65ebfa1b6b206ba60b619650b18fba5a8a2e3f3a0d`
- words: 117

```python
#!/usr/bin/env python3
"""Inspect the proposed example packet; this is not an authorization verifier."""
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[1]


def check() -> None:
    packet = yaml.safe_load((ROOT / "contracts/anomalon_institutional_reasoning.contract.yaml").read_text(encoding="utf-8"))
    if packet.get("schema_name") != "InstitutionalComparisonPacket":
        raise ValueError("Unexpected contract schema")
    if packet.get("AuthorityEffect") != "None" or packet.get("example_only") is not True:
        raise ValueError("Expected an example with no authority effect")
    def fields(value, key):
        if isinstance(value, dict):
            for k, v in value.items():
                if k == key:
                    yield v
                yield from fields(v, key)
        elif isinstance(value, list):
            for v in value:
                yield from fields(v, key)
    permissions = list(fields(packet, "execution_permitted"))
    if permissions != [False]:
        raise ValueError("Example must carry exactly one execution_permitted: false")
    print("PASS: parsed proposed contract; example_only=true; no execution permission")


if __name__ == "__main__":
    check()

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/replay_lean_axiom_census.py.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/replay_lean_axiom_census.py`
- sha256: `b267fe4bf69b9e01e2888349b157768d32ebe4495cb23c6bcacd7306efb750dd`
- words: 621

```python
#!/usr/bin/env python3
"""Source-covered named theorem census. Generated declarations have a separate audit."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

WHITELIST = {"propext", "Quot.sound", "Classical.choice"}
ROW = re.compile(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])$")


def strip_comments(text):
    result = []
    i = depth = 0
    string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i): depth += 1; i += 2
            elif text.startswith('-/', i): depth -= 1; i += 2
            else:
                if text[i] == '\n': result.append('\n')
                i += 1
        elif string:
            result.append(text[i])
            if text[i] == '\\' and i + 1 < len(text):
                result.append(text[i + 1]); i += 2
            else:
                if text[i] == '"': string = False
                i += 1
        elif text.startswith('/-', i): depth = 1; result.append(' '); i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            result.append(text[i])
            if text[i] == '"': string = True
            i += 1
    if depth or string: raise ValueError('Unterminated comment or string')
    return ''.join(result)


def theorem_names(root):
    names = []
    for path in sorted((root / 'lean4').glob('*.lean')):
        if path.stem in {'Census', 'FullCensus', 'lakefile'}: continue
        text = strip_comments(path.read_text(encoding='utf-8'))
        if re.search(r'\b(sorry|admit)\b|^\s*(?:unsafe\s+)?axiom\s+', text, re.M):
            raise ValueError(f'Unfinished proof or custom axiom in {path.name}')
        namespaces = re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$', text, re.M)
        theorems = re.findall(r'^theorem ([A-Za-z0-9_]+)\b', text, re.M)
        if theorems and len(namespaces) != 1:
            raise ValueError(f'Unsupported namespace layout in {path.name}')
        names.extend(f'{namespaces[0]}.{name}' for name in theorems)
    if not names or len(names) != len(set(names)): raise ValueError('Empty or duplicate theorem coverage')
    return names


def rows(text):
    text = re.sub(r'(depends on axioms: \[)([^\]]*)(\])',
                  lambda m: m[1] + ' '.join(m[2].split()) + m[3], text)
    result = []
    for line in text.splitlines():
        match = ROW.fullmatch(line)
        if match:
            axioms = frozenset(a.strip() for a in (match[2] or '').split(',') if a.strip())
            if not axioms <= WHITELIST: raise ValueError(f'Unapproved axiom: {line}')
            result.append((match[1], axioms))
    return result


def run(lean, args):
    proc = subprocess.run(['lake', *args], cwd=lean, text=True, encoding='utf-8',
                          capture_output=True, timeout=600)
    if proc.returncode: raise ValueError(proc.stdout + proc.stderr)
    return proc.stdout


def input_hashes(root):
    paths = [p for p in (root / 'lean4').glob('*.lean') if p.stem not in {'Census', 'FullCensus'}]
    paths += [root / p for p in ['lean4/lean-toolchain', 'lean4/lake-manifest.json',
        'tools/replay_lean_axiom_census.py', 'tools/replay_full_axiom_census.py']]
    return {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}


def audit(root, write=False, replay=False):
    names = theorem_names(root)
    bound = input_hashes(root)
    binding = root / 'lean4/source_hashes.json'
    if not write and json.loads(binding.read_text(encoding='utf-8')) != bound:
        raise ValueError('LEAN_SOURCE_CHANGED: current inputs differ from the audited source map')
    lean = root / 'lean4'
    census = lean / 'Census.lean'
    report = lean / 'axiom_report.txt'
    expected_source = '-- All explicitly named theorems in the proof modules.\nimport Core\n\n'
    expected_source += ''.join(f'#print axioms {name}\n' for name in names)
    if write: census.write_text(expected_source, encoding='utf-8')
    elif census.read_text(encoding='utf-8') != expected_source:
        raise ValueError('Census coverage differs from source theorem inventory')
    if write or replay:
        run(lean, ['build'])
        actual = rows(run(lean, ['env', 'lean', 'Census.lean']))
        if [name for name, _ in actual] != names: raise ValueError('Lean coverage differs from source')
        if write:
            out = ['Named theorem axiom census', f'Declarations listed: {len(actual)}',
                   f'Declarations with no axioms: {sum(not a for _, a in actual)}',
                   f'Declarations with axiom dependencies: {sum(bool(a) for _, a in actual)}',
                   'Approved axioms: propext, Quot.sound, Classical.choice', '']
            for name, axioms in actual:
                out.append(f"'{name}' depends on axioms: [{', '.join(sorted(axioms))}]" if axioms
                           else f"'{name}' does not depend on any axioms")
            report.write_text('\n'.join(out) + '\n', encoding='utf-8')
        elif rows(report.read_text(encoding='utf-8')) != actual:
            raise ValueError('Stored report differs from current Lean output')
    expected = rows(report.read_text(encoding='utf-8'))
    if [name for name, _ in expected] != names: raise ValueError('Report omits source theorems')
    if input_hashes(root) != bound:
        raise ValueError('LEAN_SOURCE_CHANGED during census collection')
    if write:
        binding.write_text(json.dumps(bound, indent=2) + '\n', encoding='utf-8')
    print(f'PASS: {len(names)} named theorems, complete source coverage, approved axioms only')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--write', action='store_true')
    group.add_argument('--replay', action='store_true')
    group.add_argument('--check', action='store_true')
    parser.add_argument('package_path', nargs='?', type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    try: audit(args.package_path.resolve(), args.write, args.replay)
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        print(f'FAIL: {exc}')
        raise SystemExit(1)

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/replay_notebook.py.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/replay_notebook.py`
- sha256: `0872e0e83bf2b4ffa6b9c66e548c96b57df25a3c7263ac4a6a4a85d8c0fbfe14`
- words: 63

```python
#!/usr/bin/env python3
"""Execute the notebook in memory; never rewrite the deposited source."""
from pathlib import Path
import nbformat
from nbclient import NotebookClient

ROOT = Path(__file__).resolve().parents[1]
path = ROOT / "jupyter_notebooks/000_institutions_that_can_know_walkthrough.ipynb"
original = path.read_bytes()
notebook = nbformat.reads(original.decode("utf-8"), as_version=4)
NotebookClient(notebook, timeout=120, kernel_name="python3",
               resources={"metadata": {"path": str(ROOT)}}).execute()
if path.read_bytes() != original:
    raise ValueError("Deposited notebook changed during replay")
print("PASS: all four notebook code cells executed; deposited notebook unchanged")

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/run_checks.py.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/run_checks.py`
- sha256: `2b45943909b5f79cd03f15de4f8683d627350d7d4442ede429704714446477a3`
- words: 141

```python
#!/usr/bin/env python3
"""Run the unmodified supplied finite tests with package-local imports."""
from pathlib import Path
import argparse
import hashlib
import json
import platform
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]


def run(output: Path | None = None) -> int:
    sys.path.insert(0, str(ROOT / "code"))
    bound = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
             for p in [ROOT / "code/institutional_reasoning.py",
                       ROOT / "code/tests/test_institutional_reasoning.py"]}
    suite = unittest.defaultTestLoader.discover(str(ROOT / "code/tests"))
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    success = result.wasSuccessful() and result.testsRun == 17
    if output:
        if output.exists():
            raise ValueError("Refusing to replace an existing execution receipt")
        output.write_text(json.dumps({
            "schema": "institutions.finite-checks.v1", "python": platform.python_version(),
            "tests_run": result.testsRun, "success": success, "source_hashes": bound,
            "exhaustive_cases": {"recoverability": 216, "side_information": 216},
            "scope": "Exact finite synthetic cases. No Python-to-Lean refinement or live council experiment."
        }, indent=2) + "\n", encoding="utf-8")
    return 0 if success else 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, help="Write a new receipt explicitly")
    args = parser.parse_args()
    raise SystemExit(run(args.receipt))

```

## `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/verify_package.py.md`

- original: `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/tools/verify_package.py`
- sha256: `9ce703adcd0918e345fdc333e89082665cc12625a49e75fe72db1f8348bbc4a2`
- words: 374

```python
#!/usr/bin/env python3
"""Read-only verification; requested replay profiles fail on missing dependencies."""
from pathlib import Path
import argparse
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
from rebuild_release import read_manifest, safe_file, sha256_file, validate, current_entries
from replay_lean_axiom_census import audit


def verify_hashes():
    entries = read_manifest(ROOT / "MANIFEST.sha256", ROOT)
    sums = read_manifest(ROOT / "SHA256SUMS", ROOT)
    if dict(sums) != dict(entries + [("MANIFEST.sha256", sha256_file(ROOT / "MANIFEST.sha256"))]):
        raise ValueError("SHA256SUMS differs from manifest plus its digest")
    if dict(current_entries(ROOT)) != dict(entries):
        raise ValueError("Release membership or payload differs from manifest")
    for relative, expected in sums:
        if sha256_file(safe_file(ROOT, relative)) != expected:
            raise ValueError(f"Sealed byte mismatch: {relative}")
    return {name: digest for name, digest in sums}


def run(*args):
    result = subprocess.run([sys.executable, *args], cwd=ROOT, timeout=1800)
    if result.returncode:
        raise ValueError(f"Requested replay failed: {' '.join(args)}")


def binding_checks():
    custody = json.loads((ROOT / "docs/source_custody.json").read_text(encoding="utf-8"))
    for name, relative in {
        "institutional_reasoning.py": "code/institutional_reasoning.py",
        "test_institutional_reasoning.py": "code/tests/test_institutional_reasoning.py",
        "anomalon_institutional_reasoning.contract.yaml": "contracts/anomalon_institutional_reasoning.contract.yaml",
        "source_register.json": "docs/supplied_source_register.json",
    }.items():
        if sha256_file(ROOT / relative) != custody["supplied_files"][name]:
            raise ValueError(f"Unchanged supplied artifact drift: {relative}")
    execution = json.loads((ROOT / "docs/python_execution.json").read_text(encoding="utf-8"))
    if execution["success"] is not True or execution["tests_run"] != 17:
        raise ValueError("Unexpected finite execution receipt")
    for name, digest in execution["source_hashes"].items():
        if sha256_file(safe_file(ROOT, name)) != digest:
            raise ValueError(f"Execution source binding drift: {name}")
    receipt = json.loads((ROOT / "docs/render_receipt.json").read_text(encoding="utf-8"))
    for name, digest in receipt["artifacts"].items():
        if sha256_file(safe_file(ROOT, name)) != digest:
            raise ValueError(f"Rendered artifact drift: {name}")
    for key, name in {
        "spine_sha256": "institutions_that_can_know_math_spine.md",
        "registry_sha256": "institutions_that_can_know_math_spine.json",
        "preamble_sha256": "scripts/obstruction-preamble.tex",
        "builder_sha256": "scripts/paper_spine.py",
    }.items():
        if sha256_file(ROOT / name) != receipt[key]:
            raise ValueError(f"Render input drift: {name}")
    docx = json.loads((ROOT / "docs/docx_receipt.json").read_text(encoding="utf-8"))
    if (docx["manuscript_sha256"] != receipt["manuscript_sha256"] or
        sha256_file(safe_file(ROOT, docx["artifact"])) != docx["sha256"] or
        sha256_file(ROOT / "tools/build_docx.py") != docx["builder_sha256"]):
        raise ValueError("DOCX source/artifact binding drift")
    metadata = json.loads((ROOT / "zenodo_metadata.json").read_text(encoding="utf-8"))
    if (metadata["version"], metadata["publication_date"]) != ("0.1.0", "2026-10-23"):
        raise ValueError("Unexpected edition identity; update verifier deliberately for a new edition")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["test", "lean", "contract", "notebook", "documents", "archive"]:
        parser.add_argument("--" + name, action="store_true")
    args = parser.parse_args()
    try:
        sealed = verify_hashes()
        binding_checks()
        audit(ROOT, replay=args.lean)
        if args.test:
            run("tools/run_checks.py")
        if args.contract:
            run("tools/check_contract.py")
        if args.notebook:
            run("tools/replay_notebook.py")
        if args.lean:
            run("tools/replay_full_axiom_census.py", "--check")
        if args.documents:
            run("scripts/paper_spine.py", "verify")
        if args.archive:
            errors = validate(ROOT)
            if errors:
                raise ValueError("; ".join(errors))
        if verify_hashes() != sealed:
            raise ValueError("Sealed inputs changed during verification")
        print(f"PASS: {len(sealed)} sealed entries unchanged; bindings and requested profiles verified")
        return 0
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
        print(f"FAIL: {error}")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

```
