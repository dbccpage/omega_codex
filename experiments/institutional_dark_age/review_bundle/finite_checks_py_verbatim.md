# Verbatim Copy of `finite_checks.py` from Original Review Bundle

- **Original File Name:** `finite_checks.py`
- **SHA-256:** `abe9391c01bc3d2557185354bbeb5cae6c2aa655f1087943ae7939f6c815544c`
- **Raw Executable Copy (git-ignored):** `experiments/institutional_dark_age/runs/python_replays/finite_checks.py`
- **Zero-Python Repository Policy:** Per `omega_codex` M12 retirement rules (`test_snf_retirement_m12.rs`), Python source files are not committed outside `atlas/archive/`; Rust exact slice-safe replacements live in `code/cognitive_warfare/src/institutional_dark_age.rs` (`factors_checked`, `fiber_constant_checked`, `find_210_chain_size`).

```python
#!/usr/bin/env python3
"""Exact, finite checks for the Dark-Age institutional review dossier.

Uses only the Python standard library. No empirical or institutional facts
are inferred from these finite enumerations.
"""
import itertools
import json
from pathlib import Path


def fiber_constant(report, question, scope=None):
    h = range(len(report)) if scope is None else scope
    return all(report[x] != report[y] or question[x] == question[y]
               for x in h for y in h)


def factors(earlier, later):
    return all(earlier[x] != earlier[y] or later[x] == later[y]
               for x in range(len(earlier)) for y in range(len(earlier)))


def canonical_partitions(n):
    """Enumerate equality-patterns (partitions) of an n-element carrier."""
    out = set()
    for labels in itertools.product(range(n), repeat=n):
        renaming, codes = {}, []
        for x in labels:
            if x not in renaming:
                renaming[x] = len(renaming)
            codes.append(renaming[x])
        out.add(tuple(codes))
    return sorted(out)


def recoverable_count(r, questions):
    return sum(fiber_constant(r, q) for q in questions)


def find_chain(n):
    maps = canonical_partitions(n)
    questions = [q for q in itertools.product((0, 1), repeat=n)
                 if len(set(q)) == 2]
    for q_a, q_b in itertools.permutations(questions, 2):
        family = (q_a, q_b)
        for r1, r2, r3 in itertools.product(maps, repeat=3):
            if factors(r1, r2) and factors(r2, r3):
                cap = [recoverable_count(r, family) for r in (r1, r2, r3)]
                if cap == [2, 1, 0]:
                    return {'size': n, 'questions': family,
                            'maps': (r1, r2, r3), 'capacities': cap}
    return None


def main():
    n3 = {'H': [0, 1, 2],
          'q_A': [1, 0, 0],
          'q_B': [0, 1, 0],
          'r1': [0, 1, 2],
          'r2': [1, 0, 0],
          'r3': [0, 0, 0]}
    maps = [n3[k] for k in ('r1', 'r2', 'r3')]
    questions = [n3[k] for k in ('q_A', 'q_B')]
    caps = [recoverable_count(m, questions) for m in maps]
    assert caps == [2, 1, 0], caps
    assert factors(maps[0], maps[1]) and factors(maps[1], maps[2])

    # The putative high-bit -> parity chain does not factor.
    high = [0, 0, 1, 1]
    parity = [0, 1, 0, 1]
    assert not factors(high, parity)
    bad_pair = next((i, j) for i in range(4) for j in range(4)
                    if high[i] == high[j] and parity[i] != parity[j])

    # Neither one- nor two-history carriers admit a 2,1,0 chain for a fixed
    # family of two distinct nonconstant Boolean questions.
    minimality = {str(n): find_chain(n) for n in (1, 2, 3)}
    assert minimality['1'] is None and minimality['2'] is None
    assert minimality['3'] is not None

    # A self-selected singleton scope can mask a split fiber.
    const_report = [1, 1]
    opposite_target = [1, 0]
    assert fiber_constant(const_report, opposite_target, (0,))
    assert not fiber_constant(const_report, opposite_target, (0, 1))

    # When the entire earlier report remains publicly available, subsequent
    # publication cannot destroy its ability to answer either fixed question.
    cumulative_public = [(maps[0][h], maps[1][h], maps[2][h]) for h in range(3)]
    assert all(fiber_constant(cumulative_public, q) for q in questions)

    # At r2, q_B is lost, but one admissible q_B probe resolves the split;
    # a redundant q_A probe cannot.
    q_a, q_b = questions
    retained_with_redun = [(maps[1][h], q_a[h]) for h in range(3)]
    retained_with_probe = [(maps[1][h], q_b[h]) for h in range(3)]
    assert not fiber_constant(retained_with_redun, q_b)
    assert fiber_constant(retained_with_probe, q_b)

    # Grok's proposed initial conjunctive claim qA AND qB has no supporting
    # history at all on the three-state carrier.
    assert not any(q_a[h] and q_b[h] for h in range(3))

    receipt = {
        'evidence_type': 'CHECKED_EXACT_FINITE_PYTHON',
        'carrier_three': n3,
        'recoverable_question_counts': caps,
        'genuine_composition': True,
        'highbit_parity_composition_false': True,
        'counterexample_pair_to_factorization': bad_pair,
        'searched_partition_carrier_sizes': {k: v is not None for k,v in minimality.items()},
        'minimality_scope': 'fixed two distinct nonconstant binary target questions; deterministic report postcomposition; three successive retained maps',
        'self_selected_singleton_masks_split': True,
        'public_initial_identity_preserves_targets_if_cumulative': True,
        'qB_probe_resolves_r2_split': True,
        'qA_probe_redundant_for_qB': True,
        'qA_and_qB_conjunction_unrealizable_in_H': True,
        'limits': 'No proof of historical decline, no model of actual knowledge, no runtime institutional correction verification.'
    }
    here = Path(__file__).parent
    (here / 'finite_checks_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf8')
    print(json.dumps(receipt, indent=2))

if __name__ == '__main__':
    main()
```