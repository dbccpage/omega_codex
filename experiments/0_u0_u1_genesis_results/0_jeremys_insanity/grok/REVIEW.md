# PR #1042 verification

AuthorityEffect: None.

- **Claim and status.** On Lean 4.33.0, all forty packet witnesses elaborate independently with warnings treated as errors. Their 102 named theorems were included in the dependency census. All forty standard-library Python examples exit successfully. This review checks the finite statements recorded by the packets.
- **Terms.** Each packet supplies its own definitions and data. Compile each `Witness.lean` independently because the files reuse names in `GrokCosmos`. The recorded KEEP, KILL and KEEP_AS_KILL labels describe the scope adopted by the original review. G06 retains its KILL for the mismatch between its prose and implementation.
- **Receipt.** The review started from `bae124a409efc9d0f9ab010e793826e65cf0a632`. Direct checks used `lean -DwarningAsError=true` from `leanprover/lean4:v4.33.0` and `python -B`. All 173 named theorems across the packets and the core primitive-difference source were checked. The three source hashes match [the deposit table](pd_sources/REVIEW.md). All eighteen section files occur verbatim and in order in `TOE.md`.
- **Countermodels and obstructed inferences.** G14 includes a negative integer multiplier that reverses the width inequality. G06's left-input comparison in prose differs from the Boolean inequality implemented in code. The stored replays establish their explicit finite statements. Wider claims remain on the terms recorded in the individual packets.
- **Provenance and open checks.** The local PostgreSQL packet lookup for TFQ-0581 failed because the localhost database refused the connection. The review instead read the committed card, the cited theorem at the same revision, and the [preserved covering-slice note](../../../../documentation/grok_passes/slice_1_tfq_0581_covering_bound.md). The external `omega_engine_operations` republication checklist package is unavailable in this environment. The two Mathlib-dependent source modules require their external imports before a compilation result can be reported for them.

## Dependency census

| Surface | Named theorems | Result |
| --- | ---: | --- |
| Forty packet witnesses | 102 | All compile. Ninety-nine have dependencies contained in `{propext, Quot.sound}`. |
| G24 `g24`, G25 `g25` and `g25_tuples_differ` | Included above | Each reports `{propext, Classical.choice, Quot.sound}`. |
| `pd_sources/primitive_difference.lean` | 71 | All compile with dependencies contained in `{propext, Quot.sound}`. |
| `primitive_difference_finite.lean` and `finite_cochain_complex.lean` | Outside the checked census | Require Mathlib. The cochain file also imports the two absent `lg006` modules listed in the deposit review. |

The G24/G25 dependencies follow from the pinned core's rational operations. Printing the dependencies of `Rat.add`, `Rat.div` and `Rat.normalize` reports `Classical.choice`. A source-token scan cannot establish the charter's original dependency target. That target remains unmet for those three declarations. The rational equalities and tuple inequality elaborate on the displayed dependency set.

## TFQ-0581 card

The active card now states the arithmetic consequence proved by `WitnessedDifference.WdpBatch6.thickened_affine_dyadic_covering_bound`. The cited theorem takes `N : Nat` and `cellWidth eps L : Int`.

```lean
theorem thickened_affine_dyadic_covering_bound (N : Nat) (cellWidth eps L : Int)
    (hwidth : cellWidth ≤ 2 * eps) (hcover : L ≤ (N : Int) * cellWidth)
    (hN : 0 ≤ (N : Int)) :
    L ≤ (N : Int) * (2 * eps)
```

The task is to derive a necessary length inequality for a supplied cover. The comparison class consists of the cell counts and integer parameters satisfying those displayed hypotheses. The cost measure is the supplied cell count `N`. The implication follows by multiplication by a nonnegative count and transitivity. Constructing a geometric cover and bounding a sufficient number of cells require further evidence. G14 independently replays this implication and its negative-factor control.

## Layout gate repair

The required derivation-layout check also found a stale active inventory. The reviewed tree has 11,401 tracked files and 1,920 folders under `dag/derivations`. The manifest now records that inventory. The filename check accepts the two standard Python package filenames `__init__.py` and `__main__.py` in nested folders. Six layout tests passed, including rejection of other double-underscore names and a package file at the derivation root.

Run `python -B -m unittest operations.dag.test_derivation_layout` from the repository root. For a sparse checkout, run `python -B -m operations.dag.derivation_layout check --revision HEAD` after committing to validate the sealed inventory.

## Reproduce the finite checks

From this directory, with the pinned Lean binary on `PATH`, run these commands.

```sh
for witness in team_*/proposals/G*/Witness.lean; do
  lean -DwarningAsError=true "$witness" || exit 1
done
for example in team_*/proposals/G*/example.py; do
  python -B "$example" || exit 1
done
lean -DwarningAsError=true pd_sources/primitive_difference.lean
```

For the packet census, append a print for every named theorem to a temporary copy. The following command checks that every print returned and permits the three recorded rational dependency exceptions.

```sh
python -B - <<'PY'
from pathlib import Path
import re
import subprocess
import tempfile

exceptions = {"G24.g24", "G25.g25", "G25.g25_tuples_differ"}
count = 0
with tempfile.TemporaryDirectory() as directory:
    for witness in sorted(Path(".").glob("team_*/proposals/G*/Witness.lean")):
        source = witness.read_text()
        names = re.findall(r"^theorem (\w+)", source, re.MULTILINE)
        packet = witness.parent.name
        probe = Path(directory) / (packet + ".lean")
        prints = "\n".join("#print axioms GrokCosmos." + name for name in names)
        probe.write_text(source + "\n" + prints + "\n")
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", str(probe)],
            capture_output=True, text=True, check=True,
        )
        reports = re.findall(
            r"'GrokCosmos\.(\w+)' (does not depend on any axioms|depends on axioms: \[([^\]]+)\])",
            result.stdout,
        )
        assert {name for name, _, _ in reports} == set(names)
        for name, _, dependencies in reports:
            allowed = {"propext", "Quot.sound"}
            if packet + "." + name in exceptions:
                allowed.add("Classical.choice")
            assert set(dependencies.replace(",", "").split()) <= allowed
        count += len(names)
print("Checked", count, "named packet theorems")
PY
```
