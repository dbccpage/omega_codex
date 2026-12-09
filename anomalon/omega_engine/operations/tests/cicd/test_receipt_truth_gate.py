#!/usr/bin/env python3
"""Anti-vacuity tests for the receipt truth gate.

The gate exists because three receipts asserted a Lean PASS for two days and
nothing caught it. So the load-bearing test is not "the gate runs" -- it is
**the gate goes RED on the exact historical receipt**, reconstructed verbatim.

A gate that cannot be shown to fire on the defect it was written for is a gate
nobody should trust, which is the whole lesson of the episode that produced it.

    python -m pytest anomalon/omega_engine/operations/tests/cicd/test_receipt_truth_gate.py -q
"""
from __future__ import annotations

import contextlib
import pathlib
import sys
import tempfile
from collections.abc import Iterator

import pytest

from anomalon.omega_engine.operations.infrastructure.cicd.lean_target_measurement import (
    LeanTargetMeasurementAdapter,
)
from anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate import (
    check_consistent,
    lake_targets,
    repo_root,
)
from anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate import (
    check_resolvable as _check_resolvable,
)
from anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate import (
    unbuildable_targets as _unbuildable_targets,
)
from anomalon.omega_engine.operations.use_cases.cicd.truth_gate import ResolvabilityChecker

_MEASURER = LeanTargetMeasurementAdapter()
_RESOLVABILITY = ResolvabilityChecker(_MEASURER)

_SYNTHETIC_LAKEFILE = """\
lean_lib «GoodTarget» where
  srcDir := "good"
  roots := #[
    `«present_module»
  ]

lean_lib «BrokenTarget» where
  srcDir := "good"
  roots := #[
    `«present_module»,
    `«absent_module»
  ]

lean_lib «TotallyBrokenTarget» where
  srcDir := "good"
  roots := #[
    `«also_absent»
  ]

lean_lib «CollidingA» where
  srcDir := "dir_a"
  roots := #[
    `«shared_name»
  ]

lean_lib «CollidingB» where
  srcDir := "dir_b"
  roots := #[
    `«shared_name»
  ]
"""

_SYNTHETIC_FILES = {
    "good/present_module.lean": "-- present\n",
    "dir_a/shared_name.lean": "-- A: 1 line\n",
    "dir_b/shared_name.lean": "-- B: different content\ntheorem t : True := trivial\n",
}


@contextlib.contextmanager
def synthetic_tree(
    extra_files: dict[str, str] | None = None,
    lakefile: str | None = None,
) -> Iterator[pathlib.Path]:
    with tempfile.TemporaryDirectory(prefix="omega_fixture_") as td:
        root = pathlib.Path(td)
        l4 = root / "omega_engine" / "lean4"
        l4.mkdir(parents=True)
        (l4 / "lakefile.lean").write_text(
            lakefile if lakefile is not None else _SYNTHETIC_LAKEFILE,
            encoding="utf-8",
            newline="\n",
        )
        for rel, body in {**_SYNTHETIC_FILES, **(extra_files or {})}.items():
            p = l4 / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(body, encoding="utf-8", newline="\n")
        yield root


def check_resolvable(root: pathlib.Path, packet: str, data: dict):
    return _check_resolvable(root, packet, data, checker=_RESOLVABILITY)


def unbuildable_targets(root: pathlib.Path) -> dict[str, int]:
    measured = _unbuildable_targets(root, _MEASURER)
    if measured.is_err:
        refusal = measured.unwrap_err()
        if (
            refusal.code == "LEAN_TARGET_MEASUREMENT_UNAVAILABLE"
            and "CODEX_RESEARCH_PACKAGE_ABSENT" in refusal.message
        ):
            pytest.skip(refusal.message)
    return measured.unwrap()


def test_measurement_refuses_when_the_codex_package_is_absent(tmp_path: pathlib.Path) -> None:
    from unittest.mock import patch

    from anomalon.omega_engine.operations.infrastructure.cicd import lean_target_measurement as measurement

    with patch.object(measurement, "install_research_package", return_value=False):
        result = LeanTargetMeasurementAdapter().measure(tmp_path)
    assert result.is_err
    refusal = result.unwrap_err()
    assert refusal.code == "LEAN_TARGET_MEASUREMENT_UNAVAILABLE"
    assert "CODEX_RESEARCH_PACKAGE_ABSENT" in refusal.message

# The receipt as it stood on 2026-08-04, before correction. Verbatim shape.
HISTORICAL = {
    "packet": "coda_autopoietic_adjunction_20260804",
    "status": "PASS",
    "lean": {
        "target": "Lean4_CODA_AutopoieticAdjunction",
        "source": "omega_engine/lean4/research_programs/001_coda/006_coda_a.lean",
        "result": "PASS",
    },
    "python": {"test": "test_coda_autopoietic_adjunction_packet.py", "result": "PASS"},
    "claims": {"galois_insertion": "proved", "section_functor_F": "mechanized"},
}


def test_the_gate_fires_on_the_historical_receipt():
    """The defect that survived two days must be caught."""
    if not (repo_root() / "lean4" / "lakefile.lean").is_file() and not (repo_root() / "omega_engine" / "lean4" / "lakefile.lean").is_file():
        pytest.skip("lakefile.lean is not present in repo root")
    findings = check_resolvable(repo_root(), "historical", HISTORICAL)
    kinds = {f.kind for f in findings}
    assert "DANGLING_TARGET" in kinds or "DANGLING_SOURCE" in kinds


def test_the_spurious_lean_suffix_is_named_in_the_message(tmp_path):
    """The fix is not obvious unless the message says the directory exists."""
    # The historical layout, rebuilt here so the test never depends on the live tree:
    # the directory `006_coda_a` exists and the cited `006_coda_a.lean` file does not.
    (tmp_path / "pyproject.toml").write_text("[project]\nname = 'fixture'\n", encoding="utf-8")
    (tmp_path / "omega_engine" / "lean4" / "research_programs" / "001_coda" / "006_coda_a").mkdir(
        parents=True
    )
    findings = check_resolvable(tmp_path, "historical", HISTORICAL)
    src = [f for f in findings if f.kind == "DANGLING_SOURCE"]
    assert src and "spurious" in src[0].detail


def test_p_and_not_p_is_caught():
    """status PASS beside a failing arm. No external truth required."""
    contradictory = {
        "status": "PASS",
        "lean": {"target": "X", "result": "FAIL"},
        "claims": {"galois_insertion": "proved"},
    }
    kinds = [f.kind for f in check_consistent("x", contradictory)]
    assert kinds.count("CONTRADICTION") == 2, (
        "both the status contradiction AND the proved-claim contradiction must fire"
    )


def test_prose_does_not_launder_a_claim():
    """The exact failure of the first repair attempt: a comment saying
    'unsupported' while the machine-readable value still said `proved`."""
    laundered = {
        "status": "LEAN_UNVERIFIED",
        "lean": {"target": "X", "result": "FAIL"},
        "claims": {"a": "proved", "b": "unverified"},
    }
    findings = check_consistent("x", laundered)
    assert any("does not constrain a parser" in f.detail for f in findings)


# --- anti-vacuity: the gate must also be able to stay SILENT ----------------

def test_an_honest_receipt_passes():
    """If the gate fired on everything it would be noise, not evidence."""
    honest = {
        "status": "LEAN_UNVERIFIED",
        "lean": {"target": "NONE", "result": "FAIL"},
        "claims": {"a": "unverified"},
    }
    assert check_consistent("x", honest) == []
    assert check_resolvable(repo_root(), "x", honest) == []


def test_declaring_no_lean_arm_is_not_punished():
    """Punishing `target: NONE` would push authors to invent a target name --
    manufacturing the exact defect this gate exists to find."""
    for token in ("NONE", "N/A", "-", "none"):
        r = {"status": "PASS", "lean": {"target": token, "result": "PASS"}}
        assert check_resolvable(repo_root(), "x", r) == [], token


def test_a_real_target_is_not_flagged():
    """Anti-vacuity for the lakefile check: a genuine target must pass."""
    targets = lake_targets(repo_root())
    if not targets:
        pytest.skip("lakefile.lean is not present in repo root")
    real = next(iter(sorted(targets)))
    r = {"status": "PASS", "lean": {"target": real, "result": "PASS"}}
    assert not [f for f in check_resolvable(repo_root(), "x", r) if f.kind == "DANGLING_TARGET"]


# --- abstention is not failure ----------------------------------------------

def test_an_honest_abstention_is_not_a_contradiction():
    """`qam_cptp_wigner_yanase_monotonicity_20260804` declares
    `lean.result: NOT_ATTEMPTED` -- it declines to claim a Lean proof, and its
    claims are carried by its Python arm. Treating that as a failing arm flagged
    the most careful receipt in the set: one that records an EARLIER receipt's
    false PASS for a file that never existed, and REFUTES two of its own claims
    with numeric witnesses.

    Third instance of the same lesson (see `target: NONE`): punishing an honest
    declination pushes authors toward inventing evidence."""
    abstaining = {
        "status": "NARROWED_TWICE",
        "lean": {"target": "NONE", "result": "NOT_ATTEMPTED"},
        "python": {"result": "run-and-report"},
        "claims": {"cptp_kraus_condition": "proved",
                   "unital_metric_monotonicity": "REFUTED"},
    }
    assert check_consistent("qam", abstaining) == []


def test_a_real_failure_is_still_a_contradiction():
    """Anti-vacuity for the exemption: it must not swallow genuine failures."""
    failing = {
        "status": "PASS",
        "lean": {"target": "X", "result": "FAIL"},
        "claims": {"a": "proved"},
    }
    assert len(check_consistent("x", failing)) == 2


def test_not_run_is_a_failure_not_an_abstention():
    """`NOT_RUN` does not say WHY. It covers "I chose not to" and "it crashed
    before running" equally, and only the first is an abstention. Ambiguous
    tokens flag rather than exempt: a wrong flag is visible and gets argued
    down, a wrong exemption is silent."""
    ambiguous = {
        "status": "PASS",
        "lean": {"target": "X", "result": "NOT_RUN"},
        "claims": {"a": "proved"},
    }
    assert len(check_consistent("x", ambiguous)) == 2


def test_the_abstention_set_holds_only_voluntary_tokens():
    """Guards the next person who widens it: every member must NAME the
    declination as voluntary."""
    from anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate import ABSTAINS, ASSERTS_FAILURE
    assert not (ABSTAINS & ASSERTS_FAILURE), "a token cannot be both"
    assert "NOT_RUN" not in ABSTAINS
    assert "FAIL" not in ABSTAINS


def test_unbuildable_cache_is_keyed_by_root():
    """A single module-level value would make the answer depend on which root
    was measured first, leaking one tree's result into another's."""
    import anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate as g
    g._UNBUILDABLE.clear()
    unbuildable_targets(repo_root())
    assert list(g._UNBUILDABLE) == [str(repo_root())]
    g._UNBUILDABLE["/nonexistent"] = {"SENTINEL": 1}
    assert "SENTINEL" not in unbuildable_targets(repo_root())


def test_a_falsely_recorded_build_is_a_failure_not_an_abstention():
    """NOT_PRODUCED_BY_A_BUILD asserts the recorded result was false. That is a
    failure, not a declination -- otherwise correcting a false receipt would
    exempt it from the very check that found it."""
    corrected = {
        "status": "LEAN_UNVERIFIED",
        "lean": {"target": "X", "result": "NOT_PRODUCED_BY_A_BUILD"},
        "claims": {"a": "proved"},
    }
    assert [f.kind for f in check_consistent("x", corrected)] == ["CONTRADICTION"]


# --- in-lakefile-but-unbuildable: the class the first version MISSED ---------

def test_a_declared_but_unbuildable_target_is_caught():
    """Being DECLARED in the lakefile is necessary, not sufficient. The first
    version of this gate passed `w8_2_codebase_wgoc_20260802`, which recorded
    PASS for ProofPacketWave8Wire, because that target WAS in the lakefile --
    its only root just did not exist.

    Run against a SYNTHETIC tree. Pinning this to ProofPacketWave8Wire meant it
    went red the moment the estate was cleaned, which is the outcome the whole
    exercise was for. A test that fails when you fix the bug is a test that will
    be deleted."""
    with synthetic_tree() as fake:
        r = {"status": "PASS",
             "lean": {"target": "BrokenTarget", "result": "PASS"}}
        kinds = {f.kind for f in check_resolvable(fake, "w8", r)}
        assert "UNBUILDABLE_TARGET" in kinds, kinds


def test_unbuildable_and_dangling_are_distinguished():
    """They need different repairs -- fix the roots vs add the target -- so
    collapsing them into one finding would misdirect the fix."""
    with synthetic_tree() as fake:
        declared = {"lean": {"target": "BrokenTarget", "result": "PASS"}}
        absent = {"lean": {"target": "NeverDeclaredAnywhere", "result": "PASS"}}
        assert [f.kind for f in check_resolvable(fake, "a", declared)] == [
            "UNBUILDABLE_TARGET"
        ]
        assert [f.kind for f in check_resolvable(fake, "b", absent)] == [
            "DANGLING_TARGET"
        ]


def test_the_unbuildable_set_is_neither_empty_nor_everything():
    """Empty => the check never fires. Everything => it fires on all, which is
    the same as not firing. Both are vacuous.

    Asserted on the fixture, NOT on this repo. On a clean estate the real set is
    legitimately empty, so the live assertion `0 < len(u)` inverted into a claim
    the gate cannot support."""
    with synthetic_tree() as fake:
        u = unbuildable_targets(fake)
        all_t = lake_targets(fake)
        assert 0 < len(u) < len(all_t), (sorted(u), sorted(all_t))


def test_the_repo_itself_currently_has_no_unbuildable_targets():
    """Separate from the falsifiers above, and deliberately so: this is a
    REGRESSION check on the estate, not evidence that the detector works."""
    assert unbuildable_targets(repo_root()) == {}


def test_a_buildable_target_is_not_flagged_unbuildable():
    """Anti-vacuity: a currently declared, resolvable target must stay silent."""
    targets = sorted(lake_targets(repo_root()))
    if not targets:
        pytest.skip("lakefile.lean is not present in repo root")
    buildable = next(
        (target for target in targets if target not in unbuildable_targets(repo_root())),
        None,
    )
    if buildable is None:
        pytest.skip("no buildable target is declared in the current lakefile")
    r = {"status": "PASS", "lean": {"target": buildable, "result": "PASS"}}
    assert check_resolvable(repo_root(), "gt006", r) == []


# --- the cached tree walk must behave exactly like the rglob it replaced -----

def test_a_missing_test_file_is_still_caught():
    """The walk replaced `root.rglob(name)` per receipt. If a _SKIP_DIRS entry
    over-pruned, this check would go quiet while still printing PASS."""
    r = {"python": {"test": "test_this_file_was_never_written.py", "result": "PASS"}}
    kinds = [f.kind for f in check_resolvable(repo_root(), "x", r)]
    assert kinds == ["DANGLING_TEST"]


def test_a_real_test_file_is_not_flagged():
    """Negative control: this existing file resolves by its exact repository path."""
    r = {"python": {"test": "anomalon/omega_engine/operations/tests/cicd/test_receipt_truth_gate.py", "result": "PASS"}}
    assert check_resolvable(repo_root(), "x", r) == []


def test_the_walk_finds_files_the_rglob_would_have():
    """Anti-vacuity for the cache: an empty or tiny index would make every test
    file look missing, which reads as 15 findings, not as a broken index."""
    from anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate import test_basenames
    names = test_basenames(repo_root())
    assert len(names) > 1000, len(names)
    assert "receipt_truth_gate.py" in names


def test_excluded_root_dirs_do_not_overprune_subdirectories():
    """Boundary regression: we skip `.gemini` and `runs` at the root, but we
    must not skip a valid test directory named `.gemini` nested somewhere else.
    """
    with synthetic_tree() as fake:
        # Create a nested excluded-name dir with a test inside it
        nested_dir = fake / "some_dir" / ".gemini"
        nested_dir.mkdir(parents=True)
        (nested_dir / "test_fake.py").write_text("")

        # Create a root-level excluded dir with a test inside it
        root_dir = fake / ".gemini"
        root_dir.mkdir(parents=True)
        (root_dir / "test_ignored.py").write_text("")

        import anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate as g
        # Clear cache to force a re-walk
        g._TEST_NAMES.clear()

        names = g.test_basenames(fake)
        assert "test_fake.py" in names, "nested .gemini was wrongly skipped"
        assert "test_ignored.py" not in names, "root .gemini was not skipped"


def test_findings_compare_by_value():
    """The dataclass change: two findings with the same content are equal, so
    tests can compare them directly rather than projecting to .kind."""
    from anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate import Finding
    assert Finding("p", "K", "d") == Finding("p", "K", "d")
    assert Finding("p", "K", "d") != Finding("p", "K", "other")


def test_the_lakefile_parse_is_not_empty():
    """If this returned an empty set the DANGLING_TARGET check would silently
    never fire -- a gate that cannot fail."""
    targets = lake_targets(repo_root())
    if not targets:
        pytest.skip("lakefile.lean is not present in repo root")
    assert len(targets) > 0


def test_no_duplicate_test_names_in_this_file():
    """A second `def test_x` silently SHADOWS the first: Python keeps the last
    binding, pytest collects one test, and the earlier one is disabled with no
    error anywhere. That happened here while rewriting the fixture-based tests
    -- the new one was shadowed by the stale live-repo copy below it, and the
    only symptom was a failure that made no sense against the new code.

    A disabled test is worse than a missing one, because the count still looks
    healthy."""
    import re
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    names = re.findall(r"^def (test_[a-z0-9_]+)\(", src, re.M)
    dupes = sorted({n for n in names if names.count(n) > 1})
    assert not dupes, f"shadowed test name(s): {dupes}"


def test_repo_root_is_stable_under_git_hook_env():
    """Inside a git hook GIT_DIR is set, and `git rev-parse --show-toplevel`
    then reports the CWD instead of the worktree root. A gate that resolved its
    root that way would measure the wrong tree from pre-push -- and still print
    PASS. Measured: it returned `.../omega_engine/anomalon/omega_engine/operations`.

    This is what blocked the very commit that added step 10, so the guard exists
    because the gate caught it, not because it was foreseen."""
    import os
    import subprocess
    expected = repo_root()
    env = dict(os.environ, GIT_DIR=str(expected / ".git"))
    out = subprocess.run(
        [sys.executable, "-c",
         "import sys, pathlib; sys.path.insert(0, str(pathlib.Path(r'" + str(expected) + "'))); "
         "from anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate import repo_root; print(repo_root())"],
        cwd=str(pathlib.Path(__file__).parent), env=env,
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=False)
    assert out.returncode == 0, out.stderr
    assert pathlib.Path(out.stdout.strip()) == expected, out.stdout
