"""Falsification tests for Lean target resolution after the mechanization move."""

from __future__ import annotations

import ast
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.rop import Ok
from anomalon.omega_engine.research_papers.domain.mechanization import (
    BaselineComparison,
    CollisionReport,
    LakeLibSpec,
    TargetResolutionReport,
)
from anomalon.omega_engine.research_papers.use_cases.mechanization.io_result import io_result
from anomalon.omega_engine.research_papers.use_cases.mechanization.target_resolution.baseline import (
    BaselineManager,
)
from anomalon.omega_engine.research_papers.use_cases.mechanization.target_resolution.parser import (
    LakefileParser,
)


class _MemoryWorkspace:
    """In-memory LeanWorkspacePort. No disk, lake, or network."""

    def __init__(self, files: dict[str, str]) -> None:
        self._files = files

    def is_file(self, path: Path) -> bool:
        return path.as_posix() in self._files

    def is_dir(self, path: Path) -> bool:
        return False

    def read_text(self, path: Path) -> str:
        return self._files[path.as_posix()]

    def write_text(self, path: Path, text: str) -> None:
        self._files[path.as_posix()] = text


def _parser(files: dict[str, str]) -> LakefileParser:
    return LakefileParser(_MemoryWorkspace(files))


# INVARIANT: unresolvable target counts map str to exact int; bool is not an int.
# BREAK: unresolvable_targets={"Lib": True}.
# WITNESS: TypeError names the str-to-int contract and no report is built.
# MUTATION: change `type(count) is not int` to `not isinstance(count, int)` in _freeze_counts.
def test_bool_unresolvable_count_is_refused() -> None:
    """Class 2. A boolean count must not enter a target-resolution report."""

    with pytest.raises(TypeError, match="unresolvable target counts must map str to int"):
        TargetResolutionReport(unresolvable_targets={"Lib": True})  # type: ignore[dict-item]


# INVARIANT: lake lib roots are a sequence of strings, and a str is not that sequence.
# BREAK: roots="".
# WITNESS: TypeError names the roots sequence contract.
# MUTATION: delete `isinstance(self.roots, (str, bytes)) or` from the roots guard.
def test_string_roots_are_not_a_root_sequence() -> None:
    """Class 2. The empty string is a sequence of characters, not of module roots."""

    with pytest.raises(TypeError, match="lake lib roots must be a sequence of strings"):
        LakeLibSpec(name="Lib", src_dir=".", roots="")


# INVARIANT: an empty root sequence is a legal LakeLibSpec.
# BREAK: rejecting the empty tuple.
# WITNESS: roots is the empty tuple.
# MUTATION: add `or not roots` to the roots TypeError guard.
def test_empty_root_sequence_is_admitted() -> None:
    """Class 3. Zero roots is the closed empty bound, not an illegal string."""

    spec = LakeLibSpec(name="Lib", src_dir=".", roots=())

    assert spec.roots == ()
    assert spec == LakeLibSpec(name="Lib", src_dir=".", roots=[])


# INVARIANT: TargetResolutionReport copies caller mappings and does not share them.
# BREAK: two reports built from one dict, then that dict is mutated.
# WITNESS: both reports still show the original count and lack the inserted key.
# MUTATION: change `return MappingProxyType(frozen)` in _freeze_counts to `return MappingProxyType(value)`.
def test_target_reports_do_not_share_a_mutable_dict() -> None:
    """Class 1. Instances do not alias the caller's mutable target map."""

    shared = {"Lib": 1}
    left = TargetResolutionReport(unresolvable_targets=shared, total_unresolvable_roots=1)
    right = TargetResolutionReport(unresolvable_targets=dict(shared), total_unresolvable_roots=1)
    fresh_left = TargetResolutionReport()
    fresh_right = TargetResolutionReport()
    shared["Lib"] = 5
    shared["Other"] = 3

    assert left.unresolvable_targets is not shared
    assert left.unresolvable_targets is not right.unresolvable_targets
    assert fresh_left.unresolvable_targets is not fresh_right.unresolvable_targets
    assert left.unresolvable_targets["Lib"] == 1
    assert "Other" not in left.unresolvable_targets
    assert right.unresolvable_targets["Lib"] == 1
    assert left == right
    with pytest.raises(TypeError):
        left.unresolvable_targets["Lib"] = 9  # type: ignore[index]
    assert fresh_right.unresolvable_targets == {}


# INVARIANT: TargetResolutionReport equality is exact-type and payload-based.
# BREAK: the same counts on a str, or on a subclass.
# WITNESS: equal to another report; unequal to the string and the subclass.
# MUTATION: change `if type(self) is not type(other): return False` to `if False: return False` on TargetResolutionReport.__eq__.
def test_target_report_equality_rejects_other_types() -> None:
    """Class 1. A report is not equal to a string or to another class with the same payload."""

    class TwinReport(TargetResolutionReport):
        """Different class, same fields."""

    report = TargetResolutionReport(unresolvable_targets={"Lib": 1}, total_unresolvable_roots=1)
    same = TargetResolutionReport(unresolvable_targets={"Lib": 1}, total_unresolvable_roots=1)
    twin = TwinReport(unresolvable_targets={"Lib": 1}, total_unresolvable_roots=1)

    assert report == same
    assert hash(report) == hash(same)
    assert report != "Lib"
    assert report != {"Lib": 1}
    assert report != twin
    assert twin != report


# INVARIANT: is_blocking is false when new, regressed, and collision sets are all empty.
# BREAK: an improved-only comparison treated as blocking.
# WITNESS: is_blocking is False.
# MUTATION: change `return bool(self.new_unbuildable or self.regressed or self.new_collisions)` to `return True`.
def test_improved_only_comparison_is_not_blocking() -> None:
    """Class 3. Improvement is outside the blocking disjunction."""

    comparison = BaselineComparison(
        new_unbuildable=(),
        regressed=(),
        improved=("Lib",),
        new_collisions=(),
    )

    assert comparison.is_blocking is False
    assert comparison.improved == ("Lib",)


# INVARIANT: one new unbuildable name makes the comparison blocking.
# BREAK: a one-element new_unbuildable tuple treated as empty.
# WITNESS: is_blocking is True and the tuple is exactly ("Lib",).
# MUTATION: change `bool(self.new_unbuildable or self.regressed or self.new_collisions)` to `bool(self.regressed or self.new_collisions)`.
def test_one_new_unbuildable_name_blocks() -> None:
    """Class 2. The empty-to-one shift on new_unbuildable is the blocking boundary."""

    comparison = BaselineComparison(
        new_unbuildable=("Lib",),
        regressed=(),
        improved=(),
        new_collisions=(),
    )

    assert comparison.new_unbuildable == ("Lib",)
    assert comparison.is_blocking is True


# INVARIANT: an unchanged count is not a regression; one additional miss is.
# BREAK: current count equal to the baseline counted as worse.
# WITNESS: compare({"Lib": 2}, {"Lib": 2}) has an empty worse list, and {"Lib": 3} does not.
# MUTATION: change `current[target] > base[target]` to `current[target] >= base[target]`.
def test_equal_unresolvable_count_is_not_a_regression() -> None:
    """Class 2. The ratchet moves at count+1, not at the recorded count."""

    _same_new, same_worse, same_better = BaselineManager.compare({"Lib": 2}, {"Lib": 2})
    _shifted_new, shifted_worse, shifted_better = BaselineManager.compare({"Lib": 3}, {"Lib": 2})

    assert same_worse == []
    assert same_better == []
    assert shifted_worse == ["Lib"]
    assert shifted_better == []


# INVARIANT: an empty collision map has no collisions.
# BREAK: has_collisions true for the default empty map.
# WITNESS: has_collisions is False, and a one-entry map is True.
# MUTATION: change `return len(collisions) > 0` to `return len(collisions) >= 0`.
def test_empty_collision_report_has_no_collisions() -> None:
    """Class 3. Zero collision names is the closed empty bound."""

    empty = CollisionReport()
    one = CollisionReport(collisions={"Root": ("A:src", "B:other")})

    assert empty.collisions == {}
    assert empty.has_collisions is False
    assert one.has_collisions is True
    assert empty != one


# INVARIANT: a present lakefile that yields zero lean_lib values is a refusal.
# BREAK: file text with no lean_lib declaration.
# WITNESS: Err whose code is lean.parse.empty.
# MUTATION: change `if not libs:` to `if False:`.
def test_present_lakefile_with_zero_libs_is_refused() -> None:
    """Class 2. A present empty parse is not a clean bill of health."""

    path = Path("lakefile.lean")
    parsed = _parser({path.as_posix(): "package Demo\n"}).parse(path)

    assert parsed.is_ok is False
    assert parsed.is_err is True
    refusal = parsed.unwrap_err()
    assert refusal.code == "lean.parse.empty"
    assert refusal != "lean.parse.empty"


# INVARIANT: a missing lakefile is an empty success, not a refusal.
# BREAK: treating absence like a zero-lib file.
# WITNESS: Ok of the empty tuple.
# MUTATION: change `return Ok(())` in LakefileParser.parse to `return Err(Refusal(code="lean.parse.empty", message="missing"))`.
def test_missing_lakefile_is_an_empty_success() -> None:
    """Class 3. Absence is the empty collection; it is not lean.parse.empty."""

    parsed = _parser({}).parse(Path("lakefile.lean"))

    assert parsed == Ok(())
    assert parsed.is_err is False


# INVARIANT: OSError from a port call becomes Err(Refusal), not a raised OSError.
# BREAK: an action that raises OSError("disk full").
# WITNESS: is_err, code lean.source.io, and the refusal is not the OSError type.
# MUTATION: change `except OSError as exc:` to `except ValueError as exc:`.
def test_filesystem_oserror_is_a_refusal() -> None:
    """Class 2. Host IO failure stays on the Err track."""

    def fail() -> str:
        raise OSError("disk full")

    refused = io_result(Path("lakefile.lean"), fail)

    assert refused.is_ok is False
    assert refused.is_err is True
    failure = refused.unwrap_err()
    assert failure.code == "lean.source.io"
    assert failure.locus == "lakefile.lean"
    assert type(failure) is not OSError
    assert "disk full" in failure.message


# INVARIANT: domain mechanization modules do not import outer layers or forbidden frameworks.
# BREAK: an import whose path contains use_cases, infrastructure, controllers, frontend, pydantic, pytest, requests, click, or sqlite3.
# WITNESS: ast walk of domain/mechanization yields no such import.
# MUTATION: add `import pytest` to target_resolution_models.py.
def test_mechanization_domain_imports_no_outer_layer() -> None:
    """Class 1. The mechanization domain AST has no outward dependency."""

    forbidden = {
        "use_cases",
        "infrastructure",
        "controllers",
        "frontend",
        "pydantic",
        "pytest",
        "requests",
        "click",
        "sqlite3",
    }
    root = Path(__file__).resolve().parents[2] / "domain" / "mechanization"
    assert root.is_dir()
    violations: list[str] = []
    for source in sorted(root.glob("*.py")):
        tree = ast.parse(source.read_text(encoding="utf-8"), filename=str(source))
        for node in ast.walk(tree):
            names: list[str] = []
            if isinstance(node, ast.Import):
                names.extend(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                names.append(node.module)
            for name in names:
                bad = set(name.split(".")) & forbidden
                if bad:
                    violations.append(f"{source.name}: {name} -> {sorted(bad)}")
    assert violations == []
