"""Falsification tests for anomalon.omega_engine.research_papers.domain.workbench."""

from __future__ import annotations

import ast
from pathlib import Path
from fractions import Fraction

import pytest

from anomalon.omega_engine.research_papers.domain.workbench import (
    DemoCase,
    DemoReport,
    DemoRun,
    PaperRecord,
    SourceDescriptor,
    fraction_text,
    to_jsonable,
)
from anomalon.omega_engine.research_papers.domain.workbench.boundary import SourceLoad, VerifierExecution


def _descriptor() -> SourceDescriptor:
    return SourceDescriptor("src-1", "Source one", Path("papers/a.py"))


def _record(*, python_file_count: int = 0, lean_file_count: int = 0) -> PaperRecord:
    return PaperRecord(
        directory_name="000_paper",
        relative_path=Path("papers/000_paper"),
        readme_present=False,
        python_file_count=python_file_count,
        lean_file_count=lean_file_count,
        verifier_present=False,
    )


def _case(outcome: dict[str, int] | None = None) -> DemoCase:
    return DemoCase("case-1", "holds", {"n": 1} if outcome is None else outcome)


def _report(cases: tuple[DemoCase, ...] = ()) -> DemoReport:
    return DemoReport(
        operation="demo",
        title="Local demo",
        source_id="src-1",
        source_path="papers/a.py",
        source_available=False,
        scope="local file presence",
        cases=cases,
    )


# INVARIANT: identifier is a non-empty, non-blank string.
# BREAK: identifier="   ".
# WITNESS: ValueError names identifier and no descriptor is built.
# MUTATION: change `not value.strip()` to `False` in require_text.
def test_blank_identifier_is_refused() -> None:
    """Class 2. Whitespace is not a source identifier."""

    with pytest.raises(ValueError, match="identifier must be a non-empty string"):
        SourceDescriptor("   ", "Source one", Path("papers/a.py"))


# INVARIANT: file counts are exact non-negative ints; bool is not an int.
# BREAK: python_file_count=True.
# WITNESS: ValueError names python_file_count.
# MUTATION: change `type(value) is not int` to `not isinstance(value, int)` in require_count.
def test_bool_file_count_is_refused() -> None:
    """Class 2. True must not count as one Python file."""

    with pytest.raises(ValueError, match="python_file_count must be a non-negative int"):
        _record(python_file_count=True)  # type: ignore[arg-type]


# INVARIANT: a file count cannot be negative; zero is the closed lower bound.
# BREAK: python_file_count=-1.
# WITNESS: ValueError names python_file_count.
# MUTATION: change `value < 0` to `value < -1` in require_count.
def test_negative_file_count_is_refused() -> None:
    """Class 2. Negative one is the first integer below the admitted count."""

    with pytest.raises(ValueError, match="python_file_count must be a non-negative int"):
        _record(python_file_count=-1)


# INVARIANT: zero files is a legal inventory count.
# BREAK: rejecting python_file_count=0.
# WITNESS: the record stores 0.
# MUTATION: change `value < 0` to `value <= 0` in require_count.
def test_zero_file_count_is_admitted() -> None:
    """Class 3. The empty file collection is a count of zero, not a refusal."""

    record = _record(python_file_count=0, lean_file_count=0)

    assert record.python_file_count == 0
    assert record.lean_file_count == 0


# INVARIANT: relative_path is a relative Path, never an absolute one.
# BREAK: Path("C:/papers/a.py").
# WITNESS: ValueError names relative_path.
# MUTATION: ignore the foreign-platform anchor in require_relative_path.
@pytest.mark.parametrize(
    "path",
    [
        "C:/papers/a.py",
        r"C:\papers\a.py",
        "/papers/a.py",
        r"\papers\a.py",
        "C:papers/a.py",
        "//server/share/a.py",
        r"\\server\share\a.py",
    ],
)
def test_absolute_source_path_is_refused(path: str) -> None:
    """Class 2. An absolute path is outside the repo-relative contract."""

    with pytest.raises(ValueError, match="relative_path must be a non-empty relative Path"):
        SourceDescriptor("src-1", "Source one", Path(path))


@pytest.mark.parametrize("path", ["papers/a.py", r"papers\a.py", "a.py"])
def test_relative_source_path_is_admitted(path: str) -> None:
    relative = Path(path)
    assert SourceDescriptor("src-1", "Source one", relative).relative_path == relative


# INVARIANT: an available source load carries a module; None is not available.
# BREAK: available=True and module=None.
# WITNESS: ValueError requiring a module.
# MUTATION: delete `if self.available and self.module is None` by changing it to `if False and self.module is None`.
def test_available_load_without_module_is_refused() -> None:
    """Class 2. Availability without a module is not a successful load."""

    with pytest.raises(ValueError, match="an available source load requires a module"):
        SourceLoad(_descriptor(), True, None)


# INVARIANT: SourceDescriptor equality is exact-type and payload-based.
# BREAK: the same identifier carried by str, or by a subclass.
# WITNESS: equal to another descriptor; not equal to the string or the subclass.
# MUTATION: change `if type(self) is not type(other): return False` to `if False: return False` on SourceDescriptor.__eq__.
def test_source_descriptor_equality_rejects_other_types() -> None:
    """Class 1. A descriptor is not a string and not another class with the same fields."""

    class TwinDescriptor(SourceDescriptor):
        """Different class, same payload."""

    descriptor = _descriptor()
    same = _descriptor()
    twin = TwinDescriptor("src-1", "Source one", Path("papers/a.py"))

    assert descriptor == same
    assert hash(descriptor) == hash(same)
    assert descriptor != "src-1"
    assert descriptor != twin
    assert twin != descriptor


# INVARIANT: DemoCase freezes its outcome and does not share the caller's dict.
# BREAK: mutate the dict passed as outcome after construction.
# WITNESS: the case still has the original value and rejects item assignment.
# MUTATION: change `return MappingProxyType(frozen)` in freeze_value to `return value`.
def test_demo_case_does_not_share_the_outcome_dict() -> None:
    """Class 1. Two cases do not alias a caller-owned mutable outcome."""

    shared = {"n": 1}
    case = _case(shared)
    other = _case({"n": 1})
    shared["n"] = 5
    shared["extra"] = 9

    assert case.outcome is not shared
    assert case.outcome["n"] == 1
    assert "extra" not in case.outcome
    assert case == other
    with pytest.raises(TypeError):
        case.outcome["n"] = 2  # type: ignore[index]


# INVARIANT: fraction_text prints a whole number only when the denominator is 1.
# BREAK: Fraction(1, 2) rendered as if it were an integer, or Fraction(2, 1) rendered as a ratio.
# WITNESS: "2" for denominator 1 and "1/2" for the next denominator.
# MUTATION: change `value.denominator == 1` to `value.denominator == 2`.
def test_fraction_text_splits_at_denominator_one() -> None:
    """Class 3. Denominator 1 is the integer boundary; 2 is a ratio."""

    assert fraction_text(Fraction(2, 1)) == "2"
    assert fraction_text(Fraction(1, 2)) == "1/2"


# INVARIANT: DemoRun.reports is a tuple; a list is not a run.
# BREAK: reports=[].
# WITNESS: ValueError names the tuple-of-DemoReport contract.
# MUTATION: change `type(self.reports) is not tuple` to `not isinstance(self.reports, list)`.
def test_report_list_is_refused() -> None:
    """Class 2. A list of reports is not the frozen report tuple."""

    with pytest.raises(ValueError, match="reports must be a tuple of DemoReport"):
        DemoRun(reports=[])  # type: ignore[arg-type]


# INVARIANT: an empty report tuple is a legal run with report_count 0 and authority None.
# BREAK: rejecting reports=() or reporting a non-zero count.
# WITNESS: report_count is 0, authority_effect is "None", and the trace is empty.
# MUTATION: change `"report_count": len(self.reports)` to `"report_count": len(self.reports) + 1`.
def test_empty_demo_run_counts_zero_reports() -> None:
    """Class 3. The empty run is the closed lower bound of the report collection."""

    run = DemoRun(reports=())
    body = run.to_dict()

    assert body["report_count"] == 0
    assert body["reports"] == []
    assert body["authority_effect"] == "None"
    assert run.trace_records() == []
    assert run == DemoRun(reports=())


# INVARIANT: to_jsonable sorts mapping keys; the empty mapping stays empty.
# BREAK: insertion order preserved for {"b": 1, "a": 2}.
# WITNESS: key order is ["a", "b"], and the empty mapping has no keys.
# MUTATION: change `sorted(value.items(), key=lambda pair: _mapping_key(pair[0]))` to `value.items()`.
def test_jsonable_mapping_keys_are_sorted() -> None:
    """Class 1. JSON object order is the sorted key order, including the empty map."""

    assert list(to_jsonable({})) == []
    assert list(to_jsonable({"b": 1, "a": 2})) == ["a", "b"]


# INVARIANT: argv is a tuple of non-empty strings; an empty string is not an argument.
# BREAK: argv=("",).
# WITNESS: ValueError names argv.
# MUTATION: change `not part` to `False` in VerifierExecution.__post_init__.
def test_empty_verifier_argument_is_refused() -> None:
    """Class 2. The empty string is outside the non-empty argv contract."""

    with pytest.raises(ValueError, match="argv must be a tuple of non-empty strings"):
        VerifierExecution(argv=("",), returncode=0, stdout="", stderr="")


# INVARIANT: workbench domain modules do not import outer layers or forbidden frameworks.
# BREAK: an import whose path contains use_cases, infrastructure, controllers, frontend, pydantic, pytest, requests, click, or sqlite3.
# WITNESS: ast walk of domain/workbench yields no such import.
# MUTATION: add `import pytest` to models.py.
def test_workbench_domain_imports_no_outer_layer() -> None:
    """Class 1. The workbench domain AST has no outward dependency."""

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
    root = Path(__file__).resolve().parents[2] / "domain" / "workbench"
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
    assert _report().to_dict()["authority_effect"] == "None"
