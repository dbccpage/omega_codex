"""A003: the four-list census fails on the defect it exists to catch."""

from __future__ import annotations

import re
import shutil
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import a003_audit as A

HERE = Path(__file__).resolve().parent
J011_LIB_RE = re.compile(
    r"lean_lib J011Admitted where.*?roots := #\[(.*?)\]",
    re.DOTALL,
)


def _copy_lakefile(tmp_path: Path) -> Path:
    dest = tmp_path / "lakefile.lean"
    shutil.copyfile(A.lakefile_path(), dest)
    return dest


def _rewrite_j011_roots(lakefile: Path, transform) -> None:
    text = lakefile.read_text(encoding="utf-8")
    match = J011_LIB_RE.search(text)
    assert match is not None
    new_inner = transform(match.group(1))
    lakefile.write_text(
        text[: match.start(1)] + new_inner + text[match.end(1) :],
        encoding="utf-8",
        newline="\n",
    )


def test_working_tree_four_lists_match() -> None:
    pin = A.load_pin()
    errors = A.audit(A.lean_home(), pin)
    assert errors == []
    assert len(pin) == 27
    assert pin[0] == "B001_raw_distinction"
    assert pin[-1] == "J011_minimal_publication"
    roots = A.parse_j011_admitted_roots(A.lakefile_path().read_text(encoding="utf-8"))
    assert roots == pin


def test_renaming_an_imported_file_fails(tmp_path: Path) -> None:
    src = A.lean_home()
    dest = tmp_path / "home"
    shutil.copytree(src, dest, ignore=shutil.ignore_patterns("__pycache__"))
    (dest / "E003_projection_fiber_primitive_difference.lean").rename(
        dest / "E003_renamed.lean"
    )
    errors = A.audit(dest, A.load_pin(), artifact=None)
    assert any("E003_projection_fiber_primitive_difference" in e for e in errors)


def test_importing_a_missing_module_fails(tmp_path: Path) -> None:
    src = A.lean_home()
    dest = tmp_path / "home"
    shutil.copytree(src, dest, ignore=shutil.ignore_patterns("__pycache__"))
    j011 = dest / "J011_minimal_publication.lean"
    j011.write_text(
        j011.read_text(encoding="utf-8") + "\nimport DoesNotExist\n",
        encoding="utf-8",
        newline="\n",
    )
    errors = A.audit(dest, A.load_pin(), artifact=None)
    assert any("DoesNotExist" in e for e in errors)


def test_dropping_a_lakefile_root_fails(tmp_path: Path) -> None:
    dest = _copy_lakefile(tmp_path)

    def drop_e003(inner: str) -> str:
        return inner.replace(
            "    `E003_projection_fiber_primitive_difference,\n",
            "",
            1,
        )

    _rewrite_j011_roots(dest, drop_e003)
    # The campaign lib still names E003. Only J011Admitted must move.
    assert (
        dest.read_text(encoding="utf-8").count(
            "`E003_projection_fiber_primitive_difference"
        )
        == 1
    )
    errors = A.audit(A.lean_home(), A.load_pin(), lakefile=dest, artifact=None)
    assert any("E003_projection_fiber_primitive_difference" in e for e in errors)
    assert any("lakefile" in e for e in errors)


def test_extra_lakefile_root_fails(tmp_path: Path) -> None:
    dest = _copy_lakefile(tmp_path)

    def add_stray(inner: str) -> str:
        return inner.replace(
            "    `Core,\n",
            "    `Core,\n    `DoesNotBelong,\n",
            1,
        )

    _rewrite_j011_roots(dest, add_stray)
    errors = A.audit(A.lean_home(), A.load_pin(), lakefile=dest, artifact=None)
    assert any("DoesNotBelong" in e for e in errors)


def test_missing_j011_admitted_library_fails(tmp_path: Path) -> None:
    dest = _copy_lakefile(tmp_path)
    text = dest.read_text(encoding="utf-8")
    stripped, n = J011_LIB_RE.subn("", text, count=1)
    assert n == 1
    dest.write_text(stripped, encoding="utf-8", newline="\n")
    errors = A.audit(A.lean_home(), A.load_pin(), lakefile=dest, artifact=None)
    assert any("J011Admitted" in e for e in errors)


def test_wrong_toolchain_fails(tmp_path: Path) -> None:
    dest = tmp_path / "lean-toolchain"
    dest.write_text("leanprover/lean4:v4.33.0\n", encoding="utf-8", newline="\n")
    errors = A.audit(
        A.lean_home(),
        A.load_pin(),
        toolchain_file=dest,
        artifact=None,
    )
    assert any("v4.33.0" in e for e in errors)


def test_byte_change_fails_the_hash_pin(tmp_path: Path) -> None:
    src = A.lean_home()
    dest = tmp_path / "home"
    shutil.copytree(src, dest, ignore=shutil.ignore_patterns("__pycache__"))
    core = dest / "Core.lean"
    core.write_bytes(core.read_bytes() + b"\n")
    errors = A.audit(dest, A.load_pin(), artifact=A.ARTIFACT)
    assert any("a003_admitted_closure.json" in e for e in errors)


def test_missing_hash_artifact_fails(tmp_path: Path) -> None:
    missing = tmp_path / "a003_admitted_closure.json"
    errors = A.audit(A.lean_home(), A.load_pin(), artifact=missing)
    assert any("a003_admitted_closure.json" in e and "missing" in e for e in errors)
