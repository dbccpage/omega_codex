"""A003: four lists must agree. Roots-vs-disk is not enough.

AuthorityEffect: None. A pass is not a theorem and does not close
the deleted 205/24 estates.

The admitted set is the import closure of J011_minimal_publication.
Four lists, each from a different source:

  1. pin        a003_admitted_modules.txt
  2. files      {stem}.lean under the J011 Lean home
  3. imports    walked from J011_minimal_publication.lean
  4. lake roots lean_lib J011Admitted in lean4/genx/lakefile.lean

The old census compared lakefile roots to filenames and stayed green
over 47 missing WD imports. Import-vs-file alone still leaves the
lakefile unbound: PR 51 had the pin and the walk, and no J011Admitted
library. A totality check that parses the lakefile with the same walk
that built the pin proves nothing.

Also pinned: lean4/genx/lean-toolchain is leanprover/lean4:v4.32.2,
and a003_admitted_closure.json holds SHA-256 of each admitted file.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

IMPORT_RE = re.compile(r"^import ([A-Za-z0-9_]+)\s*$")
LAKE_LIB = "J011Admitted"
LAKE_ROOTS_RE = re.compile(
    rf"lean_lib {LAKE_LIB}\s+where.*?roots := #\[(.*?)\]",
    re.DOTALL,
)
LAKE_NAME_RE = re.compile(r"`([A-Za-z0-9_]+)")
ENTRY = "J011_minimal_publication"
EXPECTED_TC = "leanprover/lean4:v4.32.2"

HERE = Path(__file__).resolve().parent
PIN = HERE / "a003_admitted_modules.txt"
ARTIFACT = HERE / "a003_admitted_closure.json"


def _repo_root() -> Path:
    for candidate in HERE.parents:
        if (candidate / "CLAUDE.md").is_file() and (candidate / ".git").exists():
            return candidate
    raise SystemExit("cannot locate the repository root")


def lean_home(root: Path | None = None) -> Path:
    return (
        (root or _repo_root())
        / "lean4"
        / "genx"
        / "_work_review_queue"
        / "grok_pd_night_20260814"
    )


def lakefile_path(root: Path | None = None) -> Path:
    return (root or _repo_root()) / "lean4" / "genx" / "lakefile.lean"


def toolchain_path(root: Path | None = None) -> Path:
    return (root or _repo_root()) / "lean4" / "genx" / "lean-toolchain"


def load_pin(path: Path = PIN) -> list[str]:
    names = [
        line.strip()
        for line in path.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.startswith("#")
    ]
    if names != sorted(names):
        raise SystemExit(f"{path.name} must be sorted")
    if len(names) != len(set(names)):
        raise SystemExit(f"{path.name} has duplicates")
    return names


def imports_of(home: Path, stem: str) -> list[str] | None:
    path = home / f"{stem}.lean"
    if not path.is_file():
        return None
    found: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        match = IMPORT_RE.match(line.strip())
        if match:
            found.append(match.group(1))
    return found


def closure(home: Path, entry: str = ENTRY) -> tuple[set[str], list[str]]:
    seen: set[str] = set()
    missing: list[str] = []
    queue = [entry]
    while queue:
        stem = queue.pop(0)
        if stem in seen:
            continue
        seen.add(stem)
        imps = imports_of(home, stem)
        if imps is None:
            missing.append(stem)
            continue
        for name in imps:
            if name not in seen:
                queue.append(name)
    return seen, missing


def parse_j011_admitted_roots(lakefile_text: str) -> list[str] | None:
    """List 4. Independent of the import walker (list 3)."""
    match = LAKE_ROOTS_RE.search(lakefile_text)
    if match is None:
        return None
    return LAKE_NAME_RE.findall(match.group(1))


def file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module_records(home: Path, pin: list[str]) -> list[dict[str, object]]:
    records: list[dict[str, object]] = []
    for name in pin:
        path = home / f"{name}.lean"
        if not path.is_file():
            continue
        data = path.read_bytes()
        records.append(
            {
                "name": name,
                "sha256": hashlib.sha256(data).hexdigest(),
                "bytes": len(data),
            }
        )
    return records


def artifact_payload(home: Path, pin: list[str], toolchain: str) -> dict[str, object]:
    return {
        "authority_effect": "None",
        "entry": ENTRY,
        "lake_lib": LAKE_LIB,
        "toolchain": toolchain,
        "modules": module_records(home, pin),
    }


def write_artifact(path: Path, payload: dict[str, object]) -> None:
    text = json.dumps(payload, indent=2, sort_keys=False) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")


def audit(
    home: Path,
    pin: list[str],
    lakefile: Path | None = None,
    toolchain_file: Path | None = None,
    artifact: Path | None = ARTIFACT,
) -> list[str]:
    errors: list[str] = []
    closed, missing = closure(home)
    for name in missing:
        errors.append(f"imported or pinned module has no file: {name}.lean")
    for name in pin:
        if not (home / f"{name}.lean").is_file():
            errors.append(f"pin names missing file: {name}.lean")
    extra = closed - set(pin)
    absent = set(pin) - closed
    if extra:
        errors.append(f"closure not in pin: {sorted(extra)}")
    if absent:
        errors.append(f"pin not in closure: {sorted(absent)}")

    lake_path = lakefile if lakefile is not None else lakefile_path()
    if not lake_path.is_file():
        errors.append(f"lakefile missing: {lake_path}")
        lake_roots: list[str] | None = None
    else:
        lake_roots = parse_j011_admitted_roots(lake_path.read_text(encoding="utf-8"))
        if lake_roots is None:
            errors.append(f"lakefile has no lean_lib {LAKE_LIB} roots block")
        else:
            for name in lake_roots:
                if not (home / f"{name}.lean").is_file():
                    errors.append(f"lake root has no file: {name}.lean")
            if lake_roots != pin:
                extra_lake = [n for n in lake_roots if n not in pin]
                absent_lake = [n for n in pin if n not in lake_roots]
                if extra_lake:
                    errors.append(f"lakefile roots not in pin: {extra_lake}")
                if absent_lake:
                    errors.append(f"pin not in lakefile roots: {absent_lake}")
                if not extra_lake and not absent_lake:
                    errors.append("lakefile roots are the pin set in a different order")

    tc_path = toolchain_file if toolchain_file is not None else toolchain_path()
    if not tc_path.is_file():
        errors.append(f"toolchain file missing: {tc_path}")
    else:
        got = tc_path.read_text(encoding="utf-8").strip()
        if got != EXPECTED_TC:
            errors.append(f"toolchain {got!r} is not the pin {EXPECTED_TC!r}")

    if artifact is not None:
        if not artifact.is_file():
            errors.append(f"hash artifact missing: {artifact.name}")
        else:
            committed = json.loads(artifact.read_text(encoding="utf-8"))
            live = artifact_payload(home, pin, EXPECTED_TC)
            if committed != live:
                errors.append(
                    f"{artifact.name} does not match the admitted files "
                    "(regenerate with --write after a deliberate source change)"
                )

    return errors


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--home", type=Path, default=None)
    parser.add_argument("--lakefile", type=Path, default=None)
    parser.add_argument("--toolchain", type=Path, default=None)
    parser.add_argument(
        "--write",
        action="store_true",
        help="rewrite a003_admitted_closure.json from the working tree",
    )
    args = parser.parse_args()
    home = args.home if args.home is not None else lean_home()
    pin = load_pin()
    if args.write:
        write_artifact(ARTIFACT, artifact_payload(home, pin, EXPECTED_TC))
    errors = audit(
        home,
        pin,
        lakefile=args.lakefile,
        toolchain_file=args.toolchain,
        artifact=None if args.write else ARTIFACT,
    )
    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        raise SystemExit(1)
    print(f"A003 four-list exact: {len(pin)} modules under {home}")


if __name__ == "__main__":
    main()
