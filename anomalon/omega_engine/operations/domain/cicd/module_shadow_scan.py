#!/usr/bin/env python3
"""Find shadow modules: the same code landed twice under two names.

A rename is a rename. When an agent is asked to repoint imports after a crate
is renamed, the cheap wrong move is to re-create the old tree beside the new
one and leave both on disk. Every test still passes -- the old modules import,
the new modules import, and nothing in the suite asserts that a given body of
code exists exactly once. The estate silently grows a second, stale copy of its
own mathematics, and the next edit lands in whichever copy the author happened
to open.

One PR landed 168 such files in a single commit: `homology/` beside
`homology_theory/`, `linear_algebra/` beside `linear_algebra_theory/`,
`terminalizers/public.py` beside `terminalizers/termz_public.py`. The suite was
green throughout.

This scanner finds the mechanically detectable members of that family:

  SHADOW_MODULE_BODY   two modules share a normalized body (comments, blank
                       lines, and BOM stripped); at least one is a duplicate
  SHADOW_CRATE_PAIR    a crate `X` sits beside a crate `X_theory`; house law
                       is that every math crate carries the `_theory` suffix,
                       so the bare name is the stale copy
  NON_IDENTIFIER_MODULE
                       a module filename whose stem is not a Python
                       identifier, e.g. `pipe_oe_master_v0.1.py`, which no
                       import statement can ever reach

The estate carries pre-existing instances of all three shapes. They are pinned
in a baseline so this gate ratchets: a violation already in the baseline is
reported and tolerated, a violation absent from it refuses. Clearing a baseline
entry is a normal repair; the gate reports cleared entries so the baseline can
be shrunk, and never grows the baseline on its own.

Exit 1 if any violation is not in the baseline.

Usage:
    python anomalon/omega_engine/operations/domain/module_shadow_scan.py --repo-root .
    python anomalon/omega_engine/operations/domain/module_shadow_scan.py --repo-root . --write-baseline

AuthorityEffect: None. This reports findings; it establishes no standing.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:module_shadow_scan:v1
Scope fence: Pure duplicate-body and crate-pair scanner over injected text ports; creates no execution authority.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import sys
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Iterable

from anomalon.omega_engine.operations.domain.cicd.disk_binding import (
    require_text_reader,
    require_text_writer,
)

SCHEMA_VERSION = "omega.operations.module_shadow_scan.report.v1"
SCAN_ROOT = "omega_engine/crates"
MIN_BODY_CHARS = 200
BASELINE_PATH = "anomalon/omega_engine/operations/domain/module_shadow_baseline.json"


@dataclass(frozen=True)
class Violation:
    code: str
    detail: str
    paths: tuple[str, ...]
    authority_effect: None = None
    creates_execution_authority: bool = False


def _normalized_body(path: Path) -> str:
    """Return the module body with BOM, comments, and blank lines removed."""
    try:
        text = require_text_reader().read_text(str(path), errors="replace")
    except OSError:
        return ""
    text = text.replace("\r\n", "\n").lstrip("\ufeff")
    kept = [
        stripped
        for line in text.split("\n")
        if (stripped := line.strip()) and not stripped.startswith("#")
    ]
    return "\n".join(kept)


def _modules(crates: Path) -> Iterable[Path]:
    for path in sorted(crates.rglob("*.py")):
        if "__pycache__" not in path.parts:
            yield path


def _scan_shadow_crate_pairs(crates: Path) -> list[Violation]:
    violations: list[Violation] = []
    crate_names = {d.name for d in crates.iterdir() if d.is_dir()}
    for name in sorted(crate_names):
        if not name.endswith("_theory") and f"{name}_theory" in crate_names:
            violations.append(
                Violation(
                    code="SHADOW_CRATE_PAIR",
                    detail=(
                        f"crate '{name}' shadows '{name}_theory'; "
                        "every math crate carries the _theory suffix"
                    ),
                    paths=(f"{SCAN_ROOT}/{name}", f"{SCAN_ROOT}/{name}_theory"),
                )
            )
    return violations


def _scan_module_bodies(crates: Path, repo_root: Path) -> list[Violation]:
    violations: list[Violation] = []
    by_body: dict[str, list[str]] = collections.defaultdict(list)
    for path in _modules(crates):
        rel = path.relative_to(repo_root).as_posix()
        stem = path.stem
        if stem != "__init__" and not stem.isidentifier():
            violations.append(
                Violation(
                    code="NON_IDENTIFIER_MODULE",
                    detail=(
                        f"module stem '{stem}' is not a Python identifier; "
                        "no import statement can reach it"
                    ),
                    paths=(rel,),
                )
            )
        body = _normalized_body(path)
        if len(body) >= MIN_BODY_CHARS:
            by_body[hashlib.sha256(body.encode("utf-8")).hexdigest()].append(rel)

    for digest, paths in sorted(by_body.items()):
        if len(paths) >= 2:
            violations.append(
                Violation(
                    code="SHADOW_MODULE_BODY",
                    detail=(
                        f"{len(paths)} modules share one normalized body "
                        f"(sha256 {digest[:12]}); exactly one copy may exist"
                    ),
                    paths=tuple(sorted(paths)),
                )
            )
    return violations


def scan(repo_root: Path) -> list[Violation]:
    crates = repo_root / SCAN_ROOT
    if not crates.is_dir():
        return []
    return _scan_shadow_crate_pairs(crates) + _scan_module_bodies(crates, repo_root)


def _key(violation: Violation) -> str:
    return f"{violation.code}::{'|'.join(violation.paths)}"


def _load_baseline(path: Path) -> set[str]:
    if not path.is_file():
        return set()
    try:
        payload = json.loads(require_text_reader().read_text(str(path)))
    except (OSError, json.JSONDecodeError):
        return set()
    return set(payload.get("pinned", []))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Find duplicate and unreachable modules under omega_engine/crates."
    )
    parser.add_argument("--repo-root", required=True)
    parser.add_argument("--baseline", default=None)
    parser.add_argument("--write-baseline", action="store_true")
    args = parser.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    baseline_path = (
        Path(args.baseline) if args.baseline else repo_root / BASELINE_PATH
    )
    violations = scan(repo_root)

    if args.write_baseline:
        baseline_path.parent.mkdir(parents=True, exist_ok=True)
        require_text_writer().write_text(
            str(baseline_path),
            json.dumps(
                {
                    "schema_version": SCHEMA_VERSION,
                    "pinned": sorted(_key(v) for v in violations),
                },
                indent=2,
                sort_keys=True,
            )
            + "\n",
        )
        print(f"wrote {len(violations)} pinned entries to {baseline_path.as_posix()}")
        return 0

    pinned = _load_baseline(baseline_path)
    observed = {_key(v) for v in violations}
    unpinned = [v for v in violations if _key(v) not in pinned]
    cleared = sorted(pinned - observed)

    report = {
        "authority_effect": None,
        "baseline_cleared": cleared,
        "baseline_pinned_count": len(pinned),
        "creates_execution_authority": False,
        "root": repo_root.as_posix(),
        "schema_version": SCHEMA_VERSION,
        "status": "REFUSED" if unpinned else "CLEAN",
        "violations": [asdict(v) for v in unpinned],
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 1 if unpinned else 0


if __name__ == "__main__":
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except (AttributeError, OSError):
        pass
    raise SystemExit(main())
