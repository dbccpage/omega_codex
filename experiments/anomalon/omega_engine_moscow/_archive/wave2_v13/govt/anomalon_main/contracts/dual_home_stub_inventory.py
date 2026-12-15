"""Wave A dual-home stub inventory scanner.

AuthorityEffect: None.
Classifies playpen math packages as PROTO / MIXED / STUB / EMPTY using AST +
NotImplemented / rust-mirror heuristics. Does not mint authority or claim PROD parity.

CLI (from repo root, PYTHONPATH including anomalon parent):

  python -m omega_contracts.dual_home_stub_inventory
  python path/to/dual_home_stub_inventory.py --json
"""

from __future__ import annotations

import argparse
import ast
import json
import sys
from collections import Counter
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple


DEFAULT_PACKAGES: Tuple[str, ...] = (
    "functional",
    "linear_algebra",
    "homology",
    "solver",
    "search",
)

PACKAGE_DIRECTORIES: Dict[str, str] = {
    "functional": "functional",
    "linear_algebra": "linear_algebra_theory",
    "homology": "homology_theory",
    "solver": "solver",
    "search": "search",
}

RUST_MIRROR_MARKERS: Tuple[str, ...] = (
    "_RustSurface",
    "Behavioral method",
    "Behavioral port not implemented",
    "Structural mirror of Rust",
)


@dataclass
class FileReport:
    rel_path: str
    kind: str
    has_not_implemented: bool
    has_rust_mirror: bool
    top_level_real: List[str] = field(default_factory=list)


@dataclass
class PackageReport:
    package: str
    files: int
    counts: Dict[str, int]
    files_detail: List[FileReport] = field(default_factory=list)


def playpen_omega_engine_root() -> Path:
    """Return the live Python crate root after governance-package relocation."""
    return Path(__file__).resolve().parents[2] / "omega_engine" / "crates"


def _function_only_raises_not_implemented(node: ast.AST) -> bool:
    if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
        return False
    body = [s for s in node.body if not isinstance(s, (ast.Expr, ast.Pass))]
    # allow docstring-only Expr then raise
    body = [
        s
        for s in node.body
        if not (
            isinstance(s, ast.Expr)
            and isinstance(getattr(s, "value", None), ast.Constant)
            and isinstance(s.value.value, str)
        )
    ]
    if len(body) != 1 or not isinstance(body[0], ast.Raise):
        return False
    raise_node = body[0]
    dump = ast.dump(raise_node)
    return "NotImplementedError" in dump or "NotImplemented" in dump


def _top_level_real_function_names(tree: ast.AST) -> List[str]:
    """Top-level defs only (not class methods).

    Rust-mirror files often ship dataclass shells with real __init__ methods;
    those must not promote the file out of STUB. PROTO capital is measured by
    module-level callables (e.g. residual_l1, gamma2, gram_schmidt_columns).
    """
    names: List[str] = []
    for n in tree.body:
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if _function_only_raises_not_implemented(n):
                continue
            names.append(n.name)
    return names


def classify_source(text: str) -> Tuple[str, List[str], bool, bool]:
    has_ni = "NotImplementedError" in text
    has_rust = any(m in text for m in RUST_MIRROR_MARKERS)
    try:
        tree = ast.parse(text)
    except SyntaxError:
        return "PARSE_ERR", [], has_ni, has_rust

    top_real = _top_level_real_function_names(tree)
    if has_ni and top_real:
        kind = "MIXED"
    elif top_real:
        kind = "PROTO"
    elif has_ni or has_rust:
        kind = "STUB"
    else:
        kind = "EMPTY"
    return kind, top_real, has_ni, has_rust


def iter_py_files(package_dir: Path) -> Iterable[Path]:
    for p in sorted(package_dir.rglob("*.py")):
        if "__pycache__" in p.parts:
            continue
        if p.name == "__init__.py":
            continue
        yield p


def scan_package(package_dir: Path, path_root: Path) -> PackageReport:
    details: List[FileReport] = []
    for p in iter_py_files(package_dir):
        text = p.read_text(encoding="utf-8", errors="replace")
        kind, top_real, has_ni, has_rust = classify_source(text)
        rel = str(p.relative_to(path_root)).replace("\\", "/")
        details.append(
            FileReport(
                rel_path=rel,
                kind=kind,
                has_not_implemented=has_ni,
                has_rust_mirror=has_rust,
                top_level_real=top_real[:32],
            )
        )
    counts = dict(Counter(d.kind for d in details))
    return PackageReport(
        package=package_dir.name,
        files=len(details),
        counts=counts,
        files_detail=details,
    )


def scan_packages(
    packages: Sequence[str] = DEFAULT_PACKAGES,
    root: Optional[Path] = None,
) -> List[PackageReport]:
    root = root or playpen_omega_engine_root()
    reports: List[PackageReport] = []
    for name in packages:
        directory_name = PACKAGE_DIRECTORIES.get(name, name)
        pkg = root / directory_name
        if not pkg.is_dir():
            reports.append(
                PackageReport(
                    package=name,
                    files=0,
                    counts={"MISSING": 1},
                    files_detail=[],
                )
            )
            continue
        report = scan_package(pkg, root)
        report.package = name
        if directory_name != name:
            prefix = directory_name + "/"
            for detail in report.files_detail:
                if detail.rel_path.startswith(prefix):
                    detail.rel_path = name + "/" + detail.rel_path[len(prefix) :]
        reports.append(report)
    return reports


def summary_table(reports: Sequence[PackageReport]) -> str:
    lines = [
        "package | files | PROTO | MIXED | STUB | EMPTY | other",
        "--------|------:|------:|------:|-----:|------:|------",
    ]
    for r in reports:
        c = r.counts
        other = r.files - sum(
            c.get(k, 0) for k in ("PROTO", "MIXED", "STUB", "EMPTY")
        )
        lines.append(
            f"{r.package} | {r.files} | {c.get('PROTO', 0)} | {c.get('MIXED', 0)} | "
            f"{c.get('STUB', 0)} | {c.get('EMPTY', 0)} | {other}"
        )
    return "\n".join(lines)


def reports_to_jsonable(reports: Sequence[PackageReport]) -> Dict[str, Any]:
    return {
        "authority_effect": "None",
        "root": str(playpen_omega_engine_root()),
        "packages": [
            {
                "package": r.package,
                "files": r.files,
                "counts": r.counts,
                "files_detail": [asdict(d) for d in r.files_detail],
            }
            for r in reports
        ],
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Dual-home stub inventory (Wave A)")
    parser.add_argument(
        "--packages",
        default=",".join(DEFAULT_PACKAGES),
        help="Comma-separated package names under playpen omega_engine",
    )
    parser.add_argument("--json", action="store_true", help="Emit full JSON report")
    parser.add_argument(
        "--proto-only",
        action="store_true",
        help="List PROTO/MIXED files only (text mode)",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)
    packages = [p.strip() for p in args.packages.split(",") if p.strip()]
    reports = scan_packages(packages)

    if args.json:
        json.dump(reports_to_jsonable(reports), sys.stdout, indent=2)
        sys.stdout.write("\n")
        return 0

    print(summary_table(reports))
    if args.proto_only:
        print("\nPROTO/MIXED files:")
        for r in reports:
            for d in r.files_detail:
                if d.kind in ("PROTO", "MIXED"):
                    print(f"  {d.kind:6} {d.rel_path} top={d.top_level_real[:6]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())



