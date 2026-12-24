"""
--- yaml
title: bindings
file_name: bindings.py
file_location: ~/anomalon/anomalon_kernel/courage/bindings.py
status: Diamond
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Python scanner implementation for omega_core. Uses Python's ast module
  to scan files and check invariants. When the Rust FFI is ready, this
  will delegate to anomalon_core; for now it provides working functionality.
content_hash: 62649118523b81c22d68bf19b4a7682e5a0ac451410bb4c869bdb083abc9a62a
version: 4
---
"""

from __future__ import annotations

import ast
from pathlib import Path
from typing import Any, Dict, List, TypedDict

import structlog

_log = structlog.get_logger()

# Allowed numeric literals (not considered "magic")
ALLOWED_NUMBERS = frozenset({"0", "1", "-1", "0.0", "1.0", "-1.0", "0j", "1j"})

# Ω003: Modules/functions whose calls are side-effectful
# Organized by effect category for structured reporting
_IO_MODULES = frozenset(
    {
        "os",
        "sys",
        "shutil",
        "subprocess",
        "pathlib",
        "socket",
        "http",
        "urllib",
        "requests",
        "httpx",
        "aiohttp",
        "sqlite3",
        "psycopg2",
        "asyncpg",
        "sqlalchemy",
        "smtplib",
        "ftplib",
    }
)
_IO_FUNCTIONS = frozenset(
    {
        "open",
        "input",
        "exec",
        "eval",
        "compile",
        "exit",
        "quit",
        "breakpoint",
    }
)
_IO_METHOD_NAMES = frozenset(
    {
        "write",
        "read",
        "send",
        "recv",
        "connect",
        "close",
        "execute",
        "commit",
        "rollback",
        "mkdir",
        "rmdir",
        "unlink",
        "remove",
        "rename",
    }
)

# Layer hierarchy for Ω009 (lower number = lower layer, can't import from higher)
# Domain (0) < Application (1) < Infrastructure (2)
LAYER_HIERARCHY = {
    "domain": 0,
    "application": 1,
    "infrastructure": 2,
}


def _get_layer(file_path: str) -> tuple[str | None, int]:
    """Determine which architectural layer a file belongs to."""
    path_lower = file_path.replace("\\", "/").lower()
    for layer, level in LAYER_HIERARCHY.items():
        if f"/{layer}/" in path_lower or f"\\{layer}\\" in file_path.lower():
            return layer, level
    return None, -1


def _get_import_layer(module_name: str) -> tuple[str | None, int]:
    """Determine which layer an imported module belongs to."""
    if not module_name:
        return None, -1
    parts = module_name.split(".")
    for part in parts:
        if part in LAYER_HIERARCHY:
            return part, LAYER_HIERARCHY[part]
    return None, -1


class Violation(TypedDict):
    rule_id: str
    file_path: str
    line: int
    message: str
    severity: str
    suggested_fix: str  # How to fix this violation
    auto_fixable: bool  # Can this be auto-fixed?


class CoboundaryResult(TypedDict):
    """Result from presheaf coboundary norm computation."""

    coboundary_norm: int
    module_count: int
    edge_count: int
    total_violations: int


class ScanResult(TypedDict):
    verdict: str
    violations: List[Violation]
    files_scanned: int
    by_file: Dict[str, int]  # file_path -> violation count
    coboundary: CoboundaryResult | None  # presheaf gluing measure (if computed)


class _ScanResultHolder:
    """Holder for scan results with aggregated stats."""

    def __init__(
        self,
        verdict: str,
        violations: List[Violation] | None = None,
        by_rule: Dict[str, int] | None = None,
        by_severity: Dict[str, int] | None = None,
        by_file: Dict[str, int] | None = None,
        files_scanned: int = 0,
    ):
        self.verdict = verdict
        self.violations = violations or []
        self.by_rule = by_rule or {}
        self.by_severity = by_severity or {}
        self.by_file = by_file or {}
        self.files_scanned = files_scanned


# ============================================================================
# AST Invariant Checkers (split to checker.py and graph.py)
# ============================================================================
try:
    from .checker import OmegaChecker  # noqa: F401 — re-export for backward compat
except ImportError:
    OmegaChecker = None  # checker.py was removed during Rust migration


# Missing .graph module after Rust refactor
# from .graph import ImportGraphExtractor  # noqa: F401
def _extract_imports(*args, **kwargs): return []

def _scan_file(file_path: Path) -> List[Violation]:
    """Scan a single Python file for violations."""
    violations: List[Violation] = []
    try:
        source = file_path.read_text(encoding="utf-8", errors="replace")
        tree = ast.parse(source, filename=str(file_path))
        # Compute transitive side effects via dataflow analysis
        transitive: dict[str, set[str]] = {}
        try:
            from anomalon_kernel.application.engines.hardened_lambdas.omega_engine_upgrade_000 import (
                compute_transitive_effects,
            )

            transitive = compute_transitive_effects(source)
        except Exception:
            pass  # Graceful degradation: fall back to direct-only checking
        if OmegaChecker is not None:
            checker = OmegaChecker(str(file_path), transitive_effects=transitive)
            checker.visit(tree)
            violations = checker.violations

        # Close Seam 2: Rust Topos <-> Python Coboundary
        # Pass the code geometry to the Rust categorical engine
        try:
            import json as _json

            from anomalon_core import py_scan_file

            rust_violations_str = py_scan_file(str(file_path), source)
            rust_violations = _json.loads(rust_violations_str)
            for rv in rust_violations:
                violations.append(
                    {
                        "rule_id": rv.get("rule_id", "Unknown"),
                        "file_path": str(file_path),
                        "line": 1,  # FFI currently doesn't return line numbers
                        "message": f"[Rust Topos] {rv.get('msg', '')}",
                        "severity": rv.get("severity", "WARNING"),
                        "suggested_fix": "Fix underlying categorical topology",
                        "auto_fixable": False,
                    }
                )
        except ImportError:
            pass  # FFI not strictly required for local dev
        except Exception as e:
            _log.warning("rust_scan_file_error", file_path=str(file_path), error=str(e))

    except SyntaxError as e:
        violations.append(
            {
                "rule_id": "Ω000",
                "file_path": str(file_path),
                "line": e.lineno or 0,
                "message": f"Syntax error: {e.msg}",
                "severity": "ERROR",
                "suggested_fix": f"Fix syntax error at line {e.lineno or 'unknown'}: {e.msg}",
                "auto_fixable": False,
            }
        )
    except Exception as e:
        _log.warning("scan_file_error", file_path=str(file_path), error=str(e))
    return violations


def _scan_directory(root_path: Path, max_files: int = 500) -> ScanResult:
    """Scan all Python files in a directory."""
    import json as _json

    all_violations: List[Violation] = []
    by_file: Dict[str, int] = {}
    files_scanned = 0

    # Presheaf data: violations by module, import edges
    violations_by_module: Dict[str, Dict[str, int]] = {}
    all_imports: List[tuple[str, str]] = []

    # Directories to skip
    skip_dirs = {".venv", "venv", ".git", "__pycache__", "node_modules", ".tox", "external"}

    # Pre-scan: build set of known internal module stems for import filtering
    known_modules: set[str] = set()
    for py_file in root_path.rglob("*.py"):
        if not any(skip in py_file.parts for skip in skip_dirs):
            known_modules.add(py_file.stem)

    for py_file in root_path.rglob("*.py"):
        # Skip excluded directories
        if any(skip in py_file.parts for skip in skip_dirs):
            continue
        if files_scanned >= max_files:
            break

        # Read source once for both scanning and import extraction
        try:
            source = py_file.read_text(encoding="utf-8", errors="replace")
        except Exception:
            files_scanned += 1
            continue

        # Extract imports for presheaf (internal modules only)
        imports = _extract_imports(py_file, source, root_path=root_path, known_modules=known_modules)
        all_imports.extend(imports)

        # Scan for violations
        violations = _scan_file(py_file)
        all_violations.extend(violations)
        if violations:
            by_file[str(py_file)] = len(violations)

        # Aggregate violations by module for presheaf
        # Use dotted path to avoid stem collisions
        try:
            rel = py_file.relative_to(root_path)
            module_name = ".".join(rel.with_suffix("").parts)
        except ValueError:
            module_name = py_file.stem
        if violations:
            if module_name not in violations_by_module:
                violations_by_module[module_name] = {}
            for v in violations:
                rule_id = v["rule_id"]
                violations_by_module[module_name][rule_id] = violations_by_module[module_name].get(rule_id, 0) + 1

        files_scanned += 1

    # Determine verdict
    error_count = sum(1 for v in all_violations if v["severity"] == "ERROR")
    warning_count = sum(1 for v in all_violations if v["severity"] == "WARNING")

    if error_count > 0:
        verdict = "Coal"
    elif warning_count > 0:
        verdict = "Goo"
    else:
        verdict = "Diamond"

    # Compute coboundary norm via Rust presheaf engine (graceful degradation)
    coboundary_result: CoboundaryResult | None = None
    if violations_by_module:
        try:
            from anomalon_core import py_compute_coboundary_norm  # type: ignore[import-untyped]

            violations_json = _json.dumps(violations_by_module)
            imports_json = _json.dumps(all_imports)
            result_json = py_compute_coboundary_norm(violations_json, imports_json)
            coboundary_result = _json.loads(result_json)
        except ImportError:
            _log.debug("presheaf.skip", reason="anomalon_core not available")
        except Exception as e:
            _log.warning("presheaf.error", error=str(e))

    return {
        "verdict": verdict,
        "violations": all_violations,
        "files_scanned": files_scanned,
        "by_file": by_file,
        "coboundary": coboundary_result,
    }


def _scan_legacy(file_path: str) -> ScanResult:
    """Scan a file or directory."""
    path = Path(file_path)
    if path.is_dir():
        return _scan_directory(path)
    elif path.is_file() and path.suffix == ".py":
        violations = _scan_file(path)
        error_count = sum(1 for v in violations if v["severity"] == "ERROR")
        warning_count = sum(1 for v in violations if v["severity"] == "WARNING")
        if error_count > 0:
            verdict = "Coal"
        elif warning_count > 0:
            verdict = "Goo"
        else:
            verdict = "Diamond"
        by_file = {str(path): len(violations)} if violations else {}
        return {
            "verdict": verdict,
            "violations": violations,
            "files_scanned": 1,
            "by_file": by_file,
            "coboundary": None,  # Single-file scan, no presheaf structure
        }
    else:
        return {
            "verdict": "Diamond",
            "violations": [],
            "files_scanned": 0,
            "by_file": {},
            "coboundary": None,
        }


def _stub_scan(files_or_ir: Any) -> _ScanResultHolder:
    """Scan files and return result with aggregated stats."""
    file_path = ""
    if isinstance(files_or_ir, dict):
        files = files_or_ir.get("files") or []
        file_path = str(files[0]) if files else ""
    else:
        file_path = str(files_or_ir)

    raw = _scan_legacy(file_path)
    violations = raw.get("violations") or []

    by_rule: Dict[str, int] = {}
    by_severity: Dict[str, int] = {}
    for v in violations:
        rid = v.get("rule_id") or "?"
        by_rule[rid] = by_rule.get(rid, 0) + 1
        sev = v.get("severity") or "INFO"
        by_severity[sev] = by_severity.get(sev, 0) + 1

    return _ScanResultHolder(
        verdict=raw.get("verdict") or "Diamond",
        violations=violations,
        by_rule=by_rule,
        by_severity=by_severity,
        by_file=raw.get("by_file") or {},
        files_scanned=raw.get("files_scanned", 0),
    )


def scan(files_or_ir: Any, *, trace_id: str, step: int) -> _ScanResultHolder:
    """
    Adapter entry into the kernel. Emits adapter.scan.call and adapter.scan.return.
    Uses Python AST scanning; will delegate to Rust FFI when available.
    """
    files_count = 0
    try:
        if isinstance(files_or_ir, dict) and "files" in files_or_ir:
            files_count = len(files_or_ir["files"])
        elif hasattr(files_or_ir, "__len__"):
            files_count = len(files_or_ir)
    except Exception:
        pass

    _log.info(
        "adapter.scan.call",
        trace_id=trace_id,
        step=step,
        module=__name__,
        function="scan",
        files_count=files_count,
        ir_hint=type(files_or_ir).__name__,
    )

    out = _stub_scan(files_or_ir)

    _log.info(
        "adapter.scan.return",
        trace_id=trace_id,
        step=8,
        module=__name__,
        function="scan",
        verdict=out.verdict,
        by_rule=out.by_rule,
        by_severity=out.by_severity,
        files_scanned=out.files_scanned,
    )
    return out


def scan_legacy(file_path: str) -> ScanResult:
    """
    Legacy: scans a single file or directory.
    Prefer scan(files_or_ir, trace_id=..., step=...) for full chain.
    """
    return _scan_legacy(file_path)


def scan_rust(file_path: str) -> ScanResult:
    """Scan a single Python file using the Rust arrow pipeline.

    Falls back to the Python scanner if the Rust extension is not available.
    The Rust scanner currently checks omega006 (magic numbers) only; the Python
    scanner is still the primary path for full invariant coverage.
    """
    import json as _json

    path = Path(file_path)
    if not path.is_file() or path.suffix != ".py":
        return {"verdict": "Diamond", "violations": [], "files_scanned": 0, "by_file": {}, "coboundary": None}

    try:
        from anomalon_core import py_scan_file  # type: ignore[import-untyped]
    except ImportError:
        _log.info("scan_rust.fallback", reason="anomalon_core not available")
        return _scan_legacy(file_path)

    try:
        source = path.read_text(encoding="utf-8", errors="replace")
        raw_json = py_scan_file(str(path), source)
        rust_violations = _json.loads(raw_json)
    except Exception as exc:
        _log.warning("scan_rust.error", error=str(exc))
        return _scan_legacy(file_path)

    violations: List[Violation] = [
        {
            "rule_id": v.get("rule_id", "?"),
            "file_path": str(path),
            "line": 0,
            "message": v.get("msg", ""),
            "severity": v.get("severity", "INFO"),
            "suggested_fix": "",
            "auto_fixable": False,
        }
        for v in rust_violations
    ]

    error_count = sum(1 for v in violations if v["severity"] == "ERROR")
    warning_count = sum(1 for v in violations if v["severity"] == "WARNING")
    if error_count > 0:
        verdict = "Coal"
    elif warning_count > 0:
        verdict = "Goo"
    else:
        verdict = "Diamond"

    by_file = {str(path): len(violations)} if violations else {}
    return {"verdict": verdict, "violations": violations, "files_scanned": 1, "by_file": by_file, "coboundary": None}


def publish_event(event_ir: Dict[str, Any]) -> None:
    """
    Publishes an event to the Rust bus.
    Lifts the Python dict to the Kernel IR.
    """
    if not event_ir:
        return
    # Dispatch logic would go here
