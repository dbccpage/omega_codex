"""
--- yaml
title: bindings
file_name: bindings.py
file_location: ~/anomalon/anomalon_kernel/omega_py/bindings.py
status: Diamond
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Python scanner implementation for omega_core. Uses Python's ast module
  to scan files and check invariants. When the Rust FFI is ready, this
  will delegate to anomalon_core; for now it provides working functionality.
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
_IO_MODULES = frozenset({
    "os", "sys", "shutil", "subprocess", "pathlib",
    "socket", "http", "urllib", "requests", "httpx", "aiohttp",
    "sqlite3", "psycopg2", "asyncpg", "sqlalchemy",
    "smtplib", "ftplib",
})
_IO_FUNCTIONS = frozenset({
    "open", "input", "exec", "eval", "compile",
    "exit", "quit", "breakpoint",
})
_IO_METHOD_NAMES = frozenset({
    "write", "read", "send", "recv", "connect", "close",
    "execute", "commit", "rollback",
    "mkdir", "rmdir", "unlink", "remove", "rename",
})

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
# AST Invariant Checkers
# ============================================================================


class OmegaChecker(ast.NodeVisitor):
    """AST visitor that checks for invariant violations."""

    def __init__(
        self,
        file_path: str,
        transitive_effects: dict[str, set[str]] | None = None,
    ):
        self.file_path = file_path
        self.violations: List[Violation] = []
        self.current_layer, self.current_layer_level = _get_layer(file_path)
        # Ω003 state: track imported IO modules and their aliases
        self._io_aliases: set[str] = set()  # names bound to IO modules
        self._current_func: str | None = None  # function scope for Ω003 reports
        # Ω003 enhancement (BOUNTY_025): transitive effect map from dataflow analysis
        self._transitive_effects: dict[str, set[str]] = transitive_effects or {}

    def visit_Module(self, node: ast.Module) -> None:
        """Ω005: Check for missing sovereign YAML header in module docstring."""
        has_yaml_header = False
        if (node.body and isinstance(node.body[0], ast.Expr) and
                isinstance(node.body[0].value, ast.Constant) and
                isinstance(node.body[0].value.value, str)):
            docstring = node.body[0].value.value
            # Check for YAML frontmatter: starts with --- yaml or ---\n and ends with ---
            if ("--- yaml" in docstring or docstring.strip().startswith("---")):
                has_yaml_header = True
        if not has_yaml_header:
            self.violations.append({
                "rule_id": "Ω005",
                "file_path": self.file_path,
                "line": 1,
                "message": "Missing sovereign YAML header in module docstring",
                "severity": "INFO",
                "suggested_fix": "Add '--- yaml\\ntitle: module_name\\n---' header in module docstring",
                "auto_fixable": False,
            })
        self.generic_visit(node)

    def visit_Constant(self, node: ast.Constant) -> None:
        """Ω006: Check for magic numbers."""
        # Skip booleans (True/False are technically int subclass but not magic numbers)
        if isinstance(node.value, bool):
            self.generic_visit(node)
            return
        if isinstance(node.value, (int, float, complex)):
            val_str = str(node.value)
            if val_str not in ALLOWED_NUMBERS:
                self.violations.append({
                    "rule_id": "Ω006",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Magic number '{val_str}' found",
                    "severity": "INFO",
                    "suggested_fix": f"Extract {val_str} to a named constant: MY_CONSTANT = {val_str}",
                    "auto_fixable": False,
                })
        self.generic_visit(node)

    def visit_Import(self, node: ast.Import) -> None:
        """Ω001: Random imports, Ω003: IO imports, Ω009: Layer violations."""
        for alias in node.names:
            # Ω003: Track IO module imports
            root_mod = alias.name.split(".")[0]
            if root_mod in _IO_MODULES:
                self._io_aliases.add(alias.asname or alias.name)
            # Ω001: Check for random imports
            if alias.name == "random" or alias.name.startswith("random."):
                self.violations.append({
                    "rule_id": "Ω001",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Import of '{alias.name}' introduces indeterminism",
                    "severity": "ERROR",
                    "suggested_fix": "Use 'secrets' module for security, or remove randomness for determinism",
                    "auto_fixable": False,
                })
            # Ω009: Check for layer violations
            if self.current_layer_level >= 0:
                import_layer, import_level = _get_import_layer(alias.name)
                if import_level > self.current_layer_level:
                    self.violations.append({
                        "rule_id": "Ω009",
                        "file_path": self.file_path,
                        "line": node.lineno,
                        "message": f"Layer violation: {self.current_layer} importing from {import_layer}",
                        "severity": "ERROR",
                        "suggested_fix": f"Move code to {import_layer} layer, or restructure to avoid cross-layer import",
                        "auto_fixable": False,
                    })
        self.generic_visit(node)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        """Ω001: Random imports, Ω003: IO imports, Ω008: Star imports, Ω009: Layer violations."""
        # Ω003: Track IO module imports (from os import path -> "path" is IO-derived)
        if node.module:
            root_mod = node.module.split(".")[0]
            if root_mod in _IO_MODULES:
                for alias in node.names:
                    if alias.name != "*":
                        self._io_aliases.add(alias.asname or alias.name)
        # Ω001: Check for random imports
        if node.module == "random" or (node.module and node.module.startswith("random.")):
            self.violations.append({
                "rule_id": "Ω001",
                "file_path": self.file_path,
                "line": node.lineno,
                "message": f"Import from '{node.module}' introduces indeterminism",
                "severity": "ERROR",
                "suggested_fix": "Use 'secrets' module for security, or remove randomness for determinism",
                "auto_fixable": False,
            })
        # Ω008: Star imports
        for alias in node.names:
            if alias.name == "*":
                self.violations.append({
                    "rule_id": "Ω008",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Wildcard import from '{node.module}'",
                    "severity": "WARNING",
                    "suggested_fix": f"Replace 'from {node.module} import *' with explicit imports",
                    "auto_fixable": False,
                })
        # Ω009: Layer violations
        if self.current_layer_level >= 0 and node.module:
            import_layer, import_level = _get_import_layer(node.module)
            if import_level > self.current_layer_level:
                self.violations.append({
                    "rule_id": "Ω009",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Layer violation: {self.current_layer} importing from {import_layer}",
                    "severity": "ERROR",
                    "suggested_fix": f"Move code to {import_layer} layer, or restructure to avoid cross-layer import",
                    "auto_fixable": False,
                })
        self.generic_visit(node)

    def visit_ExceptHandler(self, node: ast.ExceptHandler) -> None:
        """Ω007: Check for bare except clauses."""
        if node.type is None:
            self.violations.append({
                "rule_id": "Ω007",
                "file_path": self.file_path,
                "line": node.lineno,
                "message": "Bare except clause (catches all exceptions)",
                "severity": "WARNING",
                "suggested_fix": "Replace 'except:' with 'except Exception:' or specific exception type",
                "auto_fixable": True,
            })
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> None:
        """Ω003: Side-effectful calls, Ω012: Print statements."""
        # Ω003: Detect calls to IO builtins (open, exec, eval, etc.)
        if isinstance(node.func, ast.Name):
            if node.func.id in _IO_FUNCTIONS:
                scope = f" in '{self._current_func}'" if self._current_func else ""
                self.violations.append({
                    "rule_id": "Ω003",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Side-effectful call '{node.func.id}()'{scope}",
                    "severity": "WARNING",
                    "suggested_fix": f"Wrap '{node.func.id}()' in a Result-returning function or mark caller as effectful",
                    "auto_fixable": False,
                })
            # Detect calls via IO-aliased names (e.g., `path.mkdir()` when path came from os)
            elif node.func.id in self._io_aliases:
                scope = f" in '{self._current_func}'" if self._current_func else ""
                self.violations.append({
                    "rule_id": "Ω003",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Side-effectful call via IO import '{node.func.id}()'{scope}",
                    "severity": "WARNING",
                    "suggested_fix": f"Wrap IO call in a Result-returning function",
                    "auto_fixable": False,
                })
        # Ω003: Detect method calls on IO objects (os.path.join is fine, os.remove is not)
        elif isinstance(node.func, ast.Attribute):
            # Check: io_alias.method() where method is effectful
            if (isinstance(node.func.value, ast.Name) and
                    node.func.value.id in self._io_aliases and
                    node.func.attr in _IO_METHOD_NAMES):
                scope = f" in '{self._current_func}'" if self._current_func else ""
                self.violations.append({
                    "rule_id": "Ω003",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": (f"Side-effectful method '{node.func.value.id}."
                                f"{node.func.attr}()'{scope}"),
                    "severity": "WARNING",
                    "suggested_fix": "Wrap IO method call in a Result-returning function",
                    "auto_fixable": False,
                })
        # Ω012: Print statements
        if isinstance(node.func, ast.Name) and node.func.id == "print":
            self.violations.append({
                "rule_id": "Ω012",
                "file_path": self.file_path,
                "line": node.lineno,
                "message": "print() call found (use logging instead)",
                "severity": "INFO",
                "suggested_fix": "Replace print(...) with logger.info(...) or logger.debug(...)",
                "auto_fixable": True,
            })
        self.generic_visit(node)

    def _check_global_mutations(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> None:
        """Ω003: Detect `global` declarations (explicit global mutation)."""
        for child in ast.walk(node):
            if isinstance(child, ast.Global):
                for name in child.names:
                    self.violations.append({
                        "rule_id": "Ω003",
                        "file_path": self.file_path,
                        "line": child.lineno,
                        "message": f"Global mutation: 'global {name}' in '{node.name}'",
                        "severity": "WARNING",
                        "suggested_fix": f"Avoid global state; pass '{name}' as parameter or use a class",
                        "auto_fixable": False,
                    })

    def _check_transitive_effects(
        self, node: ast.FunctionDef | ast.AsyncFunctionDef,
    ) -> None:
        """Ω003 (BOUNTY_025): Flag hidden side effects discovered by dataflow analysis.

        The AlgebraicEffectTracker computes transitive effects via call-graph
        fixed-point iteration. If a function's *only* effects come through
        callees (not direct IO), the basic visitor misses them.  This method
        reports those hidden, transitive effects.
        """
        effects = self._transitive_effects.get(node.name)
        if not effects:
            return
        for effect in sorted(effects):
            self.violations.append({
                "rule_id": "\u03a9003",
                "file_path": self.file_path,
                "line": node.lineno,
                "message": (
                    f"Hidden side effect in '{node.name}' "
                    f"via call chain: {effect}"
                ),
                "severity": "WARNING",
                "suggested_fix": (
                    "Function contains transitive I/O; "
                    "mark as effectful or refactor call chain"
                ),
                "auto_fixable": False,
            })

    def _check_result_return(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
        """Check if return annotation contains Result type."""
        if node.returns is None:
            return False
        # Check for Result in the annotation
        return self._annotation_contains_result(node.returns)

    def _annotation_contains_result(self, ann: ast.expr) -> bool:
        """Recursively check if annotation contains 'Result'."""
        if isinstance(ann, ast.Name):
            return ann.id == "Result"
        elif isinstance(ann, ast.Subscript):
            # Check both the base (e.g., Result[T, E]) and subscript
            if self._annotation_contains_result(ann.value):
                return True
            if isinstance(ann.slice, ast.Tuple):
                return any(self._annotation_contains_result(elt) for elt in ann.slice.elts)
            return self._annotation_contains_result(ann.slice)
        elif isinstance(ann, ast.Attribute):
            return ann.attr == "Result"
        elif isinstance(ann, ast.BinOp):
            # Union types with | operator
            return (self._annotation_contains_result(ann.left) or
                    self._annotation_contains_result(ann.right))
        return False

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        """Ω003: Side effects, Ω004: Missing docstring, Ω010: Non-Result return, Ω011: Mutable defaults."""
        prev_func = self._current_func
        self._current_func = node.name
        # Ω003: Check for global mutations (assignments to module-level names)
        self._check_global_mutations(node)
        # Ω003 (BOUNTY_025): Check transitive side effects via call-graph dataflow
        self._check_transitive_effects(node)
        # Ω004: Check for missing docstring on public functions
        if not node.name.startswith("_"):
            if not (node.body and isinstance(node.body[0], ast.Expr) and
                    isinstance(node.body[0].value, ast.Constant) and
                    isinstance(node.body[0].value.value, str)):
                self.violations.append({
                    "rule_id": "Ω004",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Missing docstring on public function '{node.name}'",
                    "severity": "WARNING",
                    "suggested_fix": f"Add docstring: def {node.name}(...):\\n    '''Description of {node.name}.'''",
                    "auto_fixable": False,
                })
            # Ω010: Check for non-Result return type on public functions
            if not self._check_result_return(node):
                self.violations.append({
                    "rule_id": "Ω010",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Public function '{node.name}' does not return Result type",
                    "severity": "INFO",
                    "suggested_fix": f"Add Result return type: def {node.name}(...) -> Result[T, E]:",
                    "auto_fixable": False,
                })
        # Ω011: Check for mutable default arguments
        for default in node.args.defaults + node.args.kw_defaults:
            if default is not None and isinstance(default, (ast.List, ast.Dict, ast.Set)):
                self.violations.append({
                    "rule_id": "Ω011",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Mutable default argument in function '{node.name}'",
                    "severity": "WARNING",
                    "suggested_fix": "Use None default: def func(arg=None): if arg is None: arg = []",
                    "auto_fixable": False,
                })
        self.generic_visit(node)
        self._current_func = prev_func

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        """Ω003: Side effects, Ω004: Missing docstring, Ω010: Non-Result return, Ω011: Mutable defaults."""
        prev_func = self._current_func
        self._current_func = node.name
        self._check_global_mutations(node)
        self._check_transitive_effects(node)
        # Ω004: Check for missing docstring on public async functions
        if not node.name.startswith("_"):
            if not (node.body and isinstance(node.body[0], ast.Expr) and
                    isinstance(node.body[0].value, ast.Constant) and
                    isinstance(node.body[0].value.value, str)):
                self.violations.append({
                    "rule_id": "Ω004",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Missing docstring on public async function '{node.name}'",
                    "severity": "WARNING",
                    "suggested_fix": f"Add docstring: async def {node.name}(...):\\n    '''Description of {node.name}.'''",
                    "auto_fixable": False,
                })
            # Ω010: Check for non-Result return type on public async functions
            if not self._check_result_return(node):
                self.violations.append({
                    "rule_id": "Ω010",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Public async function '{node.name}' does not return Result type",
                    "severity": "INFO",
                    "suggested_fix": f"Add Result return type: async def {node.name}(...) -> Result[T, E]:",
                    "auto_fixable": False,
                })
        # Ω011: Check for mutable default arguments
        for default in node.args.defaults + node.args.kw_defaults:
            if default is not None and isinstance(default, (ast.List, ast.Dict, ast.Set)):
                self.violations.append({
                    "rule_id": "Ω011",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Mutable default argument in async function '{node.name}'",
                    "severity": "WARNING",
                    "suggested_fix": "Use None default: async def func(arg=None): if arg is None: arg = []",
                    "auto_fixable": False,
                })
        self.generic_visit(node)
        self._current_func = prev_func

    def visit_ClassDef(self, node: ast.ClassDef) -> None:
        """Ω004: Check for missing docstring on public classes."""
        if not node.name.startswith("_"):
            if not (node.body and isinstance(node.body[0], ast.Expr) and
                    isinstance(node.body[0].value, ast.Constant) and
                    isinstance(node.body[0].value.value, str)):
                self.violations.append({
                    "rule_id": "Ω004",
                    "file_path": self.file_path,
                    "line": node.lineno,
                    "message": f"Missing docstring on public class '{node.name}'",
                    "severity": "WARNING",
                    "suggested_fix": f"Add docstring: class {node.name}:\\n    '''Description of {node.name}.'''",
                    "auto_fixable": False,
                })
        self.generic_visit(node)

    def visit_Subscript(self, node: ast.Subscript) -> None:
        """Ω002: Check for Any type usage."""
        if isinstance(node.slice, ast.Name) and node.slice.id == "Any":
            self.violations.append({
                "rule_id": "Ω002",
                "file_path": self.file_path,
                "line": node.lineno,
                "message": "Usage of 'Any' type (universal leak)",
                "severity": "WARNING",
                "suggested_fix": "Replace Any with specific type: str, int, T, Union[X, Y], etc.",
                "auto_fixable": False,
            })
        self.generic_visit(node)


class ImportGraphExtractor(ast.NodeVisitor):
    """Extract import relationships from AST for presheaf construction."""

    def __init__(self, module_name: str):
        self.module_name = module_name
        self.imports: List[tuple[str, str]] = []  # (importer, imported)

    def visit_Import(self, node: ast.Import) -> None:
        """Extract `import x` statements."""
        for alias in node.names:
            # Record edge: this module imports the target module
            imported = alias.name.split(".")[0]  # Get root module
            self.imports.append((self.module_name, imported))
        self.generic_visit(node)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        """Extract `from x import y` statements."""
        if node.module:
            imported = node.module.split(".")[0]  # Get root module
            self.imports.append((self.module_name, imported))
        self.generic_visit(node)


def _extract_imports(file_path: Path, source: str) -> List[tuple[str, str]]:
    """Extract import edges from a Python file."""
    try:
        tree = ast.parse(source, filename=str(file_path))
        # Use file stem as module name (simplified)
        module_name = file_path.stem
        extractor = ImportGraphExtractor(module_name)
        extractor.visit(tree)
        return extractor.imports
    except SyntaxError:
        return []


def _scan_file(file_path: Path) -> List[Violation]:
    """Scan a single Python file for violations."""
    violations: List[Violation] = []
    try:
        source = file_path.read_text(encoding="utf-8", errors="replace")
        tree = ast.parse(source, filename=str(file_path))
        # BOUNTY_025: Compute transitive side effects via dataflow analysis
        transitive: dict[str, set[str]] = {}
        try:
            from anomalon_kernel.application.engines.hardened_lambdas.bounty_025_omega_engine_upgrade_000 import (
                compute_transitive_effects,
            )
            transitive = compute_transitive_effects(source)
        except Exception:
            pass  # Graceful degradation: fall back to direct-only checking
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
                violations.append({
                    "rule_id": rv.get("rule_id", "Unknown"),
                    "file_path": str(file_path),
                    "line": 1,  # FFI currently doesn't return line numbers
                    "message": f"[Rust Topos] {rv.get('msg', '')}",
                    "severity": rv.get("severity", "WARNING"),
                    "suggested_fix": "Fix underlying categorical topology",
                    "auto_fixable": False,
                })
        except ImportError:
            pass  # FFI not strictly required for local dev
        except Exception as e:
            _log.warning("rust_scan_file_error", file_path=str(file_path), error=str(e))
            
    except SyntaxError as e:
        violations.append({
            "rule_id": "Ω000",
            "file_path": str(file_path),
            "line": e.lineno or 0,
            "message": f"Syntax error: {e.msg}",
            "severity": "ERROR",
            "suggested_fix": f"Fix syntax error at line {e.lineno or 'unknown'}: {e.msg}",
            "auto_fixable": False,
        })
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

        # Extract imports for presheaf
        imports = _extract_imports(py_file, source)
        all_imports.extend(imports)

        # Scan for violations
        violations = _scan_file(py_file)
        all_violations.extend(violations)
        if violations:
            by_file[str(py_file)] = len(violations)

        # Aggregate violations by module for presheaf
        module_name = py_file.stem
        if violations:
            if module_name not in violations_by_module:
                violations_by_module[module_name] = {}
            for v in violations:
                rule_id = v["rule_id"]
                violations_by_module[module_name][rule_id] = (
                    violations_by_module[module_name].get(rule_id, 0) + 1
                )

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
