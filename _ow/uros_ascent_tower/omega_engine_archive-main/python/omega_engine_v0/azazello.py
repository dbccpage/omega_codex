"""
--- yaml
id: T004
title: azazello
file_name: azazello.py
file_location: anomalon_kernel/application/engines/
status: Kinetic
invariance_level: Tier 3
logic_system: Offensive Security & Reconnaissance
substrate: Python
sovereign_header:
  agent: Azazello (The Assassin)
  mandate: Penetration Testing & Vulnerability Assessment
  tier: 3
  family: retinue
  protocols:
    - Kernel Penetration (Local)
    - Dependency Analysis (Supply Chain)
    - Fuzzing & Mutation
---

AZAZELLO ENGINE (T004)
======================

The Assassin: Responsible for finding weaknesses in the Kernel ("The Diamond").

Capabilities:
1. Static Analysis: Scan code for security anti-patterns (AST + Regex).
2. Dynamic Analysis: Fuzz testing (via Hypothesis/AFL).
3. Dependency Audit: Check for vulnerable dependencies (Simulated `cargo audit`).
4. Intrusion: Attempt to break invariants defined in the Manifest.

"I hit to kill."
"""

from __future__ import annotations

import ast
import inspect
import random
import re
import string
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

import logging

from anomalon_kernel.domain.primitives.result import Failure, Result, Success

logger = logging.getLogger(__name__)

@dataclass
class Vulnerability:
    """A detected security vulnerability."""
    id: str
    severity: str  # Critical, High, Medium, Low
    description: str
    file_path: str
    line_number: int
    recommendation: str

@dataclass
class AuditReport:
    """Result of an Azazello audit."""
    target: str
    vulnerabilities: list[Vulnerability] = field(default_factory=list)
    score: float = 100.0  # Percentage clean
    summary: str = ""

@dataclass
class FuzzReport:
    """Result of a fuzzing session."""
    target_func: str
    iterations: int
    failures: int
    crashes: list[str] = field(default_factory=list)

class AzazelloEngine:
    """
    AZAZELLO ENGINE (T004) — The Assassin
    =====================================
    
    Conducts offensive security operations against the Kernel.
    """

    # known dangerous patterns
    PATTERNS = [
        (re.compile(r"exec\s*\("), "Critical", "Avoid 'exec()'. Arbitrary code execution risk."),
        (re.compile(r"eval\s*\("), "Critical", "Avoid 'eval()'. Arbitrary code execution risk."),
        (re.compile(r"subprocess\.call\s*\("), "High", "Ensure shell=False or inputs are sanitized."),
        (re.compile(r"requests\.get\s*\("), "Medium", "Verify timeouts are set on network requests."),
        (re.compile(r"password\s*=\s*['\"].+['\"]"), "High", "Hardcoded credential detected."),
        (re.compile(r"api_key\s*=\s*['\"].+['\"]"), "High", "Hardcoded API key detected."),
    ]

    def __init__(self) -> None:
        pass

    def audit_file(self, file_path: Path) -> Result[AuditReport, str]:
        """Scan a single file for vulnerabilities."""
        if not file_path.exists():
            return Failure(f"Target not found: {file_path}")

        logger.info("Azazello: Auditing target", extra={"target": str(file_path)})

        try:
            content = file_path.read_text(encoding="utf-8")
        except Exception as e:
            return Failure(f"Read error: {e}")

        vulnerabilities: list[Vulnerability] = []

        # 1. Regex Scan
        for line_idx, line in enumerate(content.splitlines(), start=1):
            for pattern, severity, desc in self.PATTERNS:
                if pattern.search(line):
                    vulnerabilities.append(Vulnerability(
                        id="REGEX-001",
                        severity=severity,
                        description=desc,
                        file_path=str(file_path),
                        line_number=line_idx,
                        recommendation="Review usage and sanitize inputs."
                    ))

        # 2. AST Scan (if Python)
        if file_path.suffix == ".py":
            try:
                tree = ast.parse(content)
                ast_vulns = self._scan_ast(tree, file_path)
                vulnerabilities.extend(ast_vulns)
            except SyntaxError:
                pass  # Regex scan still valid

        score = max(0.0, 100.0 - (len(vulnerabilities) * 5.0))

        return Success(AuditReport(
            target=str(file_path),
            vulnerabilities=vulnerabilities,
            score=score,
            summary=f"Found {len(vulnerabilities)} potential issues."
        ))

    def fuzz_function(self, func: Callable, iterations: int = 100) -> Result[FuzzReport, str]:
        """
        Attack a function with random inputs based on type hints.
        """
        sig = inspect.signature(func)
        failures = 0
        crashes = []

        logger.info("Azazello: Fuzzing target", extra={"target": func.__name__, "iterations": iterations})

        for i in range(iterations):
            args = []
            kwargs = {}

            try:
                # Generate random inputs
                for name, param in sig.parameters.items():
                    if param.annotation != inspect.Parameter.empty:
                        val = self._generate_fuzz_value(param.annotation)
                    else:
                        val = self._generate_fuzz_value(str) # Default to string

                    if param.kind == inspect.Parameter.KEYWORD_ONLY:
                        kwargs[name] = val
                    else:
                        args.append(val)

                # EXECUTE
                func(*args, **kwargs)

            except Exception as e:
                failures += 1
                crashes.append(f"Iteration {i}: {type(e).__name__}: {e} | Args: {args} Kwargs: {kwargs}")

        return Success(FuzzReport(
            target_func=func.__name__,
            iterations=iterations,
            failures=failures,
            crashes=crashes
        ))

    def _generate_fuzz_value(self, type_hint: Any) -> Any:
        """Generate a random value for a given type."""
        if type_hint == int:
            return random.randint(-10000, 10000)
        if type_hint == float:
            return random.uniform(-10000.0, 10000.0)
        if type_hint == str:
            length = random.randint(0, 100)
            return ''.join(random.choices(string.printable, k=length))
        if type_hint == bool:
            return random.choice([True, False])
        if type_hint == list:
            return [self._generate_fuzz_value(int) for _ in range(random.randint(0, 10))]
        if type_hint == dict:
            return {f"key_{i}": i for i in range(random.randint(0, 5))}
        return None

    def _scan_ast(self, tree: ast.AST, file_path: Path) -> list[Vulnerability]:
        """Perform AST-based security checks."""
        vulns = []

        for node in ast.walk(tree):
            # Check 1: `assert` statements in production code
            if isinstance(node, ast.Assert):
                vulns.append(Vulnerability(
                    id="AST-001",
                    severity="Low",
                    description="Assert used. Asserts are removed in optimized byte code (.pyo).",
                    file_path=str(file_path),
                    line_number=node.lineno,
                    recommendation="Use proper error handling (raise Exception) or logging."
                ))

            # Check 2: `except Exception:` (catch-all) without logging/raise
            if isinstance(node, ast.ExceptHandler):
                if node.type is None or (isinstance(node.type, ast.Name) and node.type.id == "Exception"):
                    # quick heuristic: is it empty or just pass?
                    if len(node.body) == 1 and isinstance(node.body[0], ast.Pass):
                         vulns.append(Vulnerability(
                            id="AST-002",
                            severity="Medium",
                            description="POISON: Bare except: pass. Silencing errors silently.",
                            file_path=str(file_path),
                            line_number=node.lineno,
                            recommendation="Log the error or handle specific exceptions."
                        ))

        return vulns
