"""Shared context, exact AST/hygiene scanners, subprocess runners, and JSON extractors.

Strict Omega Codex computation code invariants:
- Zero float, complex, or Decimal literals or constructor calls.
- Zero ast.Div operators (use Path.joinpath, //, >>, and fractions.Fraction).
- Zero assert statements (use require / require_eq raising E2EFailure).
- Zero banned imports (cmath, decimal, math, numpy, pandas, random, scipy, statistics).
- Zero Claim Hygiene violations and zero legacy wording violations.
"""

from __future__ import annotations

import ast
import csv
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from typing import Any


PINNED_SIGNED_SUM_COUNT_SHA256 = (
    "46375fa26924783ac462d82e6df647130bf484239116d4d24ab5d4a0a7bb6c75"
)
PINNED_SIGNED_SUM_COUNT_BYTES = 42631
PINNED_SHA256_MANIFEST_DIGEST = (
    "55b3c32a64a69922b4e1e68cc3982928c3c4e68e06d779126bfc3ae8116af0e9"
)
PINNED_ADDENDUM_MANIFEST_DIGEST = (
    "dfa9f5f05f99b24d351012a0156dc35cf8270e49e4162f48b9ef52ab70f327a4"
)
PINNED_REVIEW_BRIDGES_RECEIPT_DIGEST = (
    "0f8a2ac06958cdde8e5ad6a0e2496159da7057e121214d908dbdba3ef127f438"
)
PINNED_BASE_COMMIT = "01bbb3db8af4c7be435f481c7b8779b2dc8d7476"
ALLOWED_SCRATCH_ROOT = Path(os.environ.get("OMEGA_E2E_SCRATCH_ROOT", Path.home().joinpath(".cache", "omega-codex", "reframing"))).expanduser().resolve()
DEFAULT_SCRATCH_PARENT = ALLOWED_SCRATCH_ROOT
DEFAULT_LEAN_BIN_DIR = Path(shutil.which("lake") or "lake").absolute().parent
DEFAULT_CARGO_BIN_DIR = Path(shutil.which("cargo") or "cargo").absolute().parent

FORBIDDEN_IMPORT_ROOTS: frozenset[str] = frozenset(
    {"cmath", "decimal", "math", "numpy", "pandas", "random", "scipy", "statistics"}
)

# Split-join tuples prevent self-matches during raw text scans of this module.
FORBIDDEN_HYPE_PHRASES: tuple[str, ...] = (
    "".join(("pro", "ves")),
    "".join(("pro", "ve")),
    "".join(("pro", "ved")),
    "".join(("pro", "ving")),
    "".join(("guaran", "tees")),
    "".join(("mathema", "tically veri", "fies")),
    "".join(("funda", "mentally")),
    "".join(("true intel", "ligence")),
    "".join(("impos", "sible")),
    "".join(("univer", "sal")),
    "".join(("flaw", "less")),
    "".join(("per", "fectly")),
    "".join(("clear", "ly")),
    "".join(("obvi", "ously")),
    "".join(("sim", "ply")),
    "".join(("mere", "ly")),
    "".join(("weapon", "ized")),
    "".join(("meta", "physics")),
    "".join(("onto", "logy")),
    "".join(("philo", "sophy")),
    "".join(("philoso", "phical")),
)

VAGUE_HANDWAVY_REGEXES: tuple[str, ...] = (
    "".join((r"\bvast", r"ly\s+super", r"ior\b")),
    "".join((r"\bclear", r"ly\s+se", r"en\b")),
    "".join((r"\brap", r"id\s+conver", r"gence\b")),
    "".join((r"\bholds\s+gener", r"ally\b")),
    "".join((r"\bnatur", r"ally\s+fol", r"lows\b")),
    "".join((r"\bintu", r"itive\s+pro", r"of\b")),
    "".join((r"\btriv", r"ial\s+exer", r"cise\b")),
    "".join((r"\bunpre", "ceden", r"ted\b")),
    "".join((r"\bstate[- ]of[- ]the[- ]", r"art\b")),
)

LEGACY_TERM_REGEX = "".join((r"\bad", r"missions?\b"))

CARD_FIELDS: tuple[str, ...] = (
    "Statement",
    "Holds On (Terms)",
    "Discharges / Extends",
    "Counterexamples / Excluded Scope",
    "Lean / Rust / Receipt Pointers",
)

REQUIRED_REPLAY_TOP_LEVEL_KEYS: frozenset[str] = frozenset(
    {
        "schema_version",
        "ranks_over_q",
        "identity_checked_inputs",
        "abs_failure_count",
        "nonneg_rank_sum_lower_bound",
        "winning_family",
        "losing_families",
        "der193_bridge",
        "hadamard_ccz_bridge",
        "party_pseudometric_witnesses",
        "certificates",
    }
)

HEAVY_BUILD_COMMS: frozenset[str] = frozenset(
    {"cargo", "rustc", "lake", "lean", "leanc"}
)

M5_CLEAN_MARKDOWN_TARGETS: tuple[str, ...] = (
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_u0_to_computation_paper.md",
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_u0_to_computation_paper_claim_ledger.md",
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_u0_to_computation_paper_change_log.md",
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/witnessed_difference_erasure_paper.md",
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/witnessed_difference_erasure_paper_change_log.md",
    "dag/derivations/29_computation/der_signed_tensor_crossing_note.md",
    "experiments/chalmers/paper.md",
)

M5_DIFF_SCOPED_MARKDOWN_TARGETS: tuple[str, ...] = (
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/p_vs_np_and_eth_from_genesis.md",
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/COMPUTATION_EVIDENCE_INDEX.md",
    "atlas/external_lean_sources.md",
)

M5_ALL_MARKDOWN_TARGETS: tuple[str, ...] = (
    *M5_CLEAN_MARKDOWN_TARGETS,
    *M5_DIFF_SCOPED_MARKDOWN_TARGETS,
)

EXTERNAL_LEAN_SOURCES_SKIP_HREFS: tuple[str, ...] = (
    "../code/rust/src/checks/checks_g02/",
    "../code/rust/checks/checks_g02/",
)


class E2EFailure(AssertionError):
    """Typed check failure active under both standard and -O Python execution."""


def require(cond: bool, msg: str) -> None:
    if not isinstance(cond, bool) or not cond:
        raise E2EFailure(msg)


def require_eq(actual: Any, expected: Any, msg: str) -> None:
    if isinstance(actual, bool) != isinstance(expected, bool):
        raise E2EFailure(
            f"{msg}: boolean/int type mismatch actual={actual!r} ({type(actual).__name__}) "
            f"vs expected={expected!r} ({type(expected).__name__})"
        )
    if actual != expected:
        raise E2EFailure(f"{msg}: actual={actual!r} != expected={expected!r}")


def require_int(val: Any, msg: str) -> int:
    if type(val) is not int:
        raise E2EFailure(f"{msg}: expected exact int, got {val!r} ({type(val).__name__})")
    return val


def require_bool(val: Any, msg: str) -> bool:
    if type(val) is not bool:
        raise E2EFailure(f"{msg}: expected exact bool, got {val!r} ({type(val).__name__})")
    return val


def require_in(member: Any, container: Any, msg: str) -> None:
    if member not in container:
        raise E2EFailure(f"{msg}: {member!r} not found in {container!r}")


def is_within_allowed_scratch(path: Path) -> bool:
    resolved = path.expanduser().resolve()
    return resolved == ALLOWED_SCRATCH_ROOT or ALLOWED_SCRATCH_ROOT in resolved.parents


def validate_scratch_parent(scratch_dir: Path, repo_root: Path | None = None) -> Path:
    raw_s = str(scratch_dir)
    if raw_s.startswith(("/tmp", "/var/tmp")):
        raise E2EFailure(f"Refusing scratch path in system temp directory: {raw_s}")
    resolved = scratch_dir.expanduser().resolve()
    if not is_within_allowed_scratch(resolved):
        raise E2EFailure(
            f"Scratch directory {resolved} must reside inside {ALLOWED_SCRATCH_ROOT}"
        )
    if repo_root is not None:
        repo_res = repo_root.expanduser().resolve()
        if resolved == repo_res or repo_res in resolved.parents:
            raise E2EFailure(
                f"Scratch directory {resolved} must not equal or reside inside repo_root {repo_res}"
            )
    return resolved


@dataclass(frozen=True)
class CompletedCmd:
    argv: tuple[str, ...]
    returncode: int
    stdout: str
    stderr: str
    stdout_bytes: bytes
    duration_ms: int


@dataclass(frozen=True)
class E2EContext:
    repo_root: Path
    scratch_root: Path
    lean_bin_dir: Path = DEFAULT_LEAN_BIN_DIR
    cargo_bin_dir: Path = DEFAULT_CARGO_BIN_DIR
    expected_branch: str | None = None
    base_commit: str = PINNED_BASE_COMMIT
    lock_timeout_sec: int = 600
    real_codex_root: Path | None = None
    skip_build_lock: bool = False
    enforce_build_lock: bool = False
    _cache: dict[str, Any] = field(default_factory=dict, compare=False, repr=False)

    def tool(self, name: str) -> Path:
        directory = self.cargo_bin_dir if name in {"cargo", "rustc"} else self.lean_bin_dir
        filename = name + ".exe" if os.name == "nt" and not self.skip_build_lock else name
        return directory.joinpath(filename)

    def resolve_codex_tools_root(self) -> Path:
        local_mem = self.repo_root.joinpath("apps", "codex_search", "atlas", "omega_memory.py")
        if local_mem.is_file():
            return self.repo_root
        if self.real_codex_root is not None:
            return self.real_codex_root
        return self.repo_root

    def should_bypass_global_build_lock(self) -> bool:
        if self.enforce_build_lock or self.lock_timeout_sec <= 0:
            return False
        if self.skip_build_lock:
            return True
        return is_within_allowed_scratch(self.lean_bin_dir) and is_within_allowed_scratch(
            self.cargo_bin_dir
        )


@dataclass(frozen=True)
class TestSpec:
    test_id: str
    tier: int
    feature_ids: tuple[str, ...]
    title: str
    external_commands: tuple[str, ...]
    fn: Callable[[E2EContext], dict[str, Any]]


@dataclass(frozen=True)
class TestResult:
    test_id: str
    tier: int
    feature_ids: tuple[str, ...]
    title: str
    status: str
    duration_ms: int
    detail: str
    evidence: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return {
            "detail": self.detail,
            "duration_ms": self.duration_ms,
            "evidence": self.evidence,
            "feature_ids": list(self.feature_ids),
            "status": self.status,
            "test_id": self.test_id,
            "tier": self.tier,
            "title": self.title,
        }


# ---------------------------------------------------------------------------
# Pure-int arithmetic helpers (zero import math, zero ast.Div)
# ---------------------------------------------------------------------------


def int_gcd(a: int, b: int) -> int:
    x = abs(require_int(a, "int_gcd a"))
    y = abs(require_int(b, "int_gcd b"))
    while y != 0:
        x, y = y, x % y
    return x


def int_comb(n: int, k: int) -> int:
    require_int(n, "int_comb n")
    require_int(k, "int_comb k")
    if k < 0 or n < 0 or k > n:
        return 0
    kk = k if k <= n - k else n - k
    num = 1
    for i in range(1, kk + 1):
        num = (num * (n - kk + i)) // i
    return num


def int_isqrt(n: int) -> int:
    require_int(n, "int_isqrt n")
    require(n >= 0, f"int_isqrt requires non-negative integer, got {n}")
    if n < 2:
        return n
    if (n & (n - 1)) == 0:
        bit_pos = n.bit_length() - 1
        if (bit_pos & 1) == 0:
            return 1 << (bit_pos >> 1)
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + (n // x)) >> 1
        if y >= x:
            return x
        x = y


def ceil_log2_pos(n: int) -> int:
    require_int(n, "ceil_log2_pos n")
    require(n >= 1, f"ceil_log2_pos requires n >= 1, got {n}")
    if n == 1:
        return 0
    return (n - 1).bit_length()


# ---------------------------------------------------------------------------
# AST, Claim Hygiene, Terms, and strict JSON scanners
# ---------------------------------------------------------------------------


def scan_source_ast_exactness(source: str, filename: str = "<memory>") -> list[dict[str, Any]]:
    tree = ast.parse(source, filename=filename)
    violations: list[dict[str, Any]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(
                {
                    "detail": repr(node.value),
                    "kind": "float_or_complex_literal",
                    "line": node.lineno,
                }
            )
        elif isinstance(node, ast.Assert):
            violations.append(
                {
                    "detail": "assert is removed by optimized Python",
                    "kind": "optimization_disabled_check",
                    "line": node.lineno,
                }
            )
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {
                "float",
                "complex",
                "Decimal",
            }:
                violations.append(
                    {
                        "detail": f"{node.func.id}(...)",
                        "kind": "forbidden_call",
                        "line": node.lineno,
                    }
                )
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {
                "float",
                "complex",
                "fromhex",
                "Decimal",
            }:
                violations.append(
                    {
                        "detail": f".{node.func.attr}(...)",
                        "kind": "forbidden_call",
                        "line": node.lineno,
                    }
                )
        elif (
            isinstance(node, ast.Subscript)
            and isinstance(node.value, ast.Name)
            and node.value.id == "__builtins__"
            and isinstance(node.slice, ast.Constant)
            and node.slice.value in {"float", "complex", "Decimal"}
        ):
            violations.append(
                {
                    "detail": f"__builtins__[{node.slice.value!r}]",
                    "kind": "forbidden_builtins_lookup",
                    "line": node.lineno,
                }
            )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_IMPORT_ROOTS:
                    violations.append(
                        {
                            "detail": alias.name,
                            "kind": "forbidden_import",
                            "line": node.lineno,
                        }
                    )
        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod in FORBIDDEN_IMPORT_ROOTS:
                violations.append(
                    {
                        "detail": node.module or "",
                        "kind": "forbidden_import",
                        "line": node.lineno,
                    }
                )
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(
                {"detail": "ast.Div", "kind": "true_division", "line": node.lineno}
            )
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(
                {
                    "detail": "ast.Div augassign",
                    "kind": "true_division",
                    "line": node.lineno,
                }
            )
    return violations


def scan_file_ast_exactness(py_path: Path) -> list[dict[str, Any]]:
    raw = py_path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        return [{"detail": "UTF-8 BOM present", "kind": "utf8_bom", "line": 1}]
    return scan_source_ast_exactness(raw.decode("utf-8"), str(py_path))


def scan_text_claim_hygiene(text: str) -> list[dict[str, Any]]:
    violations: list[dict[str, Any]] = []
    for idx, line in enumerate(text.splitlines(), start=1):
        low = line.lower()
        for phrase in FORBIDDEN_HYPE_PHRASES:
            if re.search(rf"\b{re.escape(phrase)}\b", low):
                violations.append({"line": idx, "matched": phrase})
        for pat in VAGUE_HANDWAVY_REGEXES:
            m = re.search(pat, low)
            if m:
                violations.append({"line": idx, "matched": m.group(0)})
    return violations


def scan_text_legacy_terms(text: str) -> list[dict[str, Any]]:
    violations: list[dict[str, Any]] = []
    for idx, line in enumerate(text.splitlines(), start=1):
        for m in re.finditer(LEGACY_TERM_REGEX, line, re.IGNORECASE):
            violations.append({"line": idx, "matched": m.group(0)})
    return violations


def resolve_git_comparison_base(ctx: E2EContext) -> tuple[str | None, str | None, bool]:
    """Resolve (ref_base, inherited_tree_ref, has_head) preferring origin/main over ctx.base_commit."""
    if not ctx.repo_root.joinpath(".git").exists():
        return (None, None, False)
    head_chk = run_cmd(
        ctx,
        ["git", "rev-parse", "--verify", "--quiet", "HEAD^{commit}"],
        cwd=ctx.repo_root,
    )
    has_head = head_chk.returncode == 0 and bool(head_chk.stdout.strip())
    om_chk = run_cmd(
        ctx,
        ["git", "rev-parse", "--verify", "--quiet", "origin/main^{commit}"],
        cwd=ctx.repo_root,
    )
    if om_chk.returncode == 0 and bool(om_chk.stdout.strip()):
        if has_head:
            mb_om = run_cmd(
                ctx,
                ["git", "merge-base", "origin/main", "HEAD"],
                cwd=ctx.repo_root,
            )
            if mb_om.returncode == 0 and bool(mb_om.stdout.strip()):
                return ("origin/main", mb_om.stdout.strip(), True)
        else:
            return ("origin/main", om_chk.stdout.strip(), False)
    bc_chk = run_cmd(
        ctx,
        ["git", "rev-parse", "--verify", "--quiet", f"{ctx.base_commit}^{{commit}}"],
        cwd=ctx.repo_root,
    )
    if bc_chk.returncode == 0 and bool(bc_chk.stdout.strip()):
        if has_head:
            mb_bc = run_cmd(
                ctx,
                ["git", "merge-base", ctx.base_commit, "HEAD"],
                cwd=ctx.repo_root,
            )
            if mb_bc.returncode == 0 and bool(mb_bc.stdout.strip()):
                return (ctx.base_commit, mb_bc.stdout.strip(), True)
        return (ctx.base_commit, bc_chk.stdout.strip(), has_head)
    return (None, None, has_head)


def scan_git_diff_added_lines_claim_hygiene(ctx: E2EContext, rel_path: str) -> list[dict[str, Any]]:
    target = ctx.repo_root.joinpath(*rel_path.split("/"))
    require(target.is_file(), f"Missing target file for diff hygiene check: {target}")
    _ref_base, inherited_ref, _has_head = resolve_git_comparison_base(ctx)
    diff_base = inherited_ref if inherited_ref is not None else ctx.base_commit
    diff_res = run_cmd(
        ctx,
        ["git", "diff", "--no-ext-diff", "--unified=0", diff_base, "--", rel_path],
        cwd=ctx.repo_root,
    )
    require_eq(
        diff_res.returncode,
        0,
        f"git diff against {diff_base} failed on {rel_path}: {diff_res.stderr}",
    )
    added_lines: list[str] = []
    for raw_line in diff_res.stdout.splitlines():
        if raw_line.startswith("+") and not raw_line.startswith("+++"):
            added_lines.append(raw_line[1:])
    if not added_lines:
        return []
    return scan_text_claim_hygiene("\n".join(added_lines))


def _unique_json_fields(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON field {key!r}")
        result[key] = value
    return result


def parse_json_strict_no_floats(raw_bytes: bytes) -> Any:
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise ValueError("UTF-8 BOM present in JSON")
    if b"\r" in raw_bytes:
        raise ValueError("CRLF byte present in JSON; LF-only required")

    def reject_float(tok: str) -> Any:
        raise ValueError(f"Float or special numeric literal {tok!r} forbidden in JSON")

    return json.loads(
        raw_bytes.decode("utf-8"),
        object_pairs_hook=_unique_json_fields,
        parse_float=reject_float,
        parse_constant=reject_float,
    )


def serialize_json_deterministic_lf(payload: Any) -> bytes:
    rendered = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    raw = rendered.encode("utf-8")
    parse_json_strict_no_floats(raw)
    return raw


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def wde_section_bytes(repo_root: Path, rel: str) -> bytes:
    import importlib.util

    code = repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "wde_bundle.py"
    )
    spec = importlib.util.spec_from_file_location("wde_bundle", code)
    if spec is None or spec.loader is None:
        raise FileNotFoundError(code)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    bundle = repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "witnessed_difference_erasure", "evidence_packets_sources.md",
    )
    return module.extract(bundle.read_bytes(), rel)


# ---------------------------------------------------------------------------
# Process-lock guard and subprocess helpers
# ---------------------------------------------------------------------------


def detect_active_heavy_builds(
    ps_output: str | None = None,
    self_pid: int | None = None,
) -> list[tuple[int, str]]:
    own_pid = os.getpid() if self_pid is None else self_pid
    if ps_output is None and os.name == "nt":
        processes = subprocess.run(["tasklist", "/fo", "csv", "/nh"], capture_output=True, check=True)
        active = []
        for row in csv.reader(processes.stdout.decode("utf-8", errors="replace").splitlines()):
            if len(row) >= 2 and row[1].isdigit():
                name, pid = row[0].lower().removesuffix(".exe"), int(row[1])
                if pid != own_pid and name in HEAVY_BUILD_COMMS:
                    active.append((pid, name))
        return active
    if ps_output is None:
        proc = subprocess.run(
            ["ps", "-eo", "pid=,state=,comm="],
            capture_output=True,
            text=True,
            check=True,
        )
        ps_output = proc.stdout
    active: list[tuple[int, str]] = []
    for raw_line in ps_output.splitlines():
        stripped = raw_line.strip()
        if not stripped:
            continue
        if "<defunct>" in stripped.lower():
            continue
        tokens = stripped.split()
        if len(tokens) < 2:
            continue
        try:
            pid = int(tokens[0])
        except ValueError:
            continue
        if pid == own_pid:
            continue
        if (
            len(tokens) >= 3
            and "/" not in tokens[1]
            and Path(tokens[1]).name not in HEAVY_BUILD_COMMS
        ):
            state_tok = tokens[1]
            comm_tok = tokens[2]
        else:
            state_tok = ""
            comm_tok = tokens[1]
        if state_tok and state_tok.upper().startswith(("Z", "X")):
            continue
        comm = Path(comm_tok.strip()).name
        if comm in HEAVY_BUILD_COMMS:
            active.append((pid, comm))
    return active


def acquire_single_build_slot(timeout_sec: int = 600, poll_sec: int = 2) -> None:
    waited = 0
    step = poll_sec if poll_sec >= 1 else 1
    while True:
        active = detect_active_heavy_builds()
        if not active:
            return
        if waited >= timeout_sec:
            raise E2EFailure(
                f"Single-heavy-build lock timed out after {waited}s; active compiler processes: {active}"
            )
        time.sleep(step)
        waited += step


def build_tool_env(
    ctx: E2EContext,
    extra_env: dict[str, str] | None = None,
) -> dict[str, str]:
    env = dict(os.environ)
    path_entries = [str(ctx.lean_bin_dir), str(ctx.cargo_bin_dir)]
    existing_path = env.get("PATH", "")
    if existing_path:
        path_entries.append(existing_path)
    env["PATH"] = os.pathsep.join(path_entries)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONUTF8"] = "1"
    if extra_env:
        env.update(extra_env)
    return env


def python_cmd_prefix() -> list[str]:
    cmd = [sys.executable, "-B"]
    if sys.flags.optimize:
        cmd.append("-" + ("O" * sys.flags.optimize))
    return cmd


def run_cmd(
    ctx: E2EContext,
    argv: Sequence[str],
    cwd: Path | None = None,
    extra_env: dict[str, str] | None = None,
    input_text: str | None = None,
    heavy_build: bool = False,
    cache_key: str | None = None,
    timeout_sec: int = 600,
) -> CompletedCmd:
    if cache_key is not None and cache_key in ctx._cache:
        cached = ctx._cache[cache_key]
        if isinstance(cached, CompletedCmd):
            return cached
    if heavy_build and not ctx.should_bypass_global_build_lock():
        acquire_single_build_slot(timeout_sec=ctx.lock_timeout_sec, poll_sec=2)
    env = build_tool_env(ctx, extra_env=extra_env)
    work_dir = ctx.repo_root if cwd is None else cwd
    t0 = time.monotonic_ns()
    command = list(argv)
    if command[0] == "git" and ctx.skip_build_lock:
        command[1:1] = ["-c", "core.autocrlf=false", "-c", "commit.gpgsign=false"]
    if ctx.skip_build_lock and Path(command[0]).parent in {ctx.lean_bin_dir, ctx.cargo_bin_dir} and Path(command[0]).is_file():
        command = [*python_cmd_prefix(), *command]
    proc = subprocess.run(
        command,
        cwd=str(work_dir),
        env=env,
        input=None if input_text is None else input_text.encode("utf-8"),
        capture_output=True,
        timeout=timeout_sec,
        check=False,
    )
    t1 = time.monotonic_ns()
    dur_ms = (t1 - t0) // 1_000_000
    res = CompletedCmd(
        argv=tuple(str(a) for a in argv),
        returncode=proc.returncode,
        stdout=proc.stdout.decode("utf-8", errors="replace"),
        stderr=proc.stderr.decode("utf-8", errors="replace"),
        stdout_bytes=proc.stdout,
        duration_ms=dur_ms,
    )
    if cache_key is not None:
        ctx._cache[cache_key] = res
    return res


def allocate_scratch_subdir(ctx: E2EContext, label: str) -> Path:
    safe = re.sub(r"[^A-Za-z0-9_.-]+", "_", label)
    counter = int(ctx._cache.get("_scratch_seq", 0)) + 1
    ctx._cache["_scratch_seq"] = counter
    sub = ctx.scratch_root.joinpath(f"{safe}_{counter}")
    sub.mkdir(parents=True, exist_ok=True)
    return sub


# ---------------------------------------------------------------------------
# Lean lexical bypass scan, `lean --stdin` axiom probe, and Rust tuple parser
# ---------------------------------------------------------------------------

HEX_DIGITS: frozenset[str] = frozenset("0123456789abcdefABCDEF")


def _match_lean_char_literal(src: str, i: int) -> int:
    """Return character length of a Lean 4 Char literal starting at src[i], or 0 if none."""
    n = len(src)
    if i >= n or src[i] != "'":
        return 0
    if i > 0 and (src[i - 1].isalnum() or src[i - 1] in ("_", "'", "!", "?")):
        return 0
    if i + 2 < n and src[i + 1] not in ("\\", "'", "\n", "\r") and src[i + 2] == "'":
        return 3
    if i + 3 < n and src[i + 1] == "\\":
        esc = src[i + 2]
        if esc in ("'", '"', "\\", "n", "r", "t", "0") and src[i + 3] == "'":
            return 4
        if (
            esc == "x"
            and i + 5 < n
            and src[i + 3] in HEX_DIGITS
            and src[i + 4] in HEX_DIGITS
            and src[i + 5] == "'"
        ):
            return 6
        if esc == "u":
            if i + 4 < n and src[i + 3] == "{":
                j = i + 4
                while j < n and src[j] in HEX_DIGITS and (j - (i + 4)) < 8:
                    j += 1
                if j > i + 4 and j + 1 < n and src[j] == "}" and src[j + 1] == "'":
                    return (j + 2) - i
            elif (
                i + 7 < n
                and all(src[k] in HEX_DIGITS for k in range(i + 3, i + 7))
                and src[i + 7] == "'"
            ):
                return 8
    return 0


def _lex_strip_lean_source(src: str) -> tuple[str, int, int]:
    """Blank Lean comments, raw/standard string literals, and Char literals; return (cleaned, block_depth, in_str)."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False
    slash = chr(47)
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif block_depth > 0:
            if ch == slash and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == slash:
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" ")
                out.append("\n" if src[i + 1] == "\n" else " ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                in_line_comment = True
                out.append("  ")
                i += 2
            elif ch == slash and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif (
                ch == "r"
                and i + 1 < n
                and (src[i + 1] == "#" or src[i + 1] == '"')
                and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in ("_", "'", "!", "?")))
            ):
                j = i + 1
                hashes = 0
                while j < n and src[j] == "#":
                    hashes += 1
                    j += 1
                if j < n and src[j] == '"':
                    closing = '"' + ("#" * hashes)
                    end_pos = src.find(closing, j + 1)
                    if end_pos >= 0:
                        end_idx = end_pos + len(closing)
                        for k in range(i, end_idx):
                            out.append("\n" if src[k] == "\n" else " ")
                        i = end_idx
                    else:
                        for k in range(i, n):
                            out.append("\n" if src[k] == "\n" else " ")
                        in_string = True
                        i = n
                else:
                    out.append(ch)
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            elif ch == "'":
                clen = _match_lean_char_literal(src, i)
                if clen > 0:
                    out.append(" " * clen)
                    i += clen
                else:
                    out.append(ch)
                    i += 1
            else:
                out.append(ch)
                i += 1
    return ("".join(out), block_depth, 1 if in_string else 0)


def strip_lean_comments_and_strings(src: str) -> str:
    """Blank out Lean -- line comments, nested block comments, strings, and Char literals."""
    cleaned, block_depth, in_str = _lex_strip_lean_source(src)
    require(block_depth == 0, "Unclosed Lean block comment at EOF")
    require(in_str == 0, "Unclosed Lean string literal at EOF")
    return cleaned


def scan_lean_bypass_hazards(lean_src: str) -> dict[str, Any]:
    cleaned, unclosed_block, unclosed_str = _lex_strip_lean_source(lean_src)
    compacted = re.sub(r"\s+", " ", cleaned)
    hazards: dict[str, int] = {
        "axiom_decl": len(re.findall(r"\baxiom\b", cleaned)),
        "opaque_decl": len(re.findall(r"\bopaque\b", cleaned)),
        "unsafe_kw": len(re.findall(r"\bunsafe\b", cleaned)),
        "eval_cmd": len(re.findall(r"#eval\b", cleaned)),
        "exec_cmd": len(re.findall(r"#exec\b", cleaned)),
        "sorry_tok": len(re.findall(r"\bsorry\b", cleaned)),
        "sorryAx_tok": len(re.findall(r"\bsorryAx\b", cleaned)),
        "admit_tok": len(re.findall(r"\badmit\b", cleaned)),
        "native_decide": len(re.findall(r"\bnative_decide\b", cleaned)),
        "of_reduce_bool": len(re.findall(r"\bofReduceBool\b", cleaned)),
        "trust_compiler": len(re.findall(r"\btrustCompiler\b", cleaned)),
        "unsafe_cast": len(re.findall(r"\bunsafeCast\b", cleaned)),
        "run_meta": len(re.findall(r"\brun_meta\b", cleaned)),
        "classical_ns": len(re.findall(r"\bClassical\b", cleaned)),
        "classical_tactic": len(re.findall(r"\bclassical\b", cleaned)),
        "noncomputable_kw": len(re.findall(r"\bnoncomputable\b", cleaned)),
        "attr_bypass": len(
            re.findall(
                r"(?:@\[|(?:(?:local|scoped)\s+)?attribute\s*\[)[^\]]*\b(?:implemented_by|csimp|extern|init)\b[^\]]*\]",
                cleaned,
            )
        ),
        "extern_decl": len(re.findall(r"(?m)^\s*(?:private\s+|protected\s+)?extern\b", cleaned)),
        "auto_implicit_true": 1 if "set_option autoImplicit true" in compacted else 0,
        "import_mathlib": len(re.findall(r"\bimport\s+(?:all\s+)?Mathlib\b", cleaned)),
        "unclosed_block_comment": 1 if unclosed_block > 0 else 0,
        "unclosed_string_literal": unclosed_str,
    }
    auto_implicit_false = "set_option autoImplicit false" in compacted
    total_hazards = sum(hazards.values())
    return {
        "auto_implicit_false_present": auto_implicit_false,
        "hazards": hazards,
        "is_core_clean": (total_hazards == 0 and auto_implicit_false),
        "total_hazards": total_hazards,
    }


def run_lean_collect_axioms_probe(
    ctx: E2EContext,
    workspace_dir: Path,
    module_name: str,
    namespace_prefix: str,
    cache_key: str | None = None,
) -> dict[str, Any]:
    if cache_key is not None and cache_key in ctx._cache:
        return ctx._cache[cache_key]
    require(
        re.match(r"^[A-Za-z_][A-Za-z0-9_.]*$", module_name) is not None,
        f"Invalid Lean module identifier: {module_name!r}",
    )
    nonce = f"OMEGA_E2E_AXIOM_PROBE_{os.getpid()}"
    probe_code = (
        f"import Lean\n"
        f"import {module_name}\n"
        f"open Lean\n"
        f"#eval show MetaM Unit from do\n"
        f"  let env <- getEnv\n"
        f"  let some modIdx := env.getModuleIdx? `{module_name}\n"
        f"    | throwError \"census: module {module_name} is not loaded\"\n"
        f"  let pfx := ({json.dumps(namespace_prefix)} : String)\n"
        f"  let mut declCount : Nat := 0\n"
        f"  let mut thmCount : Nat := 0\n"
        f"  let mut zeroAxCount : Nat := 0\n"
        f"  let mut bad : List String := []\n"
        f"  for (nm, ci) in env.constants.toList do\n"
        f"    let s := nm.toString\n"
        f"    let inMod := env.getModuleIdxFor? nm == some modIdx\n"
        f"    let inNs := s == pfx || s.startsWith (pfx ++ \".\")\n"
        f"    if inMod || (inNs && !(Name.isInternal nm)) then\n"
        f"      let axs <- collectAxioms nm\n"
        f"      let axStrs := (axs.map Name.toString).toList\n"
        f"      let disallowed := axStrs.filter (fun a => a != \"Quot.sound\" && a != \"propext\")\n"
        f"      if !disallowed.isEmpty then\n"
        f"        bad := (s ++ \":\" ++ String.intercalate \",\" disallowed) :: bad\n"
        f"      if !(Name.isInternal nm) then\n"
        f"        declCount := declCount + 1\n"
        f"        match ci with\n"
        f"        | ConstantInfo.thmInfo _ =>\n"
        f"          thmCount := thmCount + 1\n"
        f"          if axStrs.isEmpty then zeroAxCount := zeroAxCount + 1\n"
        f"        | _ => pure ()\n"
        f"  IO.println s!\"{nonce}|decls={{declCount}}|thms={{thmCount}}|zero={{zeroAxCount}}|bad={{String.intercalate \";\" bad}}\"\n"
    )
    lake_bin = str(ctx.tool("lake"))
    cmd_res = run_cmd(
        ctx,
        [lake_bin, "env", "lean", "--stdin"],
        cwd=workspace_dir,
        input_text=probe_code,
        heavy_build=True,
    )
    require_eq(
        cmd_res.returncode,
        0,
        f"Lean collectAxioms probe failed on {module_name}: {cmd_res.stderr}\n{cmd_res.stdout}",
    )
    matched_line = ""
    for line in cmd_res.stdout.splitlines():
        if line.startswith(nonce + "|"):
            matched_line = line.strip()
            break
    require(bool(matched_line), f"Missing nonce line in collectAxioms output: {cmd_res.stdout!r}")
    fields: dict[str, str] = {}
    for seg in matched_line.split("|")[1:]:
        if "=" in seg:
            k, v = seg.split("=", 1)
            fields[k] = v
    bad_raw = fields.get("bad", "")
    bad_entries = [b for b in bad_raw.split(";") if b]
    parsed = {
        "bad_declarations": bad_entries,
        "decl_count": int(fields.get("decls", "0")),
        "module": module_name,
        "namespace": namespace_prefix,
        "theorem_count": int(fields.get("thms", "0")),
        "zero_axiom_theorems": int(fields.get("zero", "0")),
    }
    if cache_key is not None:
        ctx._cache[cache_key] = parsed
    return parsed


def strip_rust_comments(rs_src: str) -> str:
    """Strip Rust line and nested block comments while preserving string literals."""
    out: list[str] = []
    n = len(rs_src)
    i = 0
    slash = chr(47)
    line_cmt = slash + slash
    blk_open = slash + "*"
    blk_close = "*" + slash
    while i < n:
        ch = rs_src[i]
        if rs_src.startswith(line_cmt, i):
            nl = rs_src.find("\n", i + 2)
            if nl < 0:
                out.append(" " * (n - i))
                break
            out.append(" " * (nl - i))
            out.append("\n")
            i = nl + 1
            continue
        if rs_src.startswith(blk_open, i):
            depth = 1
            out.append("  ")
            i += 2
            while i < n and depth > 0:
                if rs_src.startswith(blk_open, i):
                    depth += 1
                    out.append("  ")
                    i += 2
                elif rs_src.startswith(blk_close, i):
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if rs_src[i] == "\n" else " ")
                    i += 1
            continue
        if ch == "r" and i + 1 < n and (rs_src[i + 1] == "#" or rs_src[i + 1] == '"'):
            j = i + 1
            hashes = 0
            while j < n and rs_src[j] == "#":
                hashes += 1
                j += 1
            if j < n and rs_src[j] == '"':
                closing = '"' + ("#" * hashes)
                end_pos = rs_src.find(closing, j + 1)
                if end_pos >= 0:
                    end_idx = end_pos + len(closing)
                    out.append(rs_src[i:end_idx])
                    i = end_idx
                    continue
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                c = rs_src[i]
                out.append(c)
                if c == "\\" and i + 1 < n:
                    out.append(rs_src[i + 1])
                    i += 2
                    continue
                i += 1
                if c == '"':
                    break
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def parse_rust_mutation_tuples(rs_src: str) -> list[tuple[str, str, str]]:
    """Tokenize Rust source and extract (&str, &str, &str) 3-tuples with optional trailing comma."""
    tokens: list[tuple[str, str]] = []
    n = len(rs_src)
    i = 0
    slash = chr(47)
    line_cmt = slash + slash
    blk_open = slash + "*"
    blk_close = "*" + slash

    while i < n:
        ch = rs_src[i]
        if ch in (" ", "\t", "\n", "\r"):
            i += 1
            continue
        if rs_src.startswith(line_cmt, i):
            nl = rs_src.find("\n", i + 2)
            i = n if nl < 0 else nl + 1
            continue
        if rs_src.startswith(blk_open, i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if rs_src.startswith(blk_open, i):
                    depth += 1
                    i += 2
                elif rs_src.startswith(blk_close, i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        if ch == "r" and i + 1 < n and (rs_src[i + 1] == "#" or rs_src[i + 1] == '"'):
            j = i + 1
            hashes = 0
            while j < n and rs_src[j] == "#":
                hashes += 1
                j += 1
            if j < n and rs_src[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                end_pos = rs_src.find(closing, j)
                require(end_pos >= 0, "Unclosed Rust raw string literal")
                tokens.append(("STR", rs_src[j:end_pos]))
                i = end_pos + len(closing)
                continue
        if ch == '"':
            i += 1
            buf: list[str] = []
            closed = False
            while i < n:
                c = rs_src[i]
                if c == '"':
                    i += 1
                    closed = True
                    break
                if c == "\\":
                    require(i + 1 < n, "Trailing backslash in Rust string")
                    esc = rs_src[i + 1]
                    if esc == "n":
                        buf.append("\n")
                        i += 2
                    elif esc == "r":
                        buf.append("\r")
                        i += 2
                    elif esc == "t":
                        buf.append("\t")
                        i += 2
                    elif esc == "\\":
                        buf.append("\\")
                        i += 2
                    elif esc == '"':
                        buf.append('"')
                        i += 2
                    elif esc == "'":
                        buf.append("'")
                        i += 2
                    elif esc == "0":
                        buf.append("\0")
                        i += 2
                    elif esc == "x" and i + 3 < n:
                        buf.append(chr(int(rs_src[i + 2 : i + 4], 16)))
                        i += 4
                    elif esc == "u" and i + 3 < n and rs_src[i + 2] == "{":
                        rb = rs_src.find("}", i + 3)
                        require(rb > i + 3, "Malformed unicode escape in Rust string")
                        buf.append(chr(int(rs_src[i + 3 : rb], 16)))
                        i = rb + 1
                    elif esc == "\n" or (esc == "\r" and i + 2 < n and rs_src[i + 2] == "\n"):
                        i += 3 if esc == "\r" else 2
                        while i < n and rs_src[i] in (" ", "\t", "\n", "\r"):
                            i += 1
                    else:
                        buf.append(esc)
                        i += 2
                else:
                    buf.append(c)
                    i += 1
            require(closed, "Unclosed Rust string literal")
            tokens.append(("STR", "".join(buf)))
            continue
        if ch == "'":
            if i + 2 < n and rs_src[i + 1] == "\\":
                end_q = rs_src.find("'", i + 3)
                if end_q > 0 and end_q - i <= 12:
                    tokens.append(("OTHER", "'"))
                    i = end_q + 1
                    continue
            elif i + 2 < n and rs_src[i + 2] == "'":
                tokens.append(("OTHER", "'"))
                i += 3
                continue
        if ch in ("(", ")", ","):
            tokens.append(("PUNCT", ch))
            i += 1
            continue
        tokens.append(("OTHER", ch))
        i += 1

    out: list[tuple[str, str, str]] = []
    m = len(tokens)
    k = 0
    while k + 6 < m:
        if (
            tokens[k] == ("PUNCT", "(")
            and tokens[k + 1][0] == "STR"
            and tokens[k + 2] == ("PUNCT", ",")
            and tokens[k + 3][0] == "STR"
            and tokens[k + 4] == ("PUNCT", ",")
            and tokens[k + 5][0] == "STR"
        ):
            if tokens[k + 6] == ("PUNCT", ")"):
                out.append((tokens[k + 1][1], tokens[k + 3][1], tokens[k + 5][1]))
                k += 7
                continue
            if k + 7 < m and tokens[k + 6] == ("PUNCT", ",") and tokens[k + 7] == ("PUNCT", ")"):
                out.append((tokens[k + 1][1], tokens[k + 3][1], tokens[k + 5][1]))
                k += 8
                continue
        k += 1
    return out


# ---------------------------------------------------------------------------
# Markdown, five-field claim card, lower-bound triple, and link validators
# ---------------------------------------------------------------------------


def markdown_prose_preserving_lines(md_text: str) -> str:
    out_lines: list[str] = []
    in_fence = False
    fence_char = ""
    fence_len = 0
    for line in md_text.splitlines():
        m = re.match(r"^\s*(`{3,}|~{3,})", line)
        if not in_fence:
            if m:
                in_fence = True
                fence_char = m.group(1)[0]
                fence_len = len(m.group(1))
                out_lines.append("")
            else:
                out_lines.append(line)
        else:
            close_m = re.match(rf"^\s*{re.escape(fence_char)}{{{fence_len},}}\s*$", line)
            if close_m:
                in_fence = False
            out_lines.append("")
    return "\n".join(out_lines)


def slugify_github_heading(heading_text: str) -> str:
    cleaned = re.sub(r"`", "", heading_text.strip().lower())
    cleaned = re.sub(r"[^\w -]", "", cleaned)
    return cleaned.replace(" ", "-")


def extract_markdown_anchors(md_text: str) -> set[str]:
    prose = markdown_prose_preserving_lines(md_text)
    anchors: set[str] = set()
    seen_counts: dict[str, int] = {}
    for m in re.finditer(r"<a\s+(?:id|name)=[\"']([^\"']+)[\"']", md_text):
        anchors.add(m.group(1))
    for line in prose.splitlines():
        hm = re.match(r"^(#{1,6})\s+(.+?)\s*$", line)
        if hm:
            base = slugify_github_heading(hm.group(2))
            if base not in seen_counts:
                seen_counts[base] = 0
                anchors.add(base)
            else:
                seen_counts[base] += 1
                anchors.add(f"{base}-{seen_counts[base]}")
    return anchors


def validate_markdown_relative_links(
    repo_root: Path,
    md_path: Path,
    skip_href_substrings: Sequence[str] = (),
) -> list[str]:
    text = md_path.read_text(encoding="utf-8")
    prose = markdown_prose_preserving_lines(text)
    errors: list[str] = []
    anchor_cache: dict[Path, set[str]] = {}
    root_resolved = repo_root.resolve()

    for line_no, line in enumerate(prose.splitlines(), start=1):
        for m in re.finditer(
            r"(?<!!)\[(?:\[[^\]]*\]|[^\[\]])+\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)",
            line,
        ):
            href = m.group(1).strip()
            if not href or href.startswith(("http://", "https://", "mailto:")):
                continue
            if any(skip_s in href for skip_s in skip_href_substrings):
                continue
            if "#" in href:
                rel_part, frag = href.split("#", 1)
            else:
                rel_part, frag = href, ""
            target = md_path.resolve() if not rel_part else md_path.parent.joinpath(rel_part).resolve()
            try:
                target.relative_to(root_resolved)
            except ValueError:
                errors.append(f"{md_path}:{line_no}: link escapes repo_root: {href}")
                continue
            if not target.exists():
                errors.append(f"{md_path}:{line_no}: missing target file for link {href}")
                continue
            if frag:
                lm = re.match(r"^L(\d+)(?:-L(\d+))?$", frag)
                if lm:
                    start_l = int(lm.group(1))
                    end_l = int(lm.group(2) or lm.group(1))
                    total_lines = len(target.read_text(encoding="utf-8", errors="replace").splitlines())
                    if start_l < 1 or end_l < start_l or end_l > total_lines:
                        errors.append(
                            f"{md_path}:{line_no}: invalid line span #{frag} (file has {total_lines} lines)"
                        )
                elif target.suffix.lower() == ".md":
                    if target not in anchor_cache:
                        anchor_cache[target] = extract_markdown_anchors(
                            target.read_text(encoding="utf-8")
                        )
                    if frag not in anchor_cache[target]:
                        errors.append(f"{md_path}:{line_no}: missing anchor #{frag} in {target.name}")
    return errors


CARD_OPEN_HEADING_RE = re.compile(
    r"\b(open\s+question|open\s+problem|open\s+obligation|unresolved|future\s+work|what\s+remains\s+open|remaining\s+gap|unverified|conjecture|owed\s+bridge)\b",
    re.IGNORECASE,
)
CARD_COMPARATIVE_HEADING_RE = re.compile(
    r"\b(vs\.?|versus|compare|comparison|compared\s+with|citing|citation|relation\s+to|from\s+der-|from\s+owe-|does\s+not\s+discharge|not\s+discharged)\b",
    re.IGNORECASE,
)
CARD_HEADING_EXACT_RE = re.compile(r"^(DER|OWE|IMG|TFQ)-(\d+):\s+(\S.*)$", re.IGNORECASE)
CARD_FIELD_EXACT_RE = re.compile(r"^\s*(?:[-*]\s+)?\*\*([^*]+?)\*\*\s*:?\s+(.+)$")
WITNESS_LINE_EXACT_RE = re.compile(r"^(countermodel|obstructs):\s+(.+)$", re.IGNORECASE)


def _normalize_card_claim_token(prefix: str, num: str) -> str:
    pfx = prefix.upper()
    if pfx in {"DER", "OWE", "IMG"} and len(num) == 1:
        return f"{pfx}-0{num}"
    if pfx in {"DER", "OWE", "IMG"} and len(num) == 2 and num.startswith("0"):
        return f"{pfx}-{num}"
    if pfx in {"DER", "OWE", "IMG"} and len(num) <= 2:
        return f"{pfx}-{int(num):02d}"
    return f"{pfx}-{num}"


def _split_markdown_sections_exact(
    lines: list[str],
) -> list[tuple[tuple[str, ...], str, int, int, str]]:
    """Mirror omega_engine_applications/omega_codex_apps/codex_search/atlas/domain/services/markdown_parser.py section splitting."""
    if not lines:
        return [(("Document",), "Document", 1, 1, "")]
    sections: list[tuple[tuple[str, ...], str, int, int, str]] = []
    in_fence = False
    fence_char = ""
    fence_len = 0
    in_math = False
    heading_stack: dict[int, str] = {}
    cur_start = 1
    cur_lines: list[str] = []
    cur_heading = "Preamble"
    cur_path = ["Preamble"]
    heading_re = re.compile(r"^(#{1,3})\s+(.+?)\s*$")
    fence_open_re = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")

    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()
        m_fence = fence_open_re.match(line)
        if m_fence:
            run, tail = m_fence.group(1), m_fence.group(2)
            ch = run[0]
            rlen = len(run)
            if not in_fence:
                if not (ch == "`" and "`" in tail):
                    in_fence = True
                    fence_char = ch
                    fence_len = rlen
                    cur_lines.append(line)
                    continue
            else:
                if ch == fence_char and rlen >= fence_len and tail.strip() == "":
                    in_fence = False
                    fence_char = ""
                    fence_len = 0
                    cur_lines.append(line)
                    continue
        if not in_fence and stripped.startswith("$$"):
            if stripped == "$$" or stripped.count("$$") == 1:
                in_math = not in_math
            cur_lines.append(line)
            continue
        if not in_fence and not in_math:
            m = heading_re.match(line)
            if m:
                body_text = "\n".join(cur_lines).strip()
                if body_text:
                    sections.append((tuple(cur_path), cur_heading, cur_start, idx - 1, body_text))
                level = len(m.group(1))
                htitle = m.group(2).strip()
                heading_stack[level] = htitle
                for k in list(heading_stack.keys()):
                    if k > level:
                        del heading_stack[k]
                cur_path = [heading_stack[k] for k in sorted(heading_stack.keys())]
                cur_heading = htitle
                cur_start = idx
                cur_lines = [line]
                continue
        cur_lines.append(line)

    body_text = "\n".join(cur_lines).strip()
    if body_text or not sections:
        sections.append((tuple(cur_path), cur_heading, cur_start, len(lines), body_text))
    return sections


def validate_five_field_claim_card_text(md_text: str, rel_path: str) -> dict[str, Any]:
    low_name = Path(rel_path).name.lower()
    for bad_role_word in ("review", "audit", "assessment"):
        require(
            bad_role_word not in low_name,
            f"Claim card filename {rel_path} must not contain {bad_role_word!r} (classified as review)",
        )
    source_lines = md_text.splitlines()
    if source_lines and source_lines[0].strip() == "---":
        close_idx = 1
        while close_idx < len(source_lines) and source_lines[close_idx].strip() != "---":
            close_idx += 1
        require(close_idx < len(source_lines), f"Unclosed YAML frontmatter in {rel_path}")

    sections = _split_markdown_sections_exact(source_lines)
    card_secs: list[tuple[tuple[str, ...], str, int, int, str, re.Match[str]]] = []
    for hpath, htitle, s_ln, e_ln, body in sections:
        hm = CARD_HEADING_EXACT_RE.match(hpath[-1]) if hpath else None
        if hm is not None:
            require(
                not CARD_OPEN_HEADING_RE.search(htitle),
                f"Claim card heading in {rel_path} must not use open-question phrasing: {htitle!r}",
            )
            require(
                not CARD_COMPARATIVE_HEADING_RE.search(htitle),
                f"Claim card heading in {rel_path} must not use comparative phrasing: {htitle!r}",
            )
            card_secs.append((hpath, htitle, s_ln, e_ln, body, hm))

    require_eq(
        len(card_secs),
        1,
        f"Expected 1 canonical claim card heading '# (DER|OWE|IMG|TFQ)-<N>: <Title>' in {rel_path}",
    )
    _hpath, _htitle, start, end, body, hm = card_secs[0]
    assert_id = _normalize_card_claim_token(hm.group(1), hm.group(2))
    title_str = hm.group(3).strip()

    found_fields: list[tuple[str, str]] = []
    for line in body.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        fm = CARD_FIELD_EXACT_RE.match(line)
        if not fm:
            break
        fname = fm.group(1).rstrip(":")
        fval = fm.group(2).strip()
        found_fields.append((fname, fval))

    found_names = tuple(f[0] for f in found_fields)
    require_eq(
        found_names,
        CARD_FIELDS,
        f"Claim card {rel_path} leading bold fields must match exact 5-field order",
    )
    for fname, fval in found_fields:
        require(bool(fval), f"Claim card {rel_path} field {fname!r} must be non-empty")

    fence: str | None = None
    in_math = False
    witness_kinds: set[str] = set()
    for _number, line in enumerate(source_lines[start - 1 : end], start):
        stripped = line.strip()
        marker = re.match(r"^(\x60{3,}|~{3,})", stripped)
        if marker:
            run = marker.group(1)
            if fence is None:
                fence = run
            elif run[0] == fence[0] and len(run) >= len(fence) and not stripped[len(run) :].strip():
                fence = None
            continue
        if not fence and stripped.startswith("$$"):
            if stripped == "$$" or stripped.count("$$") == 1:
                in_math = not in_math
            continue
        if fence or in_math or line.startswith(("    ", "\t")) or stripped.startswith(">"):
            continue
        field_m = CARD_FIELD_EXACT_RE.match(stripped)
        if field_m:
            if field_m.group(1).rstrip(":") != "Counterexamples / Excluded Scope":
                continue
            stripped = field_m.group(2)
        elif stripped.startswith(("- ", "* ")):
            stripped = stripped[2:]
        for part in re.split(
            r"(?<=[.!?])\s+(?=(?:countermodel|obstructs):)",
            stripped,
            flags=re.IGNORECASE,
        ):
            wm = WITNESS_LINE_EXACT_RE.match(part)
            if wm and wm.group(2).strip():
                witness_kinds.add(wm.group(1).lower())

    require(
        "countermodel" in witness_kinds,
        f"Claim card {rel_path} missing 'countermodel:' witness sentence in canonical card section",
    )
    require(
        "obstructs" in witness_kinds,
        f"Claim card {rel_path} missing 'obstructs:' witness sentence in canonical card section",
    )
    return {
        "fields": list(found_names),
        "line_span": [start, end],
        "result_id": assert_id,
        "title": title_str,
        "witness_kinds": sorted(witness_kinds),
    }


def run_scratch_omega_memory_check_card(
    ctx: E2EContext,
    card_path: Path,
    rel_card_path: str = "dag/derivations/29_computation/der_signed_tensor_crossing_note.md",
) -> dict[str, Any]:
    require(card_path.is_file(), f"Missing five-field claim card at {card_path}")
    require(
        ctx.repo_root.joinpath("dag", "derivation_dag.json").is_file(),
        f"Missing dag/derivation_dag.json in target repo_root {ctx.repo_root}",
    )
    card_sha = sha256_file(card_path)
    cache_key = ("scratch_check_card", str(card_path.resolve()), card_sha, rel_card_path)
    if cache_key in ctx._cache:
        return ctx._cache[cache_key]
    md_text = card_path.read_text(encoding="utf-8")
    parsed_meta = validate_five_field_claim_card_text(md_text, rel_card_path)
    result_id = parsed_meta["result_id"]

    codex_root = ctx.resolve_codex_tools_root()
    exporter_script = codex_root.joinpath("apps", "codex_search", "atlas", "export_vertex_ai_markdown.py")
    memory_script = codex_root.joinpath("apps", "codex_search", "atlas", "omega_memory.py")
    require(exporter_script.is_file(), f"Missing exporter script {exporter_script}")
    require(memory_script.is_file(), f"Missing omega_memory.py {memory_script}")

    scratch_dir = allocate_scratch_subdir(ctx, "check_card_git")
    try:
        scratch_repo = scratch_dir.joinpath("repo")
        scratch_export = scratch_dir.joinpath("export")
        scratch_db = scratch_dir.joinpath("omega_memory.sqlite3")
        scratch_repo.mkdir(parents=True, exist_ok=True)
        scratch_export.mkdir(parents=True, exist_ok=True)

        staged_card = scratch_repo.joinpath(*rel_card_path.split("/"))
        staged_card.parent.mkdir(parents=True, exist_ok=True)
        staged_card.write_text(md_text, encoding="utf-8", newline="\n")

        dag_dir = scratch_repo.joinpath("dag")
        dag_dir.mkdir(parents=True, exist_ok=True)
        minimal_dag = {
            "edges": [],
            "nodes": [
                {
                    "bucket": "DERIVED" if result_id.startswith("DER-") else "OWED",
                    "code": "COMP-SIGNED-TENSOR-CROSSING-CARD",
                    "holds_on": ["S0_lean_core_host"],
                    "id": result_id,
                    "layer": "9_COMPUTATION_AND_COMPLEXITY",
                    "statement": parsed_meta["title"],
                    "status_detail": "LEAN4_AND_RUST_VERIFIED",
                    "title": parsed_meta["title"],
                }
            ],
            "schema_version": "1.0.0",
        }
        dag_dir.joinpath("derivation_dag.json").write_bytes(
            serialize_json_deterministic_lf(minimal_dag)
        )

        staged_mem = scratch_repo.joinpath("apps", "codex_search", "atlas", "omega_memory.py")
        staged_mem.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(memory_script, staged_mem)

        git_env = {
            "GIT_AUTHOR_EMAIL": "e2e@omega.local",
            "GIT_AUTHOR_NAME": "OmegaE2E",
            "GIT_COMMITTER_EMAIL": "e2e@omega.local",
            "GIT_COMMITTER_NAME": "OmegaE2E",
            "PYTHONPATH": str(codex_root),
        }
        for git_argv in (
            ["git", "init", "-q"],
            ["git", "add", "."],
            ["git", "commit", "-q", "-m", "stage claim card"],
        ):
            g_res = run_cmd(ctx, git_argv, cwd=scratch_repo, extra_env=git_env)
            require_eq(g_res.returncode, 0, f"Scratch git command failed: {git_argv}: {g_res.stderr}")

        py_prefix = python_cmd_prefix()
        exp_res = run_cmd(
            ctx,
            [
                *py_prefix,
                str(exporter_script),
                "--repo-root",
                str(scratch_repo),
                "--output-dir",
                str(scratch_export),
                "--markdown-only",
            ],
            cwd=scratch_repo,
            extra_env=git_env,
        )
        require_eq(
            exp_res.returncode,
            0,
            f"export_vertex_ai_markdown.py failed on {rel_card_path}: {exp_res.stderr}",
        )

        bld_res = run_cmd(
            ctx,
            [
                *py_prefix,
                str(staged_mem),
                "--db",
                str(scratch_db),
                "build-db",
                "--export-dir",
                str(scratch_export),
            ],
            cwd=scratch_repo,
            extra_env=git_env,
        )
        require_eq(
            bld_res.returncode,
            0,
            f"omega_memory.py build-db failed on {rel_card_path}: {bld_res.stderr}",
        )

        chk_res = run_cmd(
            ctx,
            [
                *py_prefix,
                str(staged_mem),
                "--db",
                str(scratch_db),
                "check-card",
                result_id,
                rel_card_path,
            ],
            cwd=scratch_repo,
            extra_env=git_env,
        )
        require_eq(
            chk_res.returncode,
            0,
            f"omega_memory.py check-card failed on {result_id} {rel_card_path}: {chk_res.stderr}",
        )
        card_out = parse_json_strict_no_floats(chk_res.stdout_bytes.replace(b"\r\n", b"\n"))
        require_eq(tuple(card_out.get("fields", ())), CARD_FIELDS, "check-card fields tuple")

        cards_jsonl = scratch_export.joinpath("result_cards.jsonl")
        require(cards_jsonl.is_file(), f"Missing exported {cards_jsonl}")
        exported_cards = [
            parse_json_strict_no_floats(ln.encode("utf-8"))
            for ln in cards_jsonl.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        matching_cards = [c for c in exported_cards if c.get("result_id") == result_id]
        require_eq(len(matching_cards), 1, f"Expected 1 card for {result_id} in result_cards.jsonl")
        sec_start, sec_end = card_out["line_span"]
        sec_witnesses = [
            w
            for w in matching_cards[0].get("negative_witnesses", [])
            if w.get("source_path") == rel_card_path
            and isinstance(w.get("line_span"), list)
            and len(w["line_span"]) == 2
            and sec_start <= require_int(w["line_span"][0], "witness.line_span[0]") <= sec_end
            and bool(str(w.get("text", "")).strip())
        ]
        exported_kinds = {str(w.get("kind", "")).lower() for w in sec_witnesses}
        require(
            "countermodel" in exported_kinds and "obstructs" in exported_kinds,
            f"result_cards.jsonl missing countermodel/obstructs inside card span [{sec_start}, {sec_end}]: {sec_witnesses!r}",
        )
        card_out["negative_witnesses"] = sec_witnesses
        ctx._cache[cache_key] = card_out
        return card_out
    finally:
        shutil.rmtree(scratch_dir, ignore_errors=True)


def check_lower_bound_triples(prose_text: str, anchor_keywords: Sequence[str]) -> bool:
    """Verify that paragraphs/windows discussing anchor_keywords state task, comparison class, and cost."""
    for paragraph in re.split(r"\n\s*\n", prose_text.lower()):
        if not any(keyword.lower() in paragraph for keyword in anchor_keywords):
            continue
        if "task" in paragraph and any(term in paragraph for term in ("comparison class", "comparison_class")) and "cost" in paragraph:
            return True
    return False


def check_pseudometric_separation_fence(text: str) -> list[str]:
    """Refuse unguarded claims inferring point equality u = v from zero pseudometric distance."""
    prose = markdown_prose_preserving_lines(text)
    violations: list[str] = []
    delim_re = r"[\s$\x60\\()]*"
    imp_re = (
        r"(?:=>|implies|entails|yields|forces|\\implies|\\Rightarrow|\\Longrightarrow"
        r"|->|\\to|\u2192|\u21d2|\u27f9)"
    )
    eq_re = r"(?<![!<>])={1,2}(?!=)"
    bad_patterns = (
        rf"\bd(?:[_^](?:\{{[^}}\n]+\}}|[A-Za-z0-9_\\,'*-]+))*\s*\([^)=\n]+,[^)=\n]+\)\s*{eq_re}\s*0{delim_re}{imp_re}{delim_re}[A-Za-z0-9_\\{{}}']+\s*{eq_re}\s*[A-Za-z0-9_\\{{}}']+",
        rf"\b(?:(?:party|pseudometric)\s+)?distance\s+zero\s+{imp_re}\s+(?:equal|identical|same)\s+(?:parties|points|nodes|vertices)",
        rf"\bzero\s+(?:(?:party|pseudometric)\s+)?distance\s+{imp_re}\s+(?:equal|identical|same)\s+(?:parties|points|nodes|vertices)",
    )
    negation_re = re.compile(
        r"\b(?:does\s+not|do\s+not|need\s+not|cannot|can\s+not|fails?\s+to|never)\s+(?:(?:always|generally|necessarily)\s+)?(?:imply|entail|yield|force|give|establish)\b"
        r"|\bnot\s+(?:imply|implies|entail|entails)\b"
        r"|(?:¬|\\neg)\s*\(\s*[$\\(\x60]*\bd",
        re.IGNORECASE,
    )
    explicit_qual_tokens = (
        "countermodel",
        "counterexample",
        "obstructs:",
        "obstructed by",
        "obstruction to",
        "refut",
        "false",
        "fallacy",
        "invalid",
        "unguarded",
        "metric separation",
        "metric quotient",
        "quotient metric",
        "separated metric",
        "modulo zero-distance",
        "up to zero distance",
    )
    for idx, line in enumerate(prose.splitlines(), start=1):
        low = line.lower()
        if negation_re.search(low) or any(tok in low for tok in explicit_qual_tokens):
            continue
        for pat in bad_patterns:
            if re.search(pat, line, flags=re.IGNORECASE):
                violations.append(
                    f"line {idx}: unguarded pseudometric separation claim: {line.strip()}"
                )
                break
    return violations


# ---------------------------------------------------------------------------
# Normalized semantic JSON extractors and scoped feature verifiers
# ---------------------------------------------------------------------------

NUMERIC_OR_INDEX_JSON_KEYS: frozenset[str] = frozenset(
    {
        "identity_checked_inputs",
        "abs_failure_count",
        "nonneg_rank_sum_lower_bound",
        "X",
        "R",
        "C",
        "x",
        "r",
        "c",
        "crossing",
        "crossing_x",
        "piece_r",
        "piece_c",
        "row",
        "row_split",
        "col",
        "col_split",
        "diag",
        "diag_split",
        "ranks_over_q",
        "ranks_over_f2",
        "t",
        "lambda",
        "parity_zero_checked",
        "c_row",
        "c_col",
        "max_abs",
        "row_ranks",
        "col_ranks",
        "diag_ranks",
        "a_row_ranks",
        "a_col_ranks",
        "k",
        "z",
        "z_direct",
        "direct_scalar",
        "unsplit_scalar",
        "z_r",
        "z_c",
        "branch_r",
        "branch_c",
        "branch_sum",
        "signed_branch_sum",
        "sum_branches",
        "reconstructed_z",
        "reconstructed_scalar",
        "recovered_z",
        "D",
        "D_c",
        "D_d",
        "Q",
        "d_anchor",
        "d_cycle",
        "d_bridge",
        "D_anchor",
        "D_cycle",
        "D_bridge",
        "params",
        "parameters",
        "dims",
        "dimensions",
        "branch_count",
        "branches",
        "num_branches",
        "max_coeff_abs",
        "coeff_bits",
        "max_coeff_bits",
        "max_abs_coeff",
        "branch_arith_ops",
        "sum_branch_ops",
        "branch_ops_total",
        "branch_ops",
        "peak_memory_entries",
        "peak_intermediate_entries",
        "signed_peak_memory",
        "signed_peak_entries",
        "reconstruction_ops",
        "recon_ops",
        "total_arith_ops",
        "signed_total_ops",
        "signed_ops",
        "total_signed_ops",
        "unsplit_min_ops",
        "unsplit_ops",
        "baseline_min_ops",
        "min_ops",
        "ops",
        "unsplit_min_peak",
        "unsplit_peak_entries",
        "baseline_min_peak",
        "min_peak_any_tree",
        "min_peak",
        "peak_at_min_ops",
        "peak",
        "lower_bound",
        "lower_bound_value",
        "lowerBound",
        "lowerBoundValue",
        "nonneg_lower_bound",
        "claimedMinOp",
        "claimed_min_op",
        "claimedMinPk",
        "claimed_min_pk",
        "signed_witness_cost",
        "signedWitnessCost",
        "proposed_value",
        "proposedValue",
        "proposed_cost",
        "signed_cost",
        "signed_rank_sum",
        "branchCount",
        "maxCoeffAbs",
        "coeffBits",
        "branchArithOps",
        "peakMemoryEntries",
        "reconstructionOps",
        "totalArithOps",
        "totalEvaluatedOps",
        "baselineMinOps",
        "baselineMinPeak",
        "checkedDomainSize",
        "denom",
        "denomScale",
        "clauses",
        "num_clauses",
        "max_clause_width",
        "clause_width",
        "max_dedup_degree",
        "models",
        "models_occ",
        "models_full",
        "n",
        "poly_vars",
        "n_primary",
        "num_vars",
        "n_occ",
        "n_unused",
        "m",
        "signed_sum",
        "k2_direct",
        "h3_ccz_h3_000",
        "x012_amplitude_00",
        "ccz_amplitude_000",
        "ccz_amplitude_00",
        "cubic_amplitude_00",
        "x012_amp",
        "amplitude_x012",
        "s_x012",
        "mixed_amplitude_00",
        "mixed_amp_00",
        "amplitude_mixed",
        "h3_mixed_h3_000",
        "amplitude",
        "amplitude_00",
        "num",
        "den",
        "numerator",
        "denominator",
        "p",
        "q",
        "u",
        "v",
        "party_u",
        "party_v",
        "d",
        "distance",
        "dist",
        "value",
        "distance_matrix",
        "distances",
        "matrix",
        "d_matrix",
    }
)

BOOLEAN_PREDICATE_JSON_KEYS: frozenset[str] = frozenset(
    {
        "cnf_nodup",
        "nodup",
        "deduplicated",
        "guard_nodup",
        "all_occur",
        "accepted_k4",
        "accepted",
        "identity_holds",
        "exactIdentityVerified",
        "exact_identity_verified",
        "retainsPiecesAndRule",
        "retains_pieces_and_rule",
        "obstructed",
        "bipartite",
        "valid",
        "mod2_collapse",
        "single_piece_insufficient",
        "semantic_cert",
        "exact_preservation",
        "unitary_scaled",
        "bool_shadow_commutes_with_nat",
        "signed_cancels_at_0",
        "verified",
        "exact",
        "holds",
        "passed",
        "status_ok",
    }
)

AMBIGUOUS_CONTAINER_NUMERIC_KEYS: frozenset[str] = frozenset({"branches", "branch_ops"})

BENCHMARK_DIRECT_METRIC_KEYS: frozenset[str] = frozenset(
    {
        "branch_count",
        "branchCount",
        "branches",
        "num_branches",
        "branch_arith_ops",
        "branchArithOps",
        "sum_branch_ops",
        "branch_ops_total",
        "branch_ops",
        "total_arith_ops",
        "totalArithOps",
        "totalEvaluatedOps",
        "signed_total_ops",
        "signed_ops",
        "total_signed_ops",
        "unsplit_min_ops",
        "unsplit_ops",
        "baseline_min_ops",
        "baselineMinOps",
        "peak_memory_entries",
        "peakMemoryEntries",
        "signed_peak_memory",
        "signed_peak_entries",
        "unsplit_min_peak",
        "unsplit_peak_entries",
        "baseline_min_peak",
        "baselineMinPeak",
    }
)


def validate_no_boolean_on_numeric_keys(
    obj: Any,
    path: str = "root",
    under_numeric_key: bool = False,
) -> None:
    if isinstance(obj, bool):
        if under_numeric_key:
            raise E2EFailure(f"Boolean value {obj!r} forbidden under numeric/index field {path}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            k_str = str(k)
            if k_str in NUMERIC_OR_INDEX_JSON_KEYS:
                child_num = True
            elif k_str in BOOLEAN_PREDICATE_JSON_KEYS or k_str.startswith(("is_", "has_", "can_")):
                child_num = False
            else:
                child_num = under_numeric_key
            validate_no_boolean_on_numeric_keys(v, f"{path}.{k_str}", child_num)
    elif isinstance(obj, (list, tuple)):
        has_bool = any(isinstance(x, bool) for x in obj)
        has_exact_int = any(type(x) is int for x in obj)
        if has_bool and (under_numeric_key or has_exact_int):
            raise E2EFailure(f"Boolean element forbidden in numeric/mixed list at {path}: {obj!r}")
        for idx, elem in enumerate(obj):
            validate_no_boolean_on_numeric_keys(elem, f"{path}[{idx}]", under_numeric_key)


def _validate_top_level_replay_payload(payload: Any, label: str = "Replay --json") -> dict[str, Any]:
    require(isinstance(payload, dict), f"{label} top-level must be a JSON object")
    missing = sorted(REQUIRED_REPLAY_TOP_LEVEL_KEYS - set(payload.keys()))
    require(
        not missing,
        f"{label} missing required top-level keys: {missing}",
    )
    validate_no_boolean_on_numeric_keys(payload, label)
    validate_verdict_and_family_consistency(payload)
    return payload


def load_replay_json(ctx: E2EContext) -> tuple[dict[str, Any], bytes]:
    if "validated_replay_json_pair" in ctx._cache:
        return ctx._cache["validated_replay_json_pair"]
    script = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "code",
        "signed_tensor_reframing_replay.py",
    )
    require(script.is_file(), f"Missing replay CLI script: {script}")
    res = run_cmd(
        ctx,
        [*python_cmd_prefix(), str(script), "--json"],
        cwd=ctx.repo_root,
        cache_key="replay_cli_json",
    )
    require_eq(
        res.returncode,
        0,
        f"signed_tensor_reframing_replay.py --json exited {res.returncode}: {res.stderr}",
    )
    payload = parse_json_strict_no_floats(res.stdout_bytes)
    validated = _validate_top_level_replay_payload(payload, "Replay --json")
    pair = (validated, res.stdout_bytes)
    ctx._cache["validated_replay_json_pair"] = pair
    return pair


def load_committed_receipt_json(ctx: E2EContext) -> tuple[dict[str, Any], bytes]:
    rec_path = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "docs",
        "evidence",
        "signed_tensor_reframing_receipt.json",
    )
    require(rec_path.is_file(), f"Missing receipt {rec_path}")
    raw = rec_path.read_bytes()
    payload = parse_json_strict_no_floats(raw)
    validated = _validate_top_level_replay_payload(payload, "signed_tensor_reframing_receipt.json")
    return validated, raw


def normalize_rank_triple(entry: Any, label: str) -> tuple[int, int, int]:
    if isinstance(entry, list) and len(entry) == 3:
        return (
            require_int(entry[0], f"{label}[0]"),
            require_int(entry[1], f"{label}[1]"),
            require_int(entry[2], f"{label}[2]"),
        )
    if isinstance(entry, dict):
        for k_x, k_r, k_c in (
            ("X", "R", "C"),
            ("x", "r", "c"),
            ("crossing", "piece_r", "piece_c"),
            ("crossing_x", "piece_r", "piece_c"),
        ):
            if k_x in entry and k_r in entry and k_c in entry:
                return (
                    require_int(entry[k_x], f"{label}.{k_x}"),
                    require_int(entry[k_r], f"{label}.{k_r}"),
                    require_int(entry[k_c], f"{label}.{k_c}"),
                )
    raise E2EFailure(f"Unable to normalize (X, R, C) rank triple from {label}: {entry!r}")


def extract_ranks_over_q(payload: dict[str, Any]) -> dict[str, tuple[int, int, int]]:
    roq = payload.get("ranks_over_q")
    require(isinstance(roq, dict), f"ranks_over_q must be dict, got {roq!r}")
    validate_no_boolean_on_numeric_keys(roq, "ranks_over_q")
    out: dict[str, tuple[int, int, int]] = {}
    for canonical, alt in (("row", "row_split"), ("col", "col_split"), ("diag", "diag_split")):
        if canonical in roq:
            out[canonical] = normalize_rank_triple(roq[canonical], f"ranks_over_q.{canonical}")
        elif alt in roq:
            out[canonical] = normalize_rank_triple(roq[alt], f"ranks_over_q.{alt}")
        else:
            raise E2EFailure(f"ranks_over_q missing {canonical!r} split key: {list(roq.keys())}")
    return out


def extract_exact_rational(val: Any, label: str = "rational") -> Fraction:
    if isinstance(val, bool):
        raise E2EFailure(f"{label} must not be boolean: {val!r}")
    if type(val) is int:
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        if "/" in s:
            parts = s.split("/")
            require_eq(len(parts), 2, f"{label} rational string format")
            num = int(parts[0].strip())
            den = int(parts[1].strip())
            require(den != 0, f"{label} zero denominator")
            return Fraction(num, den)
        return Fraction(int(s), 1)
    if isinstance(val, list) and len(val) == 2:
        num = require_int(val[0], f"{label}[0]")
        den = require_int(val[1], f"{label}[1]")
        require(den != 0, f"{label} zero denominator")
        return Fraction(num, den)
    if isinstance(val, dict):
        for kn, kd in (("num", "den"), ("numerator", "denominator"), ("p", "q")):
            if kn in val and kd in val:
                num = require_int(val[kn], f"{label}.{kn}")
                den = require_int(val[kd], f"{label}.{kd}")
                require(den != 0, f"{label} zero denominator")
                return Fraction(num, den)
    raise E2EFailure(f"Cannot parse exact rational at {label} from {val!r}")


def collect_all_ints(obj: Any) -> set[int]:
    found: set[int] = set()
    if type(obj) is int:
        found.add(obj)
    elif isinstance(obj, dict):
        for v in obj.values():
            found.update(collect_all_ints(v))
    elif isinstance(obj, (list, tuple)):
        for v in obj:
            found.update(collect_all_ints(v))
    return found


def collect_dicts_recursive(obj: Any) -> list[dict[str, Any]]:
    found: list[dict[str, Any]] = []
    if isinstance(obj, dict):
        found.append(obj)
        for v in obj.values():
            found.extend(collect_dicts_recursive(v))
    elif isinstance(obj, (list, tuple)):
        for v in obj:
            found.extend(collect_dicts_recursive(v))
    return found


def collect_keyed_dicts_recursive(
    obj: Any,
    key_path: str = "root",
) -> list[tuple[str, dict[str, Any]]]:
    found: list[tuple[str, dict[str, Any]]] = []
    if isinstance(obj, dict):
        found.append((key_path, obj))
        for k, v in obj.items():
            found.extend(collect_keyed_dicts_recursive(v, f"{key_path}.{k}"))
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            found.extend(collect_keyed_dicts_recursive(v, f"{key_path}[{idx}]"))
    return found


def _first_present_int(
    d: dict[str, Any],
    keys: Sequence[str],
    context: str = "record",
) -> int | None:
    for k in keys:
        if k in d and d[k] is not None:
            val = d[k]
            if k in AMBIGUOUS_CONTAINER_NUMERIC_KEYS and isinstance(val, (dict, list, tuple)):
                continue
            if type(val) is not int:
                raise E2EFailure(
                    f"{context}.{k} must be exact int, got {val!r} ({type(val).__name__})"
                )
            return val
    return None


def _extract_unsplit_from_dict(
    d: dict[str, Any],
    context: str = "ledger",
) -> tuple[int | None, int | None]:
    u_ops = _first_present_int(
        d,
        ("unsplit_min_ops", "unsplit_ops", "baseline_min_ops", "baselineMinOps"),
        context,
    )
    if u_ops is None:
        for sub_k in ("unsplit", "baseline"):
            sub_d = d.get(sub_k)
            if isinstance(sub_d, dict):
                u_ops = _first_present_int(
                    sub_d,
                    ("min_ops_any_tree", "min_ops", "unsplit_min_ops", "baseline_min_ops", "baselineMinOps", "ops"),
                    f"{context}.{sub_k}",
                )
                if u_ops is not None:
                    break
    u_pk = _first_present_int(
        d,
        ("unsplit_min_peak", "unsplit_peak_entries", "baseline_min_peak", "baselineMinPeak"),
        context,
    )
    if u_pk is None:
        for sub_k in ("unsplit", "baseline"):
            sub_d = d.get(sub_k)
            if isinstance(sub_d, dict):
                u_pk = _first_present_int(
                    sub_d,
                    (
                        "min_peak_any_tree",
                        "min_peak",
                        "peak_at_min_ops",
                        "unsplit_min_peak",
                        "baseline_min_peak",
                        "baselineMinPeak",
                        "peak",
                    ),
                    f"{context}.{sub_k}",
                )
                if u_pk is not None:
                    break
    return (u_ops, u_pk)


def _has_scalar_benchmark_metric(d: dict[str, Any]) -> bool:
    for k in BENCHMARK_DIRECT_METRIC_KEYS:
        if k in d and d[k] is not None:
            if k in AMBIGUOUS_CONTAINER_NUMERIC_KEYS and isinstance(d[k], (dict, list, tuple)):
                continue
            return True
    return False


def extract_normalized_ledgers(obj: Any) -> list[dict[str, Any]]:
    """Extract normalized 5-parameter DecompCostLedger records with parent unsplit inheritance."""
    out: list[dict[str, Any]] = []
    ledger_child_keys = frozenset(
        {"ledger", "signed", "decomp_ledger", "cost_ledger", "signed_ledger"}
    )

    def _walk_ledgers(
        node: Any,
        inh_u_ops: int | None,
        inh_u_pk: int | None,
        inh_tot_ops: int | None,
    ) -> None:
        if isinstance(node, dict):
            d = node
            bc = _first_present_int(
                d, ("branch_count", "branchCount", "branches", "num_branches"), "ledger"
            )
            b_ops = _first_present_int(
                d,
                ("branch_arith_ops", "branchArithOps", "sum_branch_ops", "branch_ops_total", "branch_ops"),
                "ledger",
            )
            r_ops = _first_present_int(
                d, ("reconstruction_ops", "reconstructionOps", "recon_ops"), "ledger"
            )
            p_mem = _first_present_int(
                d,
                (
                    "peak_memory_entries",
                    "peakMemoryEntries",
                    "peak_intermediate_entries",
                    "signed_peak_memory",
                    "signed_peak_entries",
                ),
                "ledger",
            )
            max_coeff_abs = _first_present_int(
                d, ("max_coeff_abs", "maxCoeffAbs", "max_abs_coeff"), "ledger"
            )
            coeff_bits = _first_present_int(
                d, ("coeff_bits", "coeffBits", "max_coeff_bits"), "ledger"
            )
            if max_coeff_abs is not None:
                require(max_coeff_abs >= 1, f"max_coeff_abs must be >= 1, got {max_coeff_abs}")
            if coeff_bits is not None:
                require(coeff_bits >= 0, f"coeff_bits must be >= 0, got {coeff_bits}")
            if max_coeff_abs is not None and coeff_bits is not None:
                allowed_bits = {ceil_log2_pos(max_coeff_abs), max_coeff_abs.bit_length()}
                require(
                    coeff_bits in allowed_bits,
                    f"coeff_bits ({coeff_bits}) inconsistent with max_coeff_abs ({max_coeff_abs})",
                )
            coeff = max_coeff_abs if max_coeff_abs is not None else coeff_bits

            own_tot_ops = _first_present_int(
                d,
                (
                    "total_arith_ops",
                    "totalArithOps",
                    "totalEvaluatedOps",
                    "signed_total_ops",
                    "signed_ops",
                    "total_signed_ops",
                ),
                "ledger",
            )
            own_u_ops, own_u_pk = _extract_unsplit_from_dict(d, "ledger")
            eff_u_ops = own_u_ops if own_u_ops is not None else inh_u_ops
            eff_u_pk = own_u_pk if own_u_pk is not None else inh_u_pk
            eff_tot_ops = own_tot_ops if own_tot_ops is not None else inh_tot_ops

            if bc is not None and b_ops is not None and r_ops is not None and p_mem is not None:
                out.append(
                    {
                        "branch_arith_ops": b_ops,
                        "branch_count": bc,
                        "coeff_bits": coeff_bits,
                        "coeff_metric": coeff,
                        "max_coeff_abs": max_coeff_abs,
                        "peak_memory_entries": p_mem,
                        "raw": d,
                        "reconstruction_ops": r_ops,
                        "total_arith_ops": (b_ops + r_ops) if eff_tot_ops is None else eff_tot_ops,
                        "unsplit_min_ops": eff_u_ops,
                        "unsplit_min_peak": eff_u_pk,
                    }
                )

            for child_k, child_v in d.items():
                if child_k in ledger_child_keys:
                    _walk_ledgers(child_v, eff_u_ops, eff_u_pk, eff_tot_ops)
                else:
                    _walk_ledgers(child_v, None, None, None)
        elif isinstance(node, (list, tuple)):
            for item in node:
                _walk_ledgers(item, None, None, None)

    _walk_ledgers(obj, None, None, None)
    return out


def _is_leaf_benchmark_dict(d: dict[str, Any]) -> bool:
    unsplit_sub_keys = {
        "min_ops",
        "unsplit_min_ops",
        "baseline_min_ops",
        "baselineMinOps",
        "ops",
        "min_peak",
        "min_peak_any_tree",
        "peak_at_min_ops",
        "peak",
    }
    has_own_metric = (
        _has_scalar_benchmark_metric(d)
        or (
            isinstance(d.get("unsplit"), dict)
            and bool(unsplit_sub_keys.intersection(d["unsplit"].keys()))
        )
        or (
            isinstance(d.get("baseline"), dict)
            and bool(unsplit_sub_keys.intersection(d["baseline"].keys()))
        )
        or (isinstance(d.get("signed"), dict) and _has_scalar_benchmark_metric(d["signed"]))
        or (isinstance(d.get("ledger"), dict) and _has_scalar_benchmark_metric(d["ledger"]))
    )
    if not has_own_metric:
        return False
    if len(extract_normalized_ledgers(d)) > 1:
        return False
    internal_keys = {
        "unsplit",
        "baseline",
        "signed",
        "ledger",
        "decomp_ledger",
        "cost_ledger",
        "signed_ledger",
        "branches",
        "branch_details",
    }
    child_bench_count = 0
    for k, v in d.items():
        if k in internal_keys:
            continue
        if isinstance(v, dict) and _has_scalar_benchmark_metric(v):
            child_bench_count += 1
        elif isinstance(v, list) and any(
            isinstance(it, dict) and _has_scalar_benchmark_metric(it)
            for it in v
        ):
            child_bench_count += 1
    return child_bench_count == 0


def collect_leaf_benchmark_dicts(obj: Any, parent_key: str = "") -> list[tuple[str, dict[str, Any]]]:
    found: list[tuple[str, dict[str, Any]]] = []
    if isinstance(obj, dict):
        if _is_leaf_benchmark_dict(obj):
            return [(parent_key, obj)]
        for k, v in obj.items():
            next_key = f"{parent_key}.{k}" if parent_key else str(k)
            found.extend(collect_leaf_benchmark_dicts(v, next_key))
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            next_key = f"{parent_key}[{idx}]" if parent_key else f"[{idx}]"
            found.extend(collect_leaf_benchmark_dicts(v, next_key))
    return found


def _extract_benchmark_params(d: dict[str, Any], parent_key: str = "") -> list[int] | None:
    for k in ("params", "parameters", "dims", "dimensions"):
        val = d.get(k)
        if isinstance(val, (list, tuple)) and len(val) >= 1:
            return [require_int(x, f"benchmark.{k}") for x in val]
    for ka, kb, kc in (
        ("D", "D_c", "D_d"),
        ("d", "d_c", "d_d"),
        ("d_anchor", "d_cycle", "d_bridge"),
        ("D_anchor", "D_cycle", "D_bridge"),
    ):
        if ka in d and kb in d and kc in d:
            return [
                require_int(d[ka], f"benchmark.{ka}"),
                require_int(d[kb], f"benchmark.{kb}"),
                require_int(d[kc], f"benchmark.{kc}"),
            ]
    for kk in ("k", "num_cells", "cells", "rungs"):
        if kk in d and d[kk] is not None:
            return [require_int(d[kk], f"benchmark.{kk}")]
    for text_cand in (
        str(d.get("name", "")),
        str(d.get("family", "")),
        str(d.get("id", "")),
        str(d.get("label", "")),
        parent_key,
    ):
        m3 = re.search(
            r"(?:fc8?|framed[_-]?crossing8?)[^0-9]*(\d+)[^0-9]+(\d+)[^0-9]+(\d+)",
            text_cand,
            flags=re.IGNORECASE,
        )
        if m3:
            return [int(m3.group(1)), int(m3.group(2)), int(m3.group(3))]
    return None


def find_benchmark_record(
    obj: Any,
    expected_unsplit_ops: int | None = None,
    expected_signed_ops: int | None = None,
    expected_unsplit_peak: int | None = None,
    expected_signed_peak: int | None = None,
    param_tuple: Sequence[int] | None = None,
    family_hint: str | None = None,
) -> dict[str, Any]:
    """Locate a leaf benchmark dict matching param_tuple or structured ops/peak fields."""
    leaves = collect_leaf_benchmark_dicts(obj)
    if family_hint is not None:
        h_low = family_hint.lower()
        hinted = [
            (pkey, d)
            for pkey, d in leaves
            if h_low in pkey.lower()
            or h_low in str(d.get("family", "")).lower()
            or h_low in str(d.get("name", "")).lower()
            or h_low in str(d.get("label", "")).lower()
            or h_low in str(d.get("id", "")).lower()
        ]
        if hinted:
            leaves = hinted

    if param_tuple is not None:
        pt_list = [require_int(x, "param_tuple") for x in param_tuple]
        param_matches = [
            d for pkey, d in leaves if _extract_benchmark_params(d, pkey) == pt_list
        ]
        if len(param_matches) == 1:
            return param_matches[0]
        if len(param_matches) > 1:
            for d in param_matches:
                u_ops = _first_present_int(d, ("unsplit_min_ops", "unsplit_ops", "baseline_min_ops"))
                if u_ops is None and isinstance(d.get("unsplit"), dict):
                    u_ops = _first_present_int(d["unsplit"], ("min_ops", "unsplit_min_ops", "ops"))
                if expected_unsplit_ops is not None and u_ops == expected_unsplit_ops:
                    return d
            return param_matches[0]

    for _pkey, d in leaves:
        s_ops, u_ops, s_pk, u_pk = _extract_ops_and_peaks(d)
        ok = True
        if expected_unsplit_ops is not None and u_ops != expected_unsplit_ops:
            ok = False
        if expected_signed_ops is not None and s_ops != expected_signed_ops:
            ok = False
        if expected_unsplit_peak is not None and u_pk != expected_unsplit_peak:
            ok = False
        if expected_signed_peak is not None and s_pk != expected_signed_peak:
            ok = False
        if ok and (
            expected_unsplit_ops is not None
            or expected_signed_ops is not None
            or expected_unsplit_peak is not None
            or expected_signed_peak is not None
        ):
            return d
    raise E2EFailure(
        f"Benchmark record not found for params={param_tuple}, "
        f"unsplit_ops={expected_unsplit_ops}, signed_ops={expected_signed_ops}"
    )


def _validate_party_id(val: Any, label: str) -> int | str:
    if isinstance(val, bool):
        raise E2EFailure(f"{label} must not be boolean: {val!r}")
    if type(val) is int:
        require(val >= 0, f"{label} party index must be >= 0, got {val}")
        return val
    if isinstance(val, str) and val.strip():
        return val.strip()
    raise E2EFailure(f"{label} must be non-negative int or non-empty str, got {val!r}")


def extract_pseudometric_summary(payload: dict[str, Any]) -> dict[str, Any]:
    pw = payload.get("party_pseudometric_witnesses")
    require(pw is not None, "Missing party_pseudometric_witnesses")
    validate_no_boolean_on_numeric_keys(pw, "party_pseudometric_witnesses")

    matrices: list[list[list[Fraction]]] = []
    matrix_zero_nonsep = False
    pair_zero_nonsep = False
    pair_witness_count = 0

    def _walk_block(
        node: Any,
        enclosing_mat: list[list[Fraction]] | None,
        kpath: str,
    ) -> None:
        nonlocal matrix_zero_nonsep, pair_zero_nonsep, pair_witness_count
        if isinstance(node, dict):
            local_mat = enclosing_mat
            mat_keys = ("distance_matrix", "distances", "matrix", "d_matrix")
            for mk in mat_keys:
                mat_raw = node.get(mk)
                if mat_raw is not None:
                    require(
                        isinstance(mat_raw, list)
                        and len(mat_raw) >= 2
                        and isinstance(mat_raw[0], list),
                        f"{kpath}.{mk} must be >= 2x2 square list",
                    )
                    n_p = len(mat_raw)
                    require(
                        all(isinstance(r, list) and len(r) == n_p for r in mat_raw),
                        f"{kpath}.{mk} must be square {n_p}x{n_p}",
                    )
                    mat_q = [
                        [
                            extract_exact_rational(mat_raw[i][j], f"{kpath}.{mk}[{i}][{j}]")
                            for j in range(n_p)
                        ]
                        for i in range(n_p)
                    ]
                    matrices.append(mat_q)
                    local_mat = mat_q
                    for i in range(n_p):
                        require_eq(mat_q[i][i], Fraction(0, 1), f"d({i},{i}) == 0")
                        for j in range(n_p):
                            require(
                                Fraction(0, 1) <= mat_q[i][j] <= Fraction(1, 1),
                                f"0 <= d({i},{j}) <= 1, got {mat_q[i][j]}",
                            )
                            require_eq(mat_q[i][j], mat_q[j][i], f"d({i},{j}) == d({j},{i})")
                            if i != j and mat_q[i][j] == Fraction(0, 1):
                                matrix_zero_nonsep = True
                            for k in range(n_p):
                                require(
                                    mat_q[i][k] <= mat_q[i][j] + mat_q[j][k],
                                    f"triangle inequality ({i},{j},{k})",
                                )

            kpath_low = kpath.lower()
            is_nonsep_key = any(
                tag in kpath_low
                for tag in ("non_separation", "non-separation", "nonsep", "zero_distance", "zero_dist")
            )
            uk = next((k for k in ("u", "party_u", "left_party", "p1") if k in node), None)
            vk = next((k for k in ("v", "party_v", "right_party", "p2") if k in node), None)
            pair_uv: tuple[Any, Any] | None = None
            if uk is not None and vk is not None:
                pair_uv = (node[uk], node[vk])
            else:
                for pk_pair in ("pair", "parties"):
                    pv = node.get(pk_pair)
                    if (
                        isinstance(pv, list)
                        and len(pv) == 2
                        and any(dk in node for dk in ("d", "distance", "dist", "value"))
                    ):
                        pair_uv = (pv[0], pv[1])
                        break

            if pair_uv is not None:
                pair_witness_count += 1
                u_id = _validate_party_id(pair_uv[0], f"{kpath}.u")
                v_id = _validate_party_id(pair_uv[1], f"{kpath}.v")
                require(
                    type(u_id) is type(v_id),
                    f"{kpath} witness u/v type mismatch: {u_id!r} vs {v_id!r}",
                )
                if is_nonsep_key:
                    require(
                        u_id != v_id,
                        f"Non-separation witness at {kpath} must have distinct parties u != v, got {u_id!r}",
                    )
                d_keys_present = [dk for dk in ("d", "distance", "dist", "value") if dk in node]
                require(len(d_keys_present) >= 1, f"{kpath} pairwise witness missing distance value: {node!r}")
                for dk in d_keys_present:
                    dv = extract_exact_rational(node[dk], f"{kpath}.{dk}")
                    require(
                        Fraction(0, 1) <= dv <= Fraction(1, 1),
                        f"{kpath}.{dk} pairwise witness distance {dv} outside [0, 1]",
                    )
                    if is_nonsep_key:
                        require_eq(
                            dv,
                            Fraction(0, 1),
                            f"Non-separation witness at {kpath}.{dk} must have distance 0, got {dv}",
                        )
                    if u_id == v_id:
                        require_eq(dv, Fraction(0, 1), f"Self-distance d({u_id},{v_id}) must be 0")
                    if local_mat is not None and type(u_id) is int and type(v_id) is int:
                        n_m = len(local_mat)
                        require(
                            0 <= u_id < n_m and 0 <= v_id < n_m,
                            f"Witness indices ({u_id}, {v_id}) out of range for {n_m}x{n_m} matrix",
                        )
                        require_eq(
                            local_mat[u_id][v_id],
                            dv,
                            f"Witness d({u_id},{v_id})={dv} contradicts distance_matrix[{u_id}][{v_id}]={local_mat[u_id][v_id]}",
                        )
                    if u_id != v_id and dv == Fraction(0, 1):
                        pair_zero_nonsep = True

            for child_k, child_v in node.items():
                if child_k in mat_keys:
                    continue
                if isinstance(child_v, (dict, list, tuple)):
                    _walk_block(child_v, local_mat, f"{kpath}.{child_k}")
        elif isinstance(node, (list, tuple)):
            for idx, item in enumerate(node):
                _walk_block(item, enclosing_mat, f"{kpath}[{idx}]")

    _walk_block(pw, None, "party_pseudometric_witnesses")
    require(
        any(len(m) >= 3 for m in matrices),
        "party_pseudometric_witnesses must supply at least one >= 3x3 distance matrix",
    )
    require(
        matrix_zero_nonsep,
        "party_pseudometric_witnesses distance_matrix missing off-diagonal d(u,v) == 0",
    )
    if pair_witness_count > 0:
        require(
            pair_zero_nonsep,
            "party_pseudometric_witnesses pairwise witnesses missing distinct u != v with d(u,v) == 0",
        )
    zero_nonsep_found = matrix_zero_nonsep and (
        pair_zero_nonsep if pair_witness_count > 0 else True
    )
    return {
        "matrices": matrices,
        "matrices_checked": len(matrices),
        "pair_witness_count": pair_witness_count,
        "zero_nonsep_found": zero_nonsep_found,
    }


def _normalize_resource_verdict(d: dict[str, Any], default: str = "") -> str:
    raw_v = d.get("verdict", d.get("regime", d.get("outcome", default)))
    if not isinstance(raw_v, str):
        return ""
    compact = raw_v.strip().replace("_", "").replace("-", "").upper()
    if compact in ("SAVINGCERTIFIED", "NETSAVING"):
        return "SAVING_CERTIFIED"
    if compact in ("OVERHEADDOMINATES", "SAVINGDISAPPEARS"):
        return "OVERHEAD_DOMINATES"
    return raw_v.strip().upper()


def _extract_ops_and_peaks(
    d: dict[str, Any],
) -> tuple[int | None, int | None, int | None, int | None]:
    lgs = extract_normalized_ledgers(d) if _is_leaf_benchmark_dict(d) else []
    s_ops = (
        lgs[0]["total_arith_ops"]
        if lgs
        else _first_present_int(
            d,
            (
                "total_arith_ops",
                "totalArithOps",
                "totalEvaluatedOps",
                "signed_total_ops",
                "signed_ops",
                "total_signed_ops",
            ),
            "verdict",
        )
    )
    if s_ops is None:
        for sub_k in ("signed", "ledger", "decomp_ledger", "cost_ledger", "signed_ledger"):
            sub_d = d.get(sub_k)
            if isinstance(sub_d, dict):
                s_ops = _first_present_int(
                    sub_d,
                    (
                        "total_arith_ops",
                        "totalArithOps",
                        "totalEvaluatedOps",
                        "signed_total_ops",
                        "signed_ops",
                        "total_signed_ops",
                        "ops",
                    ),
                    f"verdict.{sub_k}",
                )
                if s_ops is None:
                    b_sub = _first_present_int(
                        sub_d,
                        (
                            "branch_arith_ops",
                            "branchArithOps",
                            "sum_branch_ops",
                            "branch_ops_total",
                            "branch_ops",
                        ),
                        f"verdict.{sub_k}",
                    )
                    r_sub = _first_present_int(
                        sub_d,
                        ("reconstruction_ops", "reconstructionOps", "recon_ops"),
                        f"verdict.{sub_k}",
                    )
                    if b_sub is not None and r_sub is not None:
                        s_ops = b_sub + r_sub
                if s_ops is not None:
                    break

    u_ops_direct, u_pk_direct = _extract_unsplit_from_dict(d, "verdict")
    u_ops = (
        lgs[0]["unsplit_min_ops"]
        if (lgs and lgs[0]["unsplit_min_ops"] is not None)
        else u_ops_direct
    )

    s_pk = (
        lgs[0]["peak_memory_entries"]
        if lgs
        else _first_present_int(
            d,
            ("peak_memory_entries", "peakMemoryEntries", "signed_peak_memory", "signed_peak_entries"),
            "verdict",
        )
    )
    if s_pk is None:
        for sub_k in ("signed", "ledger", "decomp_ledger", "cost_ledger", "signed_ledger"):
            sub_d = d.get(sub_k)
            if isinstance(sub_d, dict):
                s_pk = _first_present_int(
                    sub_d,
                    (
                        "peak_memory_entries",
                        "peakMemoryEntries",
                        "peak_intermediate_entries",
                        "signed_peak_memory",
                        "signed_peak_entries",
                        "peak",
                    ),
                    f"verdict.{sub_k}",
                )
                if s_pk is not None:
                    break

    u_pk = (
        lgs[0]["unsplit_min_peak"]
        if (lgs and lgs[0]["unsplit_min_peak"] is not None)
        else u_pk_direct
    )
    return (s_ops, u_ops, s_pk, u_pk)


def validate_verdict_and_family_consistency(payload: dict[str, Any]) -> None:
    any_strict_op_saving = False
    for sec_name in ("winning_family", "losing_families", "certificates"):
        sec = payload.get(sec_name)
        if sec is None:
            continue
        for kpath, d in collect_keyed_dicts_recursive(sec, sec_name):
            verdict = _normalize_resource_verdict(d)
            s_ops, u_ops, s_pk, u_pk = _extract_ops_and_peaks(d)
            if sec_name == "winning_family" and s_ops is not None and u_ops is not None and s_ops < u_ops:
                any_strict_op_saving = True
            if verdict == "SAVING_CERTIFIED":
                require(
                    sec_name != "losing_families",
                    f"SAVING_CERTIFIED forbidden inside losing_families at {kpath}: {d!r}",
                )
                family_tag = " ".join(
                    str(x)
                    for x in (
                        kpath,
                        d.get("family", ""),
                        d.get("familyName", ""),
                        d.get("family_name", ""),
                        d.get("name", ""),
                        d.get("label", ""),
                        d.get("id", ""),
                    )
                ).lower()
                require(
                    "ladder" not in family_tag and "series" not in family_tag,
                    f"SAVING_CERTIFIED forbidden on ladder/series record at {kpath}: {d!r}",
                )
                cm_str = str(d.get("cost_measure", d.get("costMeasure", ""))).lower()
                params = _extract_benchmark_params(d, kpath)
                is_mem_win_32_2_2 = sec_name == "winning_family" and params == [32, 2, 2]
                is_mem_scoped = (
                    "memory" in cm_str and "arith" not in cm_str and "op" not in cm_str
                ) or is_mem_win_32_2_2
                if is_mem_scoped:
                    if is_mem_win_32_2_2:
                        require(
                            s_pk is not None and u_pk is not None and 4 * s_pk <= u_pk,
                            f"FC8(32,2,2) SAVING_CERTIFIED requires 4 * signed_peak <= unsplit_peak: {d!r}",
                        )
                    else:
                        require(
                            s_pk is not None and u_pk is not None and s_pk < u_pk,
                            f"Memory-scoped SAVING_CERTIFIED requires signed_peak < unsplit_peak: {d!r}",
                        )
                elif s_ops is not None and u_ops is not None:
                    require(
                        s_ops < u_ops,
                        f"SAVING_CERTIFIED requires strict signed_ops ({s_ops}) < unsplit_ops ({u_ops})",
                    )
                elif s_pk is not None and u_pk is not None:
                    require(
                        s_pk < u_pk,
                        f"SAVING_CERTIFIED without ops requires strict signed_peak ({s_pk}) < unsplit_peak ({u_pk})",
                    )
            elif verdict == "OVERHEAD_DOMINATES":
                if s_ops is not None and u_ops is not None:
                    require(
                        s_ops > u_ops,
                        f"OVERHEAD_DOMINATES requires strict signed_ops ({s_ops}) > unsplit_ops ({u_ops})",
                    )

    if payload.get("winning_family") is not None:
        require(
            any_strict_op_saving,
            "winning_family must contain >= 1 record with strict signed_ops < unsplit_ops",
        )
    lose_sec = payload.get("losing_families")
    if lose_sec is not None:
        lose_leaves = collect_leaf_benchmark_dicts(lose_sec)
        require(len(lose_leaves) >= 2, "losing_families must contain >= 2 benchmark records")
        for pkey, d in lose_leaves:
            s_ops, u_ops, _s_pk, _u_pk = _extract_ops_and_peaks(d)
            require(
                s_ops is not None and u_ops is not None and s_ops > u_ops,
                f"Losing benchmark {pkey!r} must have signed_ops ({s_ops}) > unsplit_ops ({u_ops})",
            )


def extract_certificates_summary(payload: dict[str, Any]) -> dict[str, Any]:
    validate_no_boolean_on_numeric_keys(payload, "certificates_payload")
    validate_verdict_and_family_consistency(payload)
    certs = payload.get("certificates")
    require(certs is not None, "Missing certificates in replay payload")
    raw_dump = json.dumps(certs, sort_keys=True)
    raw_compact = raw_dump.replace("_", "").replace("-", "").upper()
    require(
        "SAVINGCERTIFIED" in raw_compact or "NETSAVING" in raw_compact,
        "certificates missing SAVING_CERTIFIED / netSaving regime",
    )
    require("OVERHEADDOMINATES" in raw_compact, "certificates missing OVERHEAD_DOMINATES regime")

    lb_keys = (
        "lower_bound",
        "lower_bound_value",
        "lowerBound",
        "lowerBoundValue",
        "nonneg_lower_bound",
        "claimedMinOp",
        "claimed_min_op",
    )
    sw_keys = (
        "signed_witness_cost",
        "signedWitnessCost",
        "proposed_value",
        "proposedValue",
        "proposed_cost",
        "signed_cost",
        "signed_rank_sum",
    )

    obstruction_triples: list[tuple[str, str, str]] = []
    obstruction_lower_bounds: list[int] = []
    has_crossing_64_obstruction = False
    semantic_found = False
    explicit_false_semantic = False

    for kpath, d in collect_keyed_dicts_recursive(certs, "certificates"):
        v_norm = _normalize_resource_verdict(d)
        cert_tag = " ".join(
            str(x)
            for x in (
                kpath,
                d.get("family", ""),
                d.get("familyName", ""),
                d.get("family_name", ""),
                d.get("name", ""),
                d.get("label", ""),
                d.get("id", ""),
            )
        ).lower()
        if v_norm == "SAVING_CERTIFIED":
            require(
                "ladder" not in cert_tag and "series" not in cert_tag,
                f"SAVING_CERTIFIED forbidden on ladder/series certificate at {kpath}: {d!r}",
            )

        if "semantic_cert" in d:
            semantic = d["semantic_cert"]
            if isinstance(semantic, dict):
                for field in ("verified", "exact_identity_verified", "retains_pieces_coefficients_and_rule"):
                    require(semantic.get(field) is True, f"{kpath}.semantic_cert.{field} must be true")
                branches = semantic.get("branch_evals")
                require(isinstance(branches, list) and len(branches) == semantic["branch_count"], f"{kpath}.semantic_cert branch count")
                total = sum(require_int(b["coeff"], "branch coefficient") * require_int(b["scalar"], "branch scalar") for b in branches)
                require_eq(total, semantic["reconstructed_scaled_scalar"], f"{kpath}.semantic_cert branch sum")
                require_eq(total, semantic["denom_scale"] * semantic["target_unsplit_scalar"], f"{kpath}.semantic_cert reconstruction")
            else:
                require(semantic is True, f"{kpath}.semantic_cert must be true")
            semantic_found = True

        for bk in (
            "exact_preservation",
            "identity_holds",
            "exactIdentityVerified",
            "exact_identity_verified",
            "retainsPiecesAndRule",
            "retains_pieces_and_rule",
        ):
            if bk in d:
                require(d[bk] is True, f"{kpath}.{bk} must be True, got {d[bk]!r}")
                semantic_found = True
        if "semantic" in d:
            if d["semantic"] is False:
                explicit_false_semantic = True
            else:
                semantic_found = True
        if str(d.get("kind", "")).lower().startswith("semantic") or str(
            d.get("cert_type", "")
        ).lower().startswith("semantic"):
            semantic_found = True

        lb_val = _first_present_int(d, lb_keys, kpath)
        sw_val = _first_present_int(d, sw_keys, kpath)
        if lb_val is not None:
            require(lb_val >= 1, f"{kpath} obstruction lower_bound must be >= 1, got {lb_val}")
            obstruction_lower_bounds.append(lb_val)
        if sw_val is not None:
            require(sw_val >= 0, f"{kpath} signed_witness_cost must be >= 0, got {sw_val}")
        if lb_val is not None and sw_val is not None:
            require(
                sw_val < lb_val,
                f"{kpath} signed_witness_cost ({sw_val}) must be strictly < lower_bound ({lb_val})",
            )
        if "obstructed" in d:
            require(d["obstructed"] is True, f"{kpath}.obstructed must be True")

        is_child_spec_only = kpath.endswith((".spec", ".scope")) and lb_val is None and sw_val is None
        if not is_child_spec_only:
            spec_src = (
                d["spec"]
                if isinstance(d.get("spec"), dict)
                else (d["scope"] if isinstance(d.get("scope"), dict) else d)
            )
            for fld_k in ("task", "comparison_class", "comparisonClass", "cost_measure", "costMeasure"):
                if fld_k in spec_src and spec_src[fld_k] is not None:
                    require(
                        isinstance(spec_src[fld_k], str) and bool(spec_src[fld_k].strip()),
                        f"{kpath}.{fld_k} must be non-empty str",
                    )
            t_val = spec_src.get("task")
            c_val = spec_src.get("comparison_class", spec_src.get("comparisonClass"))
            m_val = spec_src.get("cost_measure", spec_src.get("costMeasure", spec_src.get("cost")))
            if (
                isinstance(t_val, str)
                and t_val.strip()
                and isinstance(c_val, str)
                and c_val.strip()
                and isinstance(m_val, str)
                and m_val.strip()
            ):
                triple = (t_val.strip(), c_val.strip(), m_val.strip())
                obstruction_triples.append(triple)
                comb_text = f"{kpath} {t_val} {c_val} {m_val}".lower()
                is_nonneg_3bit_obs = (
                    any(
                        w in comb_text
                        for w in ("nonneg", "r' + c'", "r'+c'", "rank sum", "rank_sum", "rrow + rcol")
                    )
                    and "lambda" not in comb_text
                    and "t=2" not in comb_text
                )
                if lb_val == 64:
                    if sw_val is not None and is_nonneg_3bit_obs:
                        require_eq(
                            sw_val,
                            16,
                            f"{kpath} 3-bit crossing obstruction signed_witness_cost must equal 16, got {sw_val}",
                        )
                    has_crossing_64_obstruction = True

    require(not explicit_false_semantic, "certificates semantic field must not be False")
    require(semantic_found or "SemanticCert" in raw_dump, "certificates missing SemanticCert")
    require(
        len(obstruction_triples) >= 1,
        "certificates missing ObstructionResourceCert with non-empty (task, comparison_class, cost_measure)",
    )
    require(
        has_crossing_64_obstruction,
        "certificates missing ObstructionResourceCert with (task, comparison_class, cost_measure) and lower_bound == 64",
    )
    return {
        "has_crossing_64_obstruction": has_crossing_64_obstruction,
        "has_overhead_dominates": True,
        "has_saving_certified": True,
        "obstruction_lower_bounds": obstruction_lower_bounds,
        "obstruction_triples": obstruction_triples,
        "semantic_found": True,
    }


def verify_fi10_benchmarks(payload: dict[str, Any]) -> dict[str, Any]:
    """Validate isolated FC8 winning/memory records, Ladder2x(k+1), and structural SeriesCells."""
    validate_no_boolean_on_numeric_keys(payload, "fi10")
    validate_verdict_and_family_consistency(payload)

    win = payload.get("winning_family")
    lose = payload.get("losing_families")
    require(win is not None and lose is not None, "Missing winning_family or losing_families")

    fc32 = find_benchmark_record(win, expected_unsplit_ops=343941120, param_tuple=(32, 2, 4))
    lg32_list = extract_normalized_ledgers(fc32)
    require(len(lg32_list) >= 1, "FC8(32,2,4) missing normalized ledger")
    lg32 = lg32_list[0]
    require_eq(lg32["branch_count"], 2, "FC8(32,2,4) branch_count")
    require_eq(lg32["unsplit_min_ops"], 343941120, "FC8(32,2,4) unsplit_min_ops")
    require_eq(lg32["branch_arith_ops"], 287310848, "FC8(32,2,4) branch_arith_ops")
    require(1 <= lg32["reconstruction_ops"] <= 4, "FC8(32,2,4) reconstruction_ops in [1, 4]")
    require_eq(
        lg32["total_arith_ops"],
        lg32["branch_arith_ops"] + lg32["reconstruction_ops"],
        "FC8(32,2,4) total_arith_ops",
    )
    require(lg32["total_arith_ops"] < 343941120, "FC8(32,2,4) strict op saving")
    require_eq(lg32["peak_memory_entries"], 524288, "FC8(32,2,4) signed peak memory")
    require(
        lg32["unsplit_min_peak"] in {1048576, 4194304},
        f"FC8(32,2,4) unsplit peak must be 1048576 or 4194304, got {lg32['unsplit_min_peak']!r}",
    )

    fc64 = find_benchmark_record(win, expected_unsplit_ops=2751496192, param_tuple=(64, 2, 4))
    lg64_list = extract_normalized_ledgers(fc64)
    require(len(lg64_list) >= 1, "FC8(64,2,4) missing normalized ledger")
    lg64 = lg64_list[0]
    require_eq(lg64["branch_count"], 2, "FC8(64,2,4) branch_count")
    require_eq(lg64["unsplit_min_ops"], 2751496192, "FC8(64,2,4) unsplit_min_ops")
    require_eq(lg64["branch_arith_ops"], 2290091008, "FC8(64,2,4) branch_arith_ops")
    require(1 <= lg64["reconstruction_ops"] <= 4, "FC8(64,2,4) reconstruction_ops in [1, 4]")
    require_eq(
        lg64["total_arith_ops"],
        lg64["branch_arith_ops"] + lg64["reconstruction_ops"],
        "FC8(64,2,4) total_arith_ops",
    )
    require(lg64["total_arith_ops"] < 2751496192, "FC8(64,2,4) strict op saving")
    require_eq(lg64["peak_memory_entries"], 2097152, "FC8(64,2,4) signed peak memory")
    if lg64["unsplit_min_peak"] is not None:
        require(
            lg64["unsplit_min_peak"] in {4194304, 16777216},
            f"FC8(64,2,4) unsplit peak must be 4194304 or 16777216, got {lg64['unsplit_min_peak']!r}",
        )

    fc128 = find_benchmark_record(win, expected_unsplit_ops=1260573032448, param_tuple=(128, 2, 32))
    lg128_list = extract_normalized_ledgers(fc128)
    require(len(lg128_list) >= 1, "FC8(128,2,32) missing normalized ledger")
    lg128 = lg128_list[0]
    require_eq(lg128["branch_count"], 2, "FC8(128,2,32) branch_count")
    require_eq(lg128["unsplit_min_ops"], 1260573032448, "FC8(128,2,32) unsplit_min_ops")
    require_eq(lg128["branch_arith_ops"], 627098780672, "FC8(128,2,32) branch_arith_ops")
    require(1 <= lg128["reconstruction_ops"] <= 4, "FC8(128,2,32) reconstruction_ops in [1, 4]")
    require_eq(
        lg128["total_arith_ops"],
        lg128["branch_arith_ops"] + lg128["reconstruction_ops"],
        "FC8(128,2,32) total_arith_ops",
    )
    require(2 * lg128["total_arith_ops"] < lg128["unsplit_min_ops"], "FC8(128,2,32) >2x op saving")

    fc32_mem = find_benchmark_record(win, expected_signed_peak=131072, param_tuple=(32, 2, 2))
    lg_mem_list = extract_normalized_ledgers(fc32_mem)
    require(len(lg_mem_list) >= 1, "FC8(32,2,2) missing normalized ledger")
    lg_mem = lg_mem_list[0]
    require_eq(lg_mem["branch_count"], 2, "FC8(32,2,2) branch_count")
    require_eq(lg_mem["peak_memory_entries"], 131072, "FC8(32,2,2) signed peak memory")
    require(
        lg_mem["unsplit_min_peak"] in {524288, 1048576},
        f"FC8(32,2,2) unsplit peak must be 524288 or 1048576, got {lg_mem['unsplit_min_peak']!r}",
    )
    require(
        lg_mem["unsplit_min_peak"] >= 4 * lg_mem["peak_memory_entries"],
        "FC8(32,2,2) >= 4x peak memory reduction",
    )
    if lg_mem["unsplit_min_ops"] is not None:
        require_eq(lg_mem["unsplit_min_ops"], 88088576, "FC8(32,2,2) unsplit_min_ops")
        require(
            lg_mem["branch_arith_ops"] in {111150080, 145227776},
            f"FC8(32,2,2) branch_arith_ops must be 111150080 or 145227776, got {lg_mem['branch_arith_ops']!r}",
        )
        require(1 <= lg_mem["reconstruction_ops"] <= 4, "FC8(32,2,2) reconstruction_ops in [1, 4]")
        require_eq(
            lg_mem["total_arith_ops"],
            lg_mem["branch_arith_ops"] + lg_mem["reconstruction_ops"],
            "FC8(32,2,2) total_arith_ops",
        )
        require(lg_mem["total_arith_ops"] > lg_mem["unsplit_min_ops"], "FC8(32,2,2) ops increase")

    ladder_specs = (
        (1, 2, 272, 10304),
        (2, 4, 6176, 116864),
        (3, 8, 16416, 512256),
    )
    ladder_ledgers: dict[int, dict[str, Any]] = {}
    for k_l, exp_b, exp_u, exp_bops in ladder_specs:
        lrec = find_benchmark_record(
            lose,
            expected_unsplit_ops=exp_u,
            param_tuple=(k_l,),
            family_hint="ladder",
        )
        llg_list = extract_normalized_ledgers(lrec)
        require(len(llg_list) >= 1, f"Ladder k={k_l} missing ledger")
        llg = llg_list[0]
        require_eq(llg["branch_count"], exp_b, f"Ladder k={k_l} branch_count")
        require_eq(llg["unsplit_min_ops"], exp_u, f"Ladder k={k_l} unsplit_min_ops")
        require_eq(llg["branch_arith_ops"], exp_bops, f"Ladder k={k_l} branch_arith_ops")
        require(
            (exp_b - 1) <= llg["reconstruction_ops"] <= (2 * exp_b),
            f"Ladder k={k_l} reconstruction_ops in [{exp_b - 1}, {2 * exp_b}]",
        )
        require_eq(
            llg["total_arith_ops"],
            llg["branch_arith_ops"] + llg["reconstruction_ops"],
            f"Ladder k={k_l} total_arith_ops",
        )
        require(llg["total_arith_ops"] > exp_u, f"Ladder k={k_l} signed > unsplit")
        v_str = _normalize_resource_verdict(lrec, default="OVERHEAD_DOMINATES")
        require_eq(v_str, "OVERHEAD_DOMINATES", f"Ladder k={k_l} verdict")
        ladder_ledgers[k_l] = llg

    all_lose_leaves = collect_leaf_benchmark_dicts(lose)
    series_entries: list[tuple[int, dict[str, Any], dict[str, Any]]] = []
    for pkey, d in all_lose_leaves:
        tag = (
            f"{pkey} {d.get('family', '')} {d.get('familyName', '')} {d.get('name', '')} "
            f"{d.get('label', '')} {d.get('id', '')}"
        ).lower()
        is_ladder = "ladder" in tag
        lgs_probe = extract_normalized_ledgers(d)
        bc_probe = (
            lgs_probe[0]["branch_count"]
            if lgs_probe
            else _first_present_int(d, ("branch_count", "branchCount", "branches", "num_branches"))
        )
        is_series = ("series" in tag or "chain" in tag) or (
            not is_ladder and bc_probe not in (None, 2)
        )
        if is_series and not is_ladder:
            lgs = extract_normalized_ledgers(d)
            require(len(lgs) >= 1, f"SeriesCells record {pkey} missing ledger")
            lg_s = lgs[0]
            k_raw = _first_present_int(d, ("k", "num_cells", "cells"))
            if k_raw is None:
                bc_s = lg_s["branch_count"]
                require(bc_s >= 4 and (bc_s & (bc_s - 1)) == 0, f"SeriesCells branch_count {bc_s}")
                k_raw = bc_s.bit_length() - 1
            require(k_raw >= 2, f"SeriesCells k must be >= 2, got {k_raw}")
            exp_bs = 1 << k_raw
            require_eq(lg_s["branch_count"], exp_bs, f"SeriesCells k={k_raw} branch_count == 2^k")
            require(
                (exp_bs - 1) <= lg_s["reconstruction_ops"] <= (2 * exp_bs),
                f"SeriesCells k={k_raw} reconstruction_ops in [{exp_bs - 1}, {2 * exp_bs}]",
            )
            require_eq(
                lg_s["total_arith_ops"],
                lg_s["branch_arith_ops"] + lg_s["reconstruction_ops"],
                f"SeriesCells k={k_raw} total_arith_ops",
            )
            require(
                lg_s["unsplit_min_ops"] is not None and lg_s["unsplit_min_ops"] >= k_raw * 88088576,
                f"SeriesCells k={k_raw} unsplit_min_ops ({lg_s['unsplit_min_ops']}) below cell floor",
            )
            require(
                lg_s["total_arith_ops"] > lg_s["unsplit_min_ops"],
                f"SeriesCells k={k_raw} must satisfy signed_ops > unsplit_ops",
            )
            if k_raw >= 10:
                require(
                    lg_s["total_arith_ops"] > 100 * lg_s["unsplit_min_ops"],
                    f"SeriesCells k={k_raw} must exhibit >100x global 2^k blowup",
                )
            sv = _normalize_resource_verdict(d, default="OVERHEAD_DOMINATES")
            require_eq(sv, "OVERHEAD_DOMINATES", f"SeriesCells k={k_raw} verdict")
            series_entries.append((k_raw, d, lg_s))

    require(len(series_entries) >= 1, "losing_families must contain >= 1 SeriesCells benchmark")
    series_entries.sort(key=lambda item: item[0])
    for idx_s in range(len(series_entries) - 1):
        k1, _d1, lg1 = series_entries[idx_s]
        k2, _d2, lg2 = series_entries[idx_s + 1]
        if k2 > k1:
            require(
                lg2["unsplit_min_ops"] > lg1["unsplit_min_ops"],
                f"SeriesCells unsplit_min_ops must grow strictly from k={k1} to k={k2}",
            )
            require(
                lg2["branch_arith_ops"] >= (1 << (k2 - k1)) * lg1["branch_arith_ops"],
                f"SeriesCells branch_arith_ops must scale by >= 2^(k2-k1) from k={k1} to k={k2}",
            )

    return {
        "fc_128_2_32": lg128,
        "fc_32_2_2": lg_mem,
        "fc_32_2_4": lg32,
        "fc_64_2_4": lg64,
        "ladder": ladder_ledgers,
        "series": [(k_s, lg_s) for k_s, _d_s, lg_s in series_entries],
    }


def verify_fi07_evidence(ctx: E2EContext, payload: dict[str, Any]) -> dict[str, Any]:
    """Validate grouped replay records for the t=2 crossing."""
    validate_no_boolean_on_numeric_keys(payload, "fi07")

    lean_p = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    rust_p = ctx.repo_root.joinpath("code", "rust", "math", "information_theory", "signed_tensor_crossing.rs")
    paper_p = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md")
    require(lean_p.is_file(), f"Missing {lean_p}")
    require(rust_p.is_file(), f"Missing {rust_p}")
    require(paper_p.is_file(), f"Missing {paper_p}")

    lean_scan = scan_lean_bypass_hazards(lean_p.read_text(encoding="utf-8"))
    require(lean_scan["is_core_clean"], "SignedTensorCrossing.lean must pass core bypass scan")
    lean_clean = strip_lean_comments_and_strings(lean_p.read_text(encoding="utf-8")).lower()
    require(
        any(tok in lean_clean for tok in ("grouped", "lemma2", "piecea", "block", "lambda", "11")),
        "SignedTensorCrossing.lean must declare grouped/multi-block crossing definitions",
    )
    rust_clean = strip_rust_comments(rust_p.read_text(encoding="utf-8")).lower()
    require(
        any(tok in rust_clean for tok in ("grouped", "lemma2", "piece_a", "pieces_a", "lambda", "block", "11")),
        "signed_tensor_crossing.rs must implement grouped/multi-block crossing helpers",
    )
    prose = markdown_prose_preserving_lines(paper_p.read_text(encoding="utf-8"))
    require(
        ("t+1" in prose.replace(" ", "") or "t + 1" in prose)
        and ("11/12" in prose or "\\frac{11}{12}" in prose),
        "paper.md must document (t+1) grouped pieces and 11/12 bound",
    )

    excluded_prefixes = (
        "root.winning_family",
        "root.losing_families",
        "root.der193_bridge",
        "root.hadamard_ccz_bridge",
        "root.party_pseudometric_witnesses",
        "root.surrounding_network",
        "root.ranks_over_q",
        "root.certificates",
    )
    raw_grouped_dicts: list[tuple[str, dict[str, Any], bool]] = []
    for kpath, d in collect_keyed_dicts_recursive(payload):
        if kpath == "root" or kpath.startswith(excluded_prefixes):
            continue
        last_seg = kpath.rsplit(".", 1)[-1].lower()
        has_grouped_key = any(
            tag in last_seg
            for tag in ("grouped", "lemma2", "lambda6", "t2_grouped", "multi_block")
        )
        has_grouped_fields = (
            ("c_row" in d and "c_col" in d)
            or ("max_abs" in d)
            or ("a_row_ranks" in d)
            or ("a_col_ranks" in d)
            or (
                "row_ranks" in d
                and (
                    "t" in d
                    or "lambda" in d
                    or (isinstance(d.get("row_ranks"), list) and len(d["row_ranks"]) in (2, 3, 4))
                )
            )
        )
        if has_grouped_key or has_grouped_fields:
            raw_grouped_dicts.append((kpath, d, has_grouped_fields))

    grouped_dicts: list[tuple[str, dict[str, Any]]] = []
    for kpath, d, has_fields in raw_grouped_dicts:
        if not has_fields and any(
            other_kp.startswith(f"{kpath}.") for other_kp, _od, _ohf in raw_grouped_dicts
        ):
            continue
        grouped_dicts.append((kpath, d))

    if grouped_dicts:
        t2_ranks_verified = False
        t2_lam6_exponents_verified = False
        c_row_out = c_col_out = max_abs_out = None
        parity_checked_out = None
        for kpath, d in grouped_dicts:
            d = dict(d)
            for old, new in (("c_row_bits", "c_row"), ("c_col_bits", "c_col"), ("max_abs_by_i", "max_abs"), ("active_parity_inputs_checked", "parity_zero_checked")):
                if old in d:
                    if new in d:
                        require_eq(d[new], d[old], f"{kpath}.{old} and {new} disagree")
                    d[new] = d[old]
            if "t" in d and d["t"] is not None:
                t_val = require_int(d["t"], f"{kpath}.t")
            elif "lambda" in d and d["lambda"] is not None:
                lam_tmp = require_int(d["lambda"], f"{kpath}.lambda")
                require(lam_tmp >= 1, f"{kpath}.lambda must be >= 1, got {lam_tmp}")
                t_val = (lam_tmp + 2) // 3
            elif isinstance(d.get("c_row"), list) and len(d["c_row"]) >= 2:
                t_val = len(d["c_row"]) - 1
            elif isinstance(d.get("max_abs"), list) and len(d["max_abs"]) >= 2:
                t_val = len(d["max_abs"]) - 1
            else:
                t_val = 2
            require(t_val >= 1, f"{kpath}.t must be >= 1, got {t_val}")

            if "lambda" in d and d["lambda"] is not None:
                lam_val = require_int(d["lambda"], f"{kpath}.lambda")
                require(lam_val >= 1, f"{kpath}.lambda must be >= 1, got {lam_val}")
                require_eq((lam_val + 2) // 3, t_val, f"{kpath} t must equal ceil(lambda div 3)")
            else:
                lam_val = 3 * t_val

            if "parity_zero_checked" in d and d["parity_zero_checked"] is not None:
                pzc = require_int(d["parity_zero_checked"], f"{kpath}.parity_zero_checked")
                allowed_pzc = {1 << (3 * lam_val), 1 << (9 * t_val)}
                require(
                    pzc in allowed_pzc,
                    f"{kpath}.parity_zero_checked={pzc} not in {sorted(allowed_pzc)}",
                )
                if t_val == 2 and lam_val == 6:
                    require_eq(pzc, 262144, f"{kpath} t=2, lambda=6 parity_zero_checked")
                    parity_checked_out = pzc

            if "c_row" in d or "c_col" in d:
                require(
                    isinstance(d.get("c_row"), list) and isinstance(d.get("c_col"), list),
                    f"{kpath} must provide both c_row and c_col lists",
                )
                cr = [require_int(x, f"{kpath}.c_row") for x in d["c_row"]]
                cc = [require_int(x, f"{kpath}.c_col") for x in d["c_col"]]
                require_eq(len(cr), t_val + 1, f"{kpath}.c_row length")
                require_eq(len(cc), t_val + 1, f"{kpath}.c_col length")
                exp_cr = [
                    min(2 * lam_val, (4 * t_val) + (3 * i_idx)) for i_idx in range(t_val + 1)
                ]
                exp_cc = [
                    min(2 * lam_val, (7 * t_val) - (3 * i_idx)) for i_idx in range(t_val + 1)
                ]
                require_eq(cr, exp_cr, f"{kpath} Lemma 2 c_row for t={t_val}, lambda={lam_val}")
                require_eq(cc, exp_cc, f"{kpath} Lemma 2 c_col for t={t_val}, lambda={lam_val}")
                for i_idx in range(t_val + 1):
                    require(
                        cr[i_idx] + cc[i_idx] <= 11 * t_val,
                        f"{kpath} c_row[{i_idx}] + c_col[{i_idx}] exceeds 11*t",
                    )
                if t_val == 2 and lam_val == 6:
                    require_eq(cr, [8, 11, 12], f"{kpath} t=2, lambda=6 c_row")
                    require_eq(cc, [12, 11, 8], f"{kpath} t=2, lambda=6 c_col")
                    c_row_out = cr
                    c_col_out = cc
                    t2_lam6_exponents_verified = True

            if "max_abs" in d and d["max_abs"] is not None:
                require(isinstance(d["max_abs"], list), f"{kpath}.max_abs must be list")
                ma = [require_int(x, f"{kpath}.max_abs") for x in d["max_abs"]]
                require_eq(len(ma), t_val + 1, f"{kpath}.max_abs length")
                for i_idx, mv in enumerate(ma):
                    require(
                        0 <= mv <= int_comb(t_val, i_idx),
                        f"{kpath}.max_abs[{i_idx}]={mv} outside [0, C({t_val},{i_idx})]",
                    )
                if t_val == 2 and lam_val == 6:
                    require_eq(ma, [1, 2, 1], f"{kpath} t=2, lambda=6 max_abs")
                    max_abs_out = ma

            for rk_key in ("row_ranks", "a_row_ranks", "ranks"):
                if rk_key in d and isinstance(d[rk_key], list):
                    rks = [require_int(x, f"{kpath}.{rk_key}") for x in d[rk_key]]
                    if t_val == 1 and lam_val == 3:
                        require(
                            rks in ([8, 64], [64, 8, 64]),
                            f"{kpath}.{rk_key} at t=1, lambda=3 must equal [8, 64] or [64, 8, 64], got {rks}",
                        )
                    elif t_val == 2 and lam_val == 6:
                        require(
                            rks in ([64, 960, 4096], [4096, 64, 960, 4096]),
                            f"{kpath}.{rk_key} at t=2, lambda=6 must equal [64, 960, 4096] or [4096, 64, 960, 4096], got {rks}",
                        )
                        t2_ranks_verified = True
            for ck_key in ("col_ranks", "a_col_ranks"):
                if ck_key in d and isinstance(d[ck_key], list):
                    cks = [require_int(x, f"{kpath}.{ck_key}") for x in d[ck_key]]
                    if t_val == 1 and lam_val == 3:
                        require(
                            cks in ([64, 8], [64, 64, 8]),
                            f"{kpath}.{ck_key} at t=1, lambda=3 must equal [64, 8] or [64, 64, 8], got {cks}",
                        )
                    elif t_val == 2 and lam_val == 6:
                        require(
                            cks in ([4096, 960, 64], [4096, 4096, 960, 64]),
                            f"{kpath}.{ck_key} at t=2, lambda=6 must equal [4096, 960, 64] or [4096, 4096, 960, 64], got {cks}",
                        )
                        t2_ranks_verified = True

        require(
            t2_ranks_verified,
            "Grouped FI-07 JSON record must include verified t=2, lambda=6 Q-rank profile (64, 960, 4096)",
        )
        require(t2_lam6_exponents_verified, "Missing t=2 row and column exponents")
        require(max_abs_out is not None, "Missing t=2 coefficient magnitudes")
        require(parity_checked_out is not None, "Missing t=2 parity input count")
        return {
            "a_row_ranks": (64, 960, 4096),
            "c_col": c_col_out,
            "c_row": c_row_out,
            "max_abs": max_abs_out,
            "mode": "json",
            "parity_zero_checked": parity_checked_out,
            "t": 2,
        }

    raise E2EFailure("Missing replay evidence for the grouped crossing at t=2")


def verify_fi08_evidence(ctx: E2EContext, payload: dict[str, Any]) -> dict[str, Any]:
    """Validate the reported network scalars against their signed branches."""
    validate_no_boolean_on_numeric_keys(payload, "fi08")

    lean_p = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    rust_p = ctx.repo_root.joinpath("code", "rust", "math", "information_theory", "signed_tensor_crossing.rs")
    require(lean_p.is_file(), f"Missing {lean_p}")
    require(rust_p.is_file(), f"Missing {rust_p}")

    lean_scan = scan_lean_bypass_hazards(lean_p.read_text(encoding="utf-8"))
    require(lean_scan["is_core_clean"], "SignedTensorCrossing.lean must pass core bypass scan")
    lean_clean = strip_lean_comments_and_strings(lean_p.read_text(encoding="utf-8")).lower()
    require(
        any(tok in lean_clean for tok in ("network", "contract", "surrounding", "branch")),
        "SignedTensorCrossing.lean must declare surrounding network contraction definitions/theorems",
    )
    rust_clean = strip_rust_comments(rust_p.read_text(encoding="utf-8")).lower()
    require(
        any(tok in rust_clean for tok in ("network", "contract", "surrounding", "branch")),
        "signed_tensor_crossing.rs must implement surrounding network contraction",
    )

    net_scalar_keys = {
        "z",
        "z_direct",
        "direct_scalar",
        "unsplit_scalar",
        "k2_direct",
        "reconstructed_z",
        "reconstructed_scalar",
        "recovered_z",
        "branch_sum",
        "signed_branch_sum",
        "sum_branches",
        "z_r",
        "z_c",
        "branch_r",
        "branch_c",
    }
    excluded_net_prefixes = (
        "root.winning_family",
        "root.losing_families",
        "root.der193_bridge",
        "root.hadamard_ccz_bridge",
        "root.party_pseudometric_witnesses",
        "root.ranks_over_q",
        "root.certificates",
    )
    branch_map_keys = ("branches", "k2_branches", "branch_values", "branch_scalars")
    raw_witness_dicts: list[tuple[str, dict[str, Any], bool]] = []
    for kpath, d in collect_keyed_dicts_recursive(payload):
        if kpath == "root" or kpath.startswith(excluded_net_prefixes):
            continue
        last_seg = kpath.rsplit(".", 1)[-1].lower()
        if last_seg in branch_map_keys and all(type(v) is int for v in d.values()):
            continue
        has_net_name = any(
            tag in last_seg
            for tag in (
                "surrounding_network",
                "network_preservation",
                "contraction_preservation",
                "surrounding_witness",
            )
        )
        present_net_keys = net_scalar_keys.intersection(d.keys())
        has_branch_container = any(
            bk in d and isinstance(d[bk], (dict, list)) for bk in branch_map_keys
        )
        has_direct_witness = len(present_net_keys) >= 2 or (
            len(present_net_keys) >= 1
            and (has_branch_container or kpath.startswith("root.surrounding_network."))
        )
        if has_net_name or has_direct_witness:
            raw_witness_dicts.append((kpath, d, len(present_net_keys) > 0 or has_branch_container))

    witness_dicts: list[tuple[str, dict[str, Any]]] = []
    for kpath, d, has_scalars in raw_witness_dicts:
        if not has_scalars and any(
            other_kp.startswith(f"{kpath}.") for other_kp, _od, _ohs in raw_witness_dicts
        ):
            continue
        witness_dicts.append((kpath, d))

    if witness_dicts:
        validated_records: list[dict[str, Any]] = []
        for kpath, d in witness_dicts:
            zd = _first_present_int(
                d, ("z_direct", "direct_scalar", "unsplit_scalar", "z", "k2_direct"), kpath
            )
            require(zd is not None, f"{kpath} missing z_direct / direct_scalar")
            if "k" in d and d["k"] is not None:
                k_val = require_int(d["k"], f"{kpath}.k")
            elif (
                "z_direct" not in d
                and "direct_scalar" not in d
                and "unsplit_scalar" not in d
                and "z" not in d
                and "k2_direct" in d
            ):
                k_val = 2
            else:
                k_val = 1
            require(k_val >= 1, f"{kpath}.k must be >= 1")

            rz = _first_present_int(
                d, ("reconstructed_z", "reconstructed_scalar", "recovered_z"), kpath
            )
            bsum = _first_present_int(
                d, ("branch_sum", "signed_branch_sum", "sum_branches"), kpath
            )
            zr = _first_present_int(d, ("z_r", "branch_r"), kpath)
            zc = _first_present_int(d, ("z_c", "branch_c"), kpath)

            containers = branch_map_keys if "z" not in d or "k2_direct" not in d else ("branches", "branch_values", "branch_scalars")
            for key in (*containers, "branch_scalars_by_mode"):
                branches = d.get(key)
                if isinstance(branches, dict):
                    branches = list(branches.values())
                if isinstance(branches, list):
                    values = [require_int(value, f"{kpath}.{key}") for value in branches]
                    require_eq(len(values), 1 << k_val, f"{kpath}.{key} branch count")
                    computed_sum = sum(values)
                    if bsum is None:
                        bsum = computed_sum
                    require_eq(computed_sum, bsum, f"{kpath}.{key} branch sum")
            require(
                rz is not None or bsum is not None or (zr is not None and zc is not None),
                f"{kpath} must provide reconstructed_z, branch_sum/branches, or (z_r, z_c)",
            )
            if zr is not None or zc is not None:
                require(zr is not None and zc is not None, f"{kpath} must provide both z_r and z_c")
                if k_val == 1:
                    require_eq(zr + zc, 2 * zd, f"{kpath} z_r + z_c == 2 * z_direct")
            if bsum is not None:
                require_eq(bsum, (1 << k_val) * zd, f"{kpath} branch_sum == 2^k * z_direct")
                require_eq(bsum % (1 << k_val), 0, f"{kpath} branch_sum % 2^k == 0")
                require_eq(bsum >> k_val, zd, f"{kpath} (branch_sum >> k) == z_direct")
            if rz is not None:
                require_eq(rz, zd, f"{kpath} reconstructed_z == z_direct")

            if "z" in d and "k2_direct" in d and isinstance(d.get("k2_branches"), dict):
                k2_zd = require_int(d["k2_direct"], f"{kpath}.k2_direct")
                k2_vals = [
                    require_int(v, f"{kpath}.k2_branches") for v in d["k2_branches"].values()
                ]
                require_eq(len(k2_vals), 4, f"{kpath}.k2_branches length == 4")
                require_eq(sum(k2_vals), 4 * k2_zd, f"{kpath} sum(k2_branches) == 4 * k2_direct")

            validated_records.append(
                {
                    "branch_sum": (1 << k_val) * zd if bsum is None else bsum,
                    "k": k_val,
                    "reconstructed_z": zd if rz is None else rz,
                    "z_c": zc,
                    "z_direct": zd,
                    "z_r": zr,
                }
            )
        return {"mode": "json", "records": validated_records}

    raise E2EFailure("Missing surrounding network replay evidence")


def extract_der193_bridge_summary(payload: dict[str, Any]) -> dict[str, Any]:
    db = payload.get("der193_bridge")
    require(isinstance(db, dict), f"der193_bridge must be dict, got {db!r}")
    validate_no_boolean_on_numeric_keys(db, "der193_bridge")

    nodup_bool_keys = ("cnf_nodup", "nodup", "deduplicated", "guard_nodup")
    x012_rec: dict[str, Any] | None = None
    x012_by_key = False
    mixed_rec: dict[str, Any] | None = None
    mixed_by_key = False
    dedup_rec: dict[str, Any] | None = None
    dedup_by_key = False
    alloccur_rec: dict[str, Any] | None = None
    alloccur_by_key = False

    for kpath, d in collect_keyed_dicts_recursive(db, "der193_bridge"):
        has_child_dicts = any(isinstance(v, dict) for v in d.values())
        if kpath == "der193_bridge" and has_child_dicts:
            continue
        kpath_low = kpath.lower()
        last_k = kpath.rsplit(".", 1)[-1].lower()

        m_val = _first_present_int(d, ("models_full", "models"), kpath)
        s_val = _first_present_int(d, ("signed_sum", "sum", "s"), kpath)
        c_val = _first_present_int(d, ("clauses", "num_clauses"), kpath)
        if (
            has_child_dicts
            and m_val is None
            and s_val is None
            and c_val is None
            and not any(bk in d for bk in (*nodup_bool_keys, "accepted_k4", "accepted"))
        ):
            continue

        is_rejected_deg4 = (
            d.get("accepted_k4") is False
            or d.get("accepted") is False
            or (type(d.get("max_clause_width")) is int and d["max_clause_width"] > 4)
            or (type(d.get("max_dedup_degree")) is int and d["max_dedup_degree"] > 3)
        )
        is_explicit_raw_contrast = last_k.startswith("raw") or any(
            rt in last_k
            for rt in ("_raw", "unnormalized", "pre_guard", "before_guard", "pre_dedup", "before_dedup")
        )
        is_width3 = (
            any(
                wt in kpath_low
                for wt in ("width3", "width_3", "3cnf", "3_cnf", "3sat", "3_sat", "tseitin", "cmp029", "compile")
            )
            or (type(d.get("k")) is int and d["k"] == 3)
            or (type(d.get("clause_width")) is int and d["clause_width"] == 3)
            or (type(d.get("max_clause_width")) is int and d["max_clause_width"] == 3)
        )

        poly_n_keys = ("poly_vars", "n_primary") if is_width3 else ("n", "poly_vars", "n_primary")
        n_val = _first_present_int(d, poly_n_keys, kpath)
        if not is_rejected_deg4 and m_val is not None and s_val is not None and n_val is not None:
            require_eq(
                s_val,
                (2 * m_val) - (1 << n_val),
                f"{kpath} must obey S == 2*models - 2^n",
            )

        if not is_rejected_deg4 and not is_explicit_raw_contrast:
            for bk in nodup_bool_keys:
                if bk in d:
                    require(
                        d[bk] is True,
                        f"{kpath}.{bk} must be True on normalized DER-193 record, got {d[bk]!r}",
                    )
            if "all_occur" in d:
                require(
                    d["all_occur"] is True,
                    f"{kpath}.all_occur must be True on normalized DER-193 record, got {d['all_occur']!r}",
                )

        if is_rejected_deg4 or is_explicit_raw_contrast:
            continue

        is_dedup_key = any(tok in last_k for tok in ("dedup", "nodup", "dup_00", "guard1")) and not any(
            ct in last_k for ct in ("deg4", "0012", "cubic", "x012", "mixed")
        )
        if is_dedup_key:
            if s_val is not None:
                require_eq(s_val, 0, f"{kpath} dedup_00 witness must have signed_sum == 0")
            if c_val is not None and not is_width3:
                require(
                    1 <= c_val <= 5,
                    f"{kpath} dedup_00 clauses ({c_val}) must be deduplicated (< 6)",
                )
            if any(bk in d for bk in nodup_bool_keys) or s_val == 0:
                dedup_rec = d
                dedup_by_key = True
        elif (
            not dedup_by_key
            and any(d.get(bk) is True for bk in nodup_bool_keys)
            and s_val == 0
            and m_val in (None, 2)
            and _first_present_int(d, ("n_unused",), kpath) in (None, 0, 1)
        ):
            dedup_rec = d

        is_alloccur_key = any(tok in last_k for tok in ("all_occur", "alloccur", "unused", "n5", "guard2"))
        n_unused_val = _first_present_int(d, ("n_unused",), kpath)
        if is_alloccur_key:
            alloccur_rec = d
            alloccur_by_key = True
        elif not alloccur_by_key and (
            (m_val == 28 and s_val == 24) or (n_unused_val == 2 and m_val == 28)
        ):
            alloccur_rec = d

        if not is_width3:
            is_x012_key = ("x012" in last_k or "pure_cubic" in last_k) and not any(
                tok in last_k for tok in ("all_occur", "alloccur", "unused", "n5", "guard2", "deg4", "repeat")
            )
            if is_x012_key:
                x012_rec = d
                x012_by_key = True
            elif (
                not x012_by_key
                and m_val == 7
                and s_val == 6
                and n_unused_val in (None, 0)
                and not any(tok in last_k for tok in ("deg4", "repeat", "0012"))
            ):
                x012_rec = d

            if "mixed" in last_k:
                mixed_rec = d
                mixed_by_key = True
            elif not mixed_by_key and m_val == 3 and s_val == -2:
                mixed_rec = d

    require(x012_rec is not None, "der193_bridge missing x012 (models=7, signed_sum=6) witness")
    x_models = _first_present_int(x012_rec, ("models", "models_full"), "der193.x012")
    x_sum = _first_present_int(x012_rec, ("signed_sum", "sum", "s"), "der193.x012")
    x_clauses = _first_present_int(x012_rec, ("clauses", "num_clauses"), "der193.x012")
    require_eq(x_models, 7, "der193.x012 models")
    require_eq(x_sum, 6, "der193.x012 signed_sum")
    if x_clauses is not None:
        require_eq(x_clauses, 7, "der193.x012 clauses")

    require(mixed_rec is not None, "der193_bridge missing mixed (models=3, clauses=20, signed_sum=-2) witness")
    m_models = _first_present_int(mixed_rec, ("models", "models_full"), "der193.mixed")
    m_sum = _first_present_int(mixed_rec, ("signed_sum", "sum", "s"), "der193.mixed")
    m_clauses = _first_present_int(mixed_rec, ("clauses", "num_clauses"), "der193.mixed")
    require_eq(m_models, 3, "der193.mixed models")
    require_eq(m_sum, -2, "der193.mixed signed_sum")
    require_eq((2 * (m_models or 0)) - 8, m_sum, "der193.mixed S == 2*models - 2^3")
    if m_clauses is not None:
        require_eq(m_clauses, 20, "der193.mixed clauses")

    require(dedup_rec is not None, "der193_bridge missing [[0,0]] Nodup deduplication witness")
    nodup_flag: Any = None
    for bk in nodup_bool_keys:
        if bk in dedup_rec:
            nodup_flag = dedup_rec[bk]
            break
    require(nodup_flag is True, f"der193.dedup_00 cnf_nodup must be True, got {nodup_flag!r}")
    d_sum = _first_present_int(dedup_rec, ("signed_sum", "sum", "s"), "der193.dedup_00")
    require_eq(d_sum, 0, "der193.dedup_00 signed_sum == 0")
    d_clauses = _first_present_int(dedup_rec, ("clauses", "num_clauses"), "der193.dedup_00")
    if d_clauses is not None:
        require(
            1 <= d_clauses <= 5,
            f"der193.dedup_00 clauses ({d_clauses}) must be deduplicated (< 6)",
        )

    require(alloccur_rec is not None, "der193_bridge missing n=5 AllOccur 2^n_unused witness")
    ao_full = _first_present_int(alloccur_rec, ("models_full", "models", "models_raw"), "der193.all_occur")
    ao_sum = _first_present_int(alloccur_rec, ("signed_sum", "sum", "s", "signed_sum_raw"), "der193.all_occur")
    ao_occ = _first_present_int(alloccur_rec, ("models_occ", "models_compact"), "der193.all_occur")
    ao_unused = _first_present_int(alloccur_rec, ("n_unused",), "der193.all_occur")
    require_eq(ao_full, 28, "der193.all_occur models_full == 28")
    require_eq(ao_sum, 24, "der193.all_occur signed_sum == 24")
    if ao_occ is not None and ao_unused is not None:
        require_eq(ao_occ, 7, "der193.all_occur models_occ")
        require_eq(ao_unused, 2, "der193.all_occur n_unused")
        require_eq((1 << ao_unused) * ao_occ, ao_full, "der193.all_occur 2^n_unused * models_occ")

    return {
        "all_occur": {"models_full": 28, "signed_sum": 24},
        "dedup_00": {"cnf_nodup": True, "signed_sum": 0},
        "mixed": {"clauses": m_clauses, "models": 3, "signed_sum": -2},
        "x012": {"clauses": x_clauses, "models": 7, "signed_sum": 6},
    }


def extract_hadamard_ccz_bridge_summary(payload: dict[str, Any]) -> dict[str, Any]:
    hb = payload.get("hadamard_ccz_bridge")
    require(isinstance(hb, dict), f"hadamard_ccz_bridge must be dict, got {hb!r}")
    validate_no_boolean_on_numeric_keys(hb, "hadamard_ccz_bridge")

    x012_amp_keys = (
        "h3_ccz_h3_000",
        "x012_amplitude_00",
        "ccz_amplitude_000",
        "ccz_amplitude_00",
        "cubic_amplitude_00",
        "x012_amp",
        "amplitude_x012",
        "s_x012",
    )
    mixed_amp_keys = (
        "mixed_amplitude_00",
        "mixed_amp_00",
        "amplitude_mixed",
        "h3_mixed_h3_000",
    )

    found_x012_amps: list[int] = []
    found_mixed_amps: list[int] = []

    for kpath, d in collect_keyed_dicts_recursive(hb, "hadamard_ccz_bridge"):
        last_k = kpath.rsplit(".", 1)[-1].lower()
        if last_k in ("x012", "mixed_counts") and "amplitude_000" in d:
            expected = 6 if last_k == "x012" else -2
            require_eq(d["amplitude_000"], [expected, 0], f"{kpath} exact complex amplitude")
            require_eq(d["amplitude_000_re"], expected, f"{kpath} real amplitude")
            require_eq(d["amplitude_000_im"], 0, f"{kpath} imaginary amplitude")
            require_eq(d["signed_sum"], expected, f"{kpath} signed sum")
            (found_x012_amps if last_k == "x012" else found_mixed_amps).append(expected)
        for xk in x012_amp_keys:
            if xk in d and not isinstance(d[xk], dict):
                val = require_int(d[xk], f"{kpath}.{xk}")
                require_eq(val, 6, f"{kpath}.{xk} must equal 6")
                found_x012_amps.append(val)
        for mk in mixed_amp_keys:
            if mk in d and not isinstance(d[mk], dict):
                val = require_int(d[mk], f"{kpath}.{mk}")
                require_eq(val, -2, f"{kpath}.{mk} must equal -2")
                found_mixed_amps.append(val)
        if last_k in ("h3_ccz_h3_000", "x012", "ccz", "cubic"):
            sub_a = _first_present_int(d, ("amplitude", "amplitude_00", "re", "signed_sum"), kpath)
            if sub_a is not None:
                require_eq(sub_a, 6, f"{kpath} nested CCZ amplitude")
                found_x012_amps.append(sub_a)
        elif last_k in ("mixed", "mixed_cubic"):
            sub_m = _first_present_int(d, ("amplitude", "amplitude_00", "re", "signed_sum"), kpath)
            if sub_m is not None:
                require_eq(sub_m, -2, f"{kpath} nested mixed amplitude")
                found_mixed_amps.append(sub_m)

    require(
        len(found_x012_amps) >= 1,
        "hadamard_ccz_bridge missing named x012/CCZ amplitude field equal to 6",
    )
    return {
        "mixed_amp": found_mixed_amps[0] if found_mixed_amps else None,
        "x012_amp": 6,
    }


def verify_frozen_sources_manifests(repo_root: Path) -> dict[str, Any]:
    sources_dir = repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs"
    )
    papers_dir = repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers"
    )
    moved_manifest_sources = {
        "computation_proofs.md": "computation_proofs_frozen.md",
        "from_first_mark_to_quantum_computing.md": "from_first_mark_to_quantum_computing_frozen.md",
        "p_vs_np_and_eth_from_genesis.md": "p_vs_np_and_eth_from_genesis_frozen.md",
        "perplexity_p_np_2026_11_23_receipt.md": "perplexity_p_np_2026_11_23_receipt.md",
        "pequalnp_and_external_lean_2026_11_24_receipt.md": "pequalnp_and_external_lean_2026_11_24_receipt.md",
        "u0_to_a_bit.md": "u0_to_a_bit.md",
    }
    m1_path = sources_dir.joinpath("SHA256_MANIFEST.json")
    m2_path = sources_dir.joinpath("ADDENDUM_SHA256_MANIFEST.json")
    require(m1_path.is_file(), f"Missing {m1_path}")
    require(m2_path.is_file(), f"Missing {m2_path}")

    require_eq(
        sha256_file(m1_path),
        PINNED_SHA256_MANIFEST_DIGEST,
        "SHA256_MANIFEST.json self-digest",
    )
    require_eq(
        sha256_file(m2_path),
        PINNED_ADDENDUM_MANIFEST_DIGEST,
        "ADDENDUM_SHA256_MANIFEST.json self-digest",
    )

    m1 = parse_json_strict_no_floats(m1_path.read_bytes())
    m2 = parse_json_strict_no_floats(m2_path.read_bytes())
    checked_files: list[str] = []

    for manifest_name, manifest_obj in (
        ("SHA256_MANIFEST.json", m1),
        ("ADDENDUM_SHA256_MANIFEST.json", m2),
    ):
        files_list = manifest_obj.get("files", [])
        require(
            isinstance(files_list, list) and len(files_list) == 4,
            f"{manifest_name} must list 4 frozen files",
        )
        for entry in files_list:
            rel_p = entry.get("relative_path") or (
                f"experiments/computation/from_u0_to_computation/sources/{entry['name']}"
            )
            relative_source = Path(rel_p).relative_to(
                "experiments/computation/from_u0_to_computation/sources"
            )
            moved_name = moved_manifest_sources.get(relative_source.as_posix())
            fpath = (
                papers_dir.joinpath(moved_name)
                if moved_name is not None
                else sources_dir.joinpath(relative_source)
            )
            require(fpath.is_file(), f"Missing frozen source file {fpath}")
            raw = fpath.read_bytes()
            require(b"\r" not in raw, f"Frozen file {rel_p} contains CRLF")
            require_eq(len(raw), require_int(entry["bytes"], "entry.bytes"), f"{rel_p} byte length")
            require_eq(sha256_bytes(raw), entry["sha256"], f"{rel_p} sha256")
            checked_files.append(rel_p)

    return {"checked_count": len(checked_files), "checked_files": checked_files}


MONOGRAPH_PYTHON_FILES = (
    "signed_tensor_reframing_replay.py",
    "check_computation_monograph.py",
    "tests/test_signed_tensor_reframing.py",
    "ca_shortcut_and_hierarchy.py",
    "dag_computation_census.py",
    "exact_qi_circuit_replay.py",
    "multiway_causal_check.py",
    "prefix_complexity_census.py",
    "toffoli_and_ski_check.py",
    "tests/__init__.py",
    "tests/test_computation_road.py",
    "tests/test_computation_road_suite.py",
)
MONOGRAPH_SHARED_WORKERS = (*MONOGRAPH_PYTHON_FILES, "review_bridges_check.py", "erasure_census.py", "wde_bundle.py")


PR611_FORBIDDEN_SEGMENT_TUPLES: tuple[tuple[str, ...], ...] = (
    ("".join(("computation_file_", "catalog.jsonl")),),
    ("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", ".gitattributes"),
    ("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "README.md"),
    ("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "".join(("computation_", "dag.json"))),
    ("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "".join(("import_", "ledger.jsonl"))),
    ("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "".join(("source_", "inventory.jsonl"))),
    ("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code"),
    ("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "derivations"),
    ("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "dag", "derivations"),
    ("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "dag", "".join(("computation_", "dag.json"))),
    ("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "sources"),
)

# Split-join-encoded PR #611 non-duplication patterns (zero literal matches on self-scans).
PR611_TABLE_MODULE_TOKENS: tuple[str, ...] = (
    "".join((r"\bCount", r"KSat\b")),
    "".join((r"\bThm", r"Count\b")),
    "".join((r"\bCircuit", r"LowerBound\b")),
    "".join((r"\bQuery", r"Machines\b")),
    "".join((r"\bPaper", r"\.Grids\b")),
    "".join((r"`Tow", r"er`")),
    "".join((r"\bTow", r"er\.lean\b")),
)

PR611_STANDALONE_MODULE_FILES: tuple[str, ...] = (
    "".join(("Grid", "Patterns.lean")),
    "".join(("grid_", "patterns.rs")),
    "".join(("grid_", "patterns.md")),
    "".join(("Crossing", "Reports.lean")),
    "".join(("crossing_", "reports.rs")),
    "".join(("Tensor", "Placement.lean")),
    "".join(("tensor_", "placement.rs")),
    "".join(("tensor_", "placement.md")),
    "".join(("Counting", "Bridges.lean")),
    "".join(("counting_", "bridges.rs")),
    "".join(("external_", "complexity.md")),
    "".join(("Clause", "Sum.lean")),
    "".join(("vp_clause_", "sum.rs")),
    "".join(("vp_clause_", "sum.md")),
    "".join(("Phase", "Count.lean")),
    "".join(("phase_", "count.md")),
    "".join(("counted_k_", "sat.md")),
    "".join(("Circuit", "Lengths.lean")),
    "".join(("Table", "Sum.lean")),
)

PR611_PINNED_COMMIT_URL_RE = re.compile(
    "".join(
        (
            r"https://github\.com/dbccpage/omega_codex/(?:blob|tree)/",
            r"85c26cfd[0-9a-f]*/[^\s)\]`\"']+",
        )
    ),
    re.IGNORECASE,
)

PR611_DET_WORD_RE = re.compile(
    "".join((r"(?:\bdet\b|\\det\b|\bdeter", r"minant\b)")),
    re.IGNORECASE,
)
PR611_MINUS_1920_RE = re.compile(
    "".join((r"(?:-\s*|\u2212\s*)1(?:,|\x5c,|\{,\})?", r"920\b"))
)
PR611_BANDWIDTH_126_RE = re.compile(
    "".join((r"\b126\s*\+\s*4\s*(?:\*|\u00d7|\\cdot\s*|\\times\s*)?\s*\\?", r"min\b")),
    re.IGNORECASE,
)
PR611_RYSER_19683_NUM_RE = re.compile(
    "".join((r"\b19(?:,|\x5c,|\{,\})?", r"683\b"))
)
PR611_RYSER_19683_CTX_RE = re.compile(
    "".join((r"\b(?:ry", r"ser|perma", r"nent|clause", r"sum)\b")),
    re.IGNORECASE,
)


def scan_pr611_prose_non_duplication(
    text: str,
    rel_path: str = "<memory>",
) -> list[dict[str, Any]]:
    """Refuse substantive duplication of open PR #611 tables, toy fixtures, or unmerged paths."""
    violations: list[dict[str, Any]] = []
    slash = chr(47)
    table_mod_re = re.compile(
        r"(?:" + "|".join(PR611_TABLE_MODULE_TOKENS) + r")",
        re.IGNORECASE,
    )
    standalone_file_re = re.compile(
        r"\b(?:" + "|".join(re.escape(fn) for fn in PR611_STANDALONE_MODULE_FILES) + r")\b"
    )
    unmerged_local_re = re.compile(
        "".join(
            (
                r"\bexperiments",
                slash,
                r"computation",
                slash,
                r"(?:derivations|code)(?:",
                slash,
                r"|\b)",
            )
        )
    )

    for idx, line in enumerate(text.splitlines(), start=1):
        line_no_pinned = PR611_PINNED_COMMIT_URL_RE.sub("", line)
        lstripped = line_no_pinned.lstrip()
        if lstripped.startswith("|") and "|" in lstripped[1:]:
            tm = table_mod_re.search(line_no_pinned)
            if tm:
                violations.append(
                    {
                        "file": rel_path,
                        "kind": "pr611_module_reading_table",
                        "line": idx,
                        "matched": tm.group(0),
                    }
                )
        fm = standalone_file_re.search(line_no_pinned)
        if fm:
            violations.append(
                {
                    "file": rel_path,
                    "kind": "pr611_standalone_module_file",
                    "line": idx,
                    "matched": fm.group(0),
                }
            )
        dm = PR611_MINUS_1920_RE.search(line_no_pinned)
        if dm and PR611_DET_WORD_RE.search(line_no_pinned):
            violations.append(
                {
                    "file": rel_path,
                    "kind": "pr611_toy_det_fixture",
                    "line": idx,
                    "matched": dm.group(0),
                }
            )
        bm = PR611_BANDWIDTH_126_RE.search(line_no_pinned)
        if bm:
            violations.append(
                {
                    "file": rel_path,
                    "kind": "pr611_toy_bandwidth_fixture",
                    "line": idx,
                    "matched": bm.group(0),
                }
            )
        rm = PR611_RYSER_19683_NUM_RE.search(line_no_pinned)
        if rm and PR611_RYSER_19683_CTX_RE.search(line_no_pinned):
            if lstripped.startswith("|"):
                violations.append(
                    {
                        "file": rel_path,
                        "kind": "pr611_toy_ryser_fixture",
                        "line": idx,
                        "matched": rm.group(0),
                    }
                )
            else:
                for sent in re.split(r"(?<=[.!?])\s+", line_no_pinned):
                    sm = PR611_RYSER_19683_NUM_RE.search(sent)
                    if sm and PR611_RYSER_19683_CTX_RE.search(sent):
                        violations.append(
                            {
                                "file": rel_path,
                                "kind": "pr611_toy_ryser_fixture",
                                "line": idx,
                                "matched": sm.group(0),
                            }
                        )
                        break
        pm = unmerged_local_re.search(line_no_pinned)
        if pm:
            violations.append(
                {
                    "file": rel_path,
                    "kind": "pr611_unmerged_local_path",
                    "line": idx,
                    "matched": pm.group(0),
                }
            )
    return violations


def _append_unique_violation(violations: list[str], item: str) -> None:
    if item and item not in violations:
        violations.append(item)


def verify_pr611_zero_conflict_fence(ctx: E2EContext) -> list[str]:
    """Verify zero uninherited on-disk, gitignored, staged, or branch-modified PR #611 paths."""
    slash = chr(47)
    rel_fences = [slash.join(segs) for segs in PR611_FORBIDDEN_SEGMENT_TUPLES]
    violations: list[str] = []

    if not ctx.repo_root.joinpath(".git").exists():
        for segs in PR611_FORBIDDEN_SEGMENT_TUPLES:
            cand = ctx.repo_root.joinpath(*segs)
            if cand.exists() or cand.is_symlink():
                _append_unique_violation(violations, slash.join(segs))
        require_eq(
            violations,
            [],
            f"PR #611 zero-conflict path fence violated in {ctx.repo_root}: {violations}",
        )
        return rel_fences

    ref_base, inherited_ref, has_head = resolve_git_comparison_base(ctx)

    # (a) Branch diff relative to <ref_base> (and direct tree diff when <ref_base> is ancestor of HEAD)
    if ref_base is not None and has_head:
        df_sym = run_cmd(
            ctx,
            ["git", "diff", "--name-only", f"{ref_base}...HEAD", "--", *rel_fences],
            cwd=ctx.repo_root,
        )
        require_eq(df_sym.returncode, 0, f"git diff {ref_base}...HEAD on PR #611 fenced paths")
        for ln in df_sym.stdout.splitlines():
            _append_unique_violation(violations, ln.strip())

        anc_chk = run_cmd(
            ctx,
            ["git", "merge-base", "--is-ancestor", ref_base, "HEAD"],
            cwd=ctx.repo_root,
        )
        if anc_chk.returncode == 0:
            df_anc = run_cmd(
                ctx,
                ["git", "diff", "--name-only", ref_base, "HEAD", "--", *rel_fences],
                cwd=ctx.repo_root,
            )
            require_eq(df_anc.returncode, 0, f"git diff {ref_base} HEAD on PR #611 fenced paths")
            for ln in df_anc.stdout.splitlines():
                _append_unique_violation(violations, ln.strip())

    # (b) Working-tree and staged index checks (including unborn HEAD index-only staged entries)
    df_cached = run_cmd(
        ctx,
        ["git", "diff", "--cached", "--name-only", "--", *rel_fences],
        cwd=ctx.repo_root,
    )
    require_eq(df_cached.returncode, 0, "git diff --cached on PR #611 fenced paths")
    for ln in df_cached.stdout.splitlines():
        _append_unique_violation(violations, ln.strip())

    if has_head:
        df_head = run_cmd(
            ctx,
            ["git", "diff", "--name-only", "HEAD", "--", *rel_fences],
            cwd=ctx.repo_root,
        )
        require_eq(df_head.returncode, 0, "git diff HEAD on PR #611 fenced paths")
        for ln in df_head.stdout.splitlines():
            _append_unique_violation(violations, ln.strip())
        if ref_base is None:
            ls_head = run_cmd(
                ctx,
                ["git", "ls-tree", "-r", "--name-only", "HEAD", "--", *rel_fences],
                cwd=ctx.repo_root,
            )
            require_eq(ls_head.returncode, 0, "git ls-tree HEAD on PR #611 fenced paths")
            for ln in ls_head.stdout.splitlines():
                _append_unique_violation(violations, ln.strip())

    # (c) Untracked and gitignored status check
    st = run_cmd(
        ctx,
        ["git", "status", "--porcelain", "--ignored", "-uall", "--", *rel_fences],
        cwd=ctx.repo_root,
    )
    require_eq(st.returncode, 0, "git status on PR #611 fenced paths")
    for ln in st.stdout.splitlines():
        _append_unique_violation(violations, ln.strip())

    # (d) On-disk existence / symlink / exclude / empty-directory check reconciled against <ref_base>
    tracked_rel_files: set[str] = set()
    tracked_ancestor_dirs: set[str] = set()
    if inherited_ref is not None:
        ls_ref = run_cmd(
            ctx,
            ["git", "ls-tree", "-r", "--name-only", inherited_ref, "--", *rel_fences],
            cwd=ctx.repo_root,
        )
        require_eq(ls_ref.returncode, 0, f"git ls-tree {inherited_ref} on PR #611 fenced paths")
        for ln in ls_ref.stdout.splitlines():
            s_ln = ln.strip()
            if s_ln:
                tracked_rel_files.add(s_ln)
                pts = s_ln.split(slash)
                for k_idx in range(1, len(pts)):
                    tracked_ancestor_dirs.add(slash.join(pts[:k_idx]))
        df_wt = run_cmd(
            ctx,
            ["git", "diff", "--name-only", inherited_ref, "--", *rel_fences],
            cwd=ctx.repo_root,
        )
        if df_wt.returncode == 0:
            for ln in df_wt.stdout.splitlines():
                _append_unique_violation(violations, ln.strip())

    for segs in PR611_FORBIDDEN_SEGMENT_TUPLES:
        fenced_rel = slash.join(segs)
        cand = ctx.repo_root.joinpath(*segs)
        fenced_has_tracked = (fenced_rel in tracked_rel_files) or (
            fenced_rel in tracked_ancestor_dirs
        )
        if not fenced_has_tracked:
            if cand.exists() or cand.is_symlink():
                _append_unique_violation(violations, fenced_rel)
            continue

        fenced_prefix = fenced_rel + slash
        for tf in sorted(tracked_rel_files):
            if tf == fenced_rel or tf.startswith(fenced_prefix):
                tp = ctx.repo_root.joinpath(*tf.split(slash))
                if not tp.exists() or (tp.is_dir() and not tp.is_symlink()):
                    _append_unique_violation(violations, tf)

        if cand.is_symlink():
            if fenced_rel not in tracked_rel_files or not cand.exists():
                _append_unique_violation(violations, fenced_rel)
        elif cand.is_file():
            if fenced_rel not in tracked_rel_files:
                _append_unique_violation(violations, fenced_rel)
        elif cand.is_dir():
            if fenced_rel not in tracked_ancestor_dirs:
                _append_unique_violation(violations, fenced_rel)
            for dirpath, dirnames, filenames in os.walk(cand, followlinks=False):
                dir_p = Path(dirpath)
                dir_rel = dir_p.relative_to(ctx.repo_root).as_posix()
                if dir_rel not in tracked_ancestor_dirs:
                    _append_unique_violation(violations, dir_rel)
                for dname in dirnames:
                    sub_p = dir_p.joinpath(dname)
                    sub_rel = sub_p.relative_to(ctx.repo_root).as_posix()
                    if sub_p.is_symlink():
                        if sub_rel not in tracked_rel_files or not sub_p.exists():
                            _append_unique_violation(violations, sub_rel)
                    elif sub_rel not in tracked_ancestor_dirs:
                        _append_unique_violation(violations, sub_rel)
                for fname in filenames:
                    file_p = dir_p.joinpath(fname)
                    file_rel = file_p.relative_to(ctx.repo_root).as_posix()
                    if file_rel not in tracked_rel_files:
                        _append_unique_violation(violations, file_rel)
                    elif file_p.is_symlink() and not file_p.exists():
                        _append_unique_violation(violations, file_rel)

    require_eq(
        violations,
        [],
        f"PR #611 zero-conflict path fence violated in {ctx.repo_root}: {violations}",
    )
    return rel_fences


def audit_estate_ast_hygiene_and_links(ctx: E2EContext) -> dict[str, Any]:
    """Audit computation Python files, all 10 M5 Markdown files, and PR #611 path/prose fences."""
    verify_pr611_zero_conflict_fence(ctx)
    u0_code = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code"
    )
    require(u0_code.is_dir(), f"Missing {u0_code}")
    py_files = []
    for name in MONOGRAPH_PYTHON_FILES:
        worker = u0_code.joinpath(name)
        require(worker.is_file(), f"Missing monograph source {name}")
        py_files.append(worker)
    require(len(py_files) >= 12, f"Expected the 12 monograph sources, found {len(py_files)}")
    for pf in py_files:
        require_eq(scan_file_ast_exactness(pf), [], f"AST gate on {pf.name}")
        src = pf.read_text(encoding="utf-8")
        require_eq(scan_text_claim_hygiene(src), [], f"Claim Hygiene on {pf.name}")
        require_eq(scan_text_legacy_terms(src), [], f"Terms fence on {pf.name}")

    for rel_md in M5_ALL_MARKDOWN_TARGETS:
        mp = ctx.repo_root.joinpath(*rel_md.split("/"))
        require(mp.is_file(), f"Missing M5 Markdown deliverable {mp}")
        mtxt = mp.read_text(encoding="utf-8")
        require_eq(scan_text_legacy_terms(mtxt), [], f"Terms fence on {rel_md}")
        require_eq(
            scan_pr611_prose_non_duplication(mtxt, rel_md),
            [],
            f"PR #611 non-duplication fence on {rel_md}",
        )
        require_eq(
            check_pseudometric_separation_fence(mtxt),
            [],
            f"Pseudometric separation fence on {rel_md}",
        )
        skips = (
            EXTERNAL_LEAN_SOURCES_SKIP_HREFS
            if rel_md == "atlas/external_lean_sources.md"
            else ()
        )
        require_eq(
            validate_markdown_relative_links(ctx.repo_root, mp, skip_href_substrings=skips),
            [],
            f"Relative links on {rel_md}",
        )

    for rel_clean in M5_CLEAN_MARKDOWN_TARGETS:
        mp = ctx.repo_root.joinpath(*rel_clean.split("/"))
        require_eq(
            scan_text_claim_hygiene(mp.read_text(encoding="utf-8")),
            [],
            f"Full-file Claim Hygiene on {rel_clean}",
        )

    for rel_diff in M5_DIFF_SCOPED_MARKDOWN_TARGETS:
        require_eq(
            scan_git_diff_added_lines_claim_hygiene(ctx, rel_diff),
            [],
            f"Added-line Claim Hygiene diff on {rel_diff}",
        )

    load_committed_receipt_json(ctx)
    return {
        "md_checked": len(M5_ALL_MARKDOWN_TARGETS),
        "py_checked": len(py_files),
    }
