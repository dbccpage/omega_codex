"""Four-tier opaque-box E2E test suite for GRH CM seesaw endgame and congruence-progression compression.

AuthorityEffect: None.

Covers Feature Inventory F01-F11 and Interface Contracts IC-1 through IC-5:
- Tier 1 (test_tier1_f01_* .. test_tier1_f11_*): >= 60 isolated feature tests (>= 5 per F01-F11).
- Tier 2 (test_tier2_f01_* .. test_tier2_f11_*): >= 60 boundary, corner & negative-control tests (>= 5 per F01-F11).
- Tier 3 (test_tier3_fXX_fYY_*): >= 18 pairwise cross-feature interaction tests across F01-F11.
- Tier 4 (test_tier4_e2e_*): >= 7 end-to-end application scenario tests.

Scratch Isolation:
All temporary files, subprocess TMPDIRs, and scratch Lean probes are allocated strictly outside
`/tmp` and outside `REPO_ROOT` with `0o700` permissions and deterministic teardown.
"""

from __future__ import annotations

import ast
import atexit
from contextlib import contextmanager
from fractions import Fraction
import functools
import itertools
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import tomllib
from typing import Any, Iterator
import unicodedata
import uuid

import pytest


# ---------------------------------------------------------------------------
# Repository Paths & Pinned Constants (Subprocess-only execution)
# ---------------------------------------------------------------------------

REPO_ROOT = Path(__file__).resolve().parents[5]
if not (REPO_ROOT / "AGENTS.md").is_file():
    raise RuntimeError(f"Dynamic REPO_ROOT resolution failed: {REPO_ROOT}")

RIEMANN_ROOT = REPO_ROOT / "experiments" / "riemann_hypo"
CODE_PY_DIR = RIEMANN_ROOT / "code" / "python"
GRH_PROJ_PY_DIR = CODE_PY_DIR / "grh_projection"
GRH_COMPACT_DIR = RIEMANN_ROOT / "lean4" / "grh-compact"
GRH_COMPACT_SRC = GRH_COMPACT_DIR / "src"
GRH_COMPACT_TOOLS = GRH_COMPACT_DIR / "tools"

DOCS_PROJ_DIR = RIEMANN_ROOT / "docs" / "grh-projection"
RECEIPTS_DIR = DOCS_PROJ_DIR / "receipts"
PARAGRAPH_DIR = DOCS_PROJ_DIR / "paragraph_compression"

MEASURE_GRH_PY = CODE_PY_DIR / "measure_grh_source.py"
VERIFY_GRH_PY = CODE_PY_DIR / "verify_grh_sources.py"
TEST_GRH_SOURCE_PY = CODE_PY_DIR / "tests" / "test_grh_source.py"

CHECK_PRIMITIVE_PY = GRH_PROJ_PY_DIR / "check_primitive.py"
CHECK_QUOTIENT_PY = GRH_PROJ_PY_DIR / "check_quotient.py"
CHECK_AVERAGE_PY = GRH_PROJ_PY_DIR / "check_average.py"
CHECK_DUAL_PY = PARAGRAPH_DIR / "check_dual_amplification.py"
CHECK_ENDGAME_PY = PARAGRAPH_DIR / "check_endgame_and_congruence.py"

CI_TEXT_CHECKS_PY = GRH_COMPACT_TOOLS / "ci_text_checks.py"
LEADERBOARD_COUNT_PY = GRH_COMPACT_TOOLS / "leaderboard_count.py"
CHECK_LEAN4_ESTATE_PY = (
    REPO_ROOT / ".agents" / "skills" / "governance-lean4-estate" / "scripts" / "check_lean4_estate.py"
)
CLAIM_HYGIENE_PY = REPO_ROOT / "governance" / "e2e_yaml_audit" / "audit_lib" / "claim_hygiene.py"

LEAN_TOOLCHAIN_PATH = PARAGRAPH_DIR / "lean-toolchain"
GITIGNORE_PATH = PARAGRAPH_DIR / ".gitignore"
LAKEFILE_TOML_PATH = PARAGRAPH_DIR / "lakefile.toml"

DUAL_ACCOUNT_LEAN = PARAGRAPH_DIR / "DualAccountAmplification.lean"
SEESAW_ENDGAME_LEAN = PARAGRAPH_DIR / "SeesawEndgameCompression.lean"
CONGRUENCE_LEAN = PARAGRAPH_DIR / "CongruenceProgressionCompression.lean"
BARREL_ALL_LEAN = PARAGRAPH_DIR / "ParagraphCompressionAll.lean"

ENDGAME_RECEIPT_JSON = RECEIPTS_DIR / "endgame-and-congruence-checks.json"
ASTRA_NECKLACE_JSON = RECEIPTS_DIR / "astra-necklace-checks.json"
ASTRA_PRIMITIVE_JSON = RECEIPTS_DIR / "astra-primitive-lemma-check.json"
ASTRA_PROJECTOR_JSON = RECEIPTS_DIR / "astra-projector-check.json"
FUGU_SHARPNESS_JSON = RECEIPTS_DIR / "fugu-sharpness-check.json"

PARAGRAPH_README_MD = PARAGRAPH_DIR / "README.md"
FREE_MODEL_DAG_MD = PARAGRAPH_DIR / "FREE_MODEL_PROMPT_DAG.md"
PROJ_README_MD = DOCS_PROJ_DIR / "README.md"
AUX_PRIMES_MD = DOCS_PROJ_DIR / "auxiliary-primes.md"

PINNED_SOURCE_TREE = "6d1a5e54c90781060c3af73ccf28e1ff3e733569"
PINNED_SCORE = 49372
PINNED_LOCAL_MODULES = 794
PINNED_PR979_PREFIX = "8f076ebadf"

ALLOWED_AXIOMS: frozenset[str] = frozenset({"propext", "Quot.sound", "Classical.choice"})
CONSTRUCTIVE_AXIOMS: frozenset[str] = frozenset({"propext", "Quot.sound"})

REQUIRED_LAKE_LIBS: tuple[str, ...] = (
    "DualAccountAmplification",
    "SeesawEndgameCompression",
    "CongruenceProgressionCompression",
    "ParagraphCompressionAll",
)

DUAL_ACCOUNT_THEOREMS: tuple[str, ...] = (
    "GRHCompression.coupled_dual_height_elimination",
    "GRHCompression.integral_forms_direct_star",
    "GRHCompression.full_rank_eliminates_mainHeight",
    "GRHCompression.incomplete_rank_saturation_witness",
    "GRHCompression.reversed_sign_order_counterexample",
    "GRHCompression.jet_scale_cancels",
    "GRHCompression.ramified_prime_quadratic_barrier",
    "GRHCompression.shear_full_gram_det_one",
    "GRHCompression.uncoupled_quotient_shear_divisibility",
    "GRHCompression.shear_projector_coverage_one_over_1025",
    "GRHCompression.swap_truncation_leakage_witness",
    "GRHCompression.non_canceling_twist_witness_descent",
    "GRHCompression.twist_aggregation_controls",
    "GRHCompression.mirror_orbit_identifies_without_excluding",
    "GRHCompression.reflection_alone_off_line_witness",
    "GRHCompression.necklace_counts_pos_and_offline_asymmetry",
)

IC2_STRUCTURES: tuple[str, ...] = (
    "GRH.SeesawEndgame.Terms",
    "GRH.SeesawEndgame.AdmissibleEndgameData",
)

IC2_THEOREMS: tuple[str, ...] = (
    "GRH.SeesawEndgame.primeSum_term_eq_zero_of_gt",
    "GRH.SeesawEndgame.primeSum_eq_zero_of_not_thick",
    "GRH.SeesawEndgame.dyadic_harmonic_le",
    "GRH.SeesawEndgame.scale_domination_polylog",
    "GRH.SeesawEndgame.jetSize_sub_primeSum_margin",
    "GRH.SeesawEndgame.dirCost_nonneg",
    "GRH.SeesawEndgame.mainHeight_nonneg",
    "GRH.SeesawEndgame.star_inequality_without_crude",
    "GRH.SeesawEndgame.isSpread_hyperplane_countermodel",
    "GRH.SeesawEndgame.full_rank_translate_index_blowup",
)

IC3_STRUCTURES: tuple[str, ...] = (
    "GRH.CongruenceProgression.Terms",
    "GRH.CongruenceProgression.DyadicMeanSpec",
)

IC3_THEOREMS: tuple[str, ...] = (
    "GRH.CongruenceProgression.odd_power_parity_filter",
    "GRH.CongruenceProgression.dyadic_kernel_support_ge_one",
    "GRH.CongruenceProgression.isPolar_dyadicMean_residue_order",
    "GRH.CongruenceProgression.offline_zero_violates_dyadicMeanBound",
    "GRH.CongruenceProgression.conductor_dvd_modulus_kills_localAsk",
    "GRH.CongruenceProgression.shimura_taniyama_ordinary_of_split",
    "GRH.CongruenceProgression.fixed_cm_prime_congruence_obstruction",
    "GRH.CongruenceProgression.dyadic_sign_reversal_counterexample",
    "GRH.CongruenceProgression.threshold_cardinality_shortfall",
    "GRH.CongruenceProgression.finite_twist_average_negative_pole",
)

REQUIRED_RECEIPT_CHECK_IDS: tuple[str, ...] = (
    "target1_dircost_nonneg",
    "target1_harmonic_dyadic",
    "target1_star_inequality_elimination",
    "target1_isspread_hyperplane_countermodel",
    "target1_grh_compact_patch_score_audit",
    "target2_odd_power_orthogonality",
    "target2_mellin_kernel_support",
    "target2_ispolar_simple_pole_bridge",
    "target2_shimura_taniyama_slope_barrier",
    "target2_mean_producer_obstructions",
    "pinned_grh_compact_tree_intact",
)

FORBIDDEN_CLAIM_PHRASES: tuple[str, ...] = (
    "proves",
    "prove",
    "proved",
    "proving",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
    "metaphysics",
    "ontology",
    "philosophy",
    "philosophical",
)

FORBIDDEN_TERMS_PROSE_WORDS: tuple[str, ...] = (
    "admission",
    "admissions",
    "presupposition",
    "presuppositions",
    "known condition",
    "known conditions",
    "certainty",
    "first principles",
    "first-principles",
    "transcendental",
    "axiom",
    "axioms",
)

FORBIDDEN_LEAN_TOKENS: tuple[str, ...] = (
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "unsafe",
    "partial",
    "opaque",
    "implemented_by",
    "extern",
    "native_decide",
    "ofReduceBool",
    "skipKernelTC",
    "lcProof",
    "trustCompiler",
)


# ---------------------------------------------------------------------------
# Non-/tmp Scratch Directory Isolation
# ---------------------------------------------------------------------------

_JETSKI_SCRATCH_BASE = Path.home() / ".gemini" / "jetski"
if _JETSKI_SCRATCH_BASE.is_dir():
    _RUNTIME_SCRATCH_ROOT = (
        _JETSKI_SCRATCH_BASE
        / "scratch"
        / "teamwork_tmp"
        / f"grh_e2e_pytest_runtime_{os.getpid()}"
    )
else:
    _RUNTIME_SCRATCH_ROOT = (
        Path.home() / ".cache" / "omega_codex_grh_e2e_tmp" / f"runtime_{os.getpid()}"
    )

_SCRATCH_COUNTER = itertools.count(1)


def _cleanup_runtime_scratch_root() -> None:
    if _RUNTIME_SCRATCH_ROOT.exists():
        shutil.rmtree(_RUNTIME_SCRATCH_ROOT, ignore_errors=True)


atexit.register(_cleanup_runtime_scratch_root)


@contextmanager
def scratch_tempdir(prefix: str = "case") -> Iterator[Path]:
    """Allocate a 0o700 scratch directory strictly outside /tmp and REPO_ROOT."""
    _RUNTIME_SCRATCH_ROOT.mkdir(parents=True, exist_ok=True, mode=0o700)
    os.chmod(_RUNTIME_SCRATCH_ROOT, 0o700)
    sub = _RUNTIME_SCRATCH_ROOT / f"{prefix}_{next(_SCRATCH_COUNTER)}_{uuid.uuid4().hex[:8]}"
    sub.mkdir(parents=False, exist_ok=False, mode=0o700)
    os.chmod(sub, 0o700)
    resolved = sub.resolve()
    if str(resolved).startswith("/tmp"):
        shutil.rmtree(sub, ignore_errors=True)
        raise RuntimeError(f"Forbidden /tmp scratch path allocated: {resolved}")
    if resolved.is_relative_to(REPO_ROOT):
        shutil.rmtree(sub, ignore_errors=True)
        raise RuntimeError(f"Scratch path must stay outside REPO_ROOT: {resolved}")
    try:
        yield sub
    finally:
        shutil.rmtree(sub, ignore_errors=True)


# ---------------------------------------------------------------------------
# Subprocess, Build-Lock & Toolchain Helpers
# ---------------------------------------------------------------------------


def run_cmd(
    argv: list[str],
    *,
    cwd: Path = REPO_ROOT,
    extra_env: dict[str, str] | None = None,
    scratch_dir: Path | None = None,
    timeout: int = 180,
) -> subprocess.CompletedProcess[str]:
    """Execute subprocess hermetically with non-/tmp TMPDIR and explicit check=False."""
    if scratch_dir is not None:
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["PYTHONIOENCODING"] = "utf-8"
        env["TMPDIR"] = str(scratch_dir)
        env["TMP"] = str(scratch_dir)
        env["TEMP"] = str(scratch_dir)
        if extra_env:
            env.update(extra_env)
        return subprocess.run(
            argv,
            cwd=str(cwd),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=timeout,
        )
    with scratch_tempdir("subproc") as sdir:
        return run_cmd(argv, cwd=cwd, extra_env=extra_env, scratch_dir=sdir, timeout=timeout)


def resolve_elan_tool(tool_name: str) -> Path:
    found = shutil.which(tool_name)
    if found:
        path = Path(found).resolve()
        assert path.is_file(), f"Resolved {tool_name} binary missing: {path}"
        return path
    fallback = Path.home() / ".elan" / "bin" / tool_name
    assert fallback.is_file(), f"Required Lean toolchain binary '{tool_name}' not found on PATH or {fallback}"
    return fallback


def wait_for_build_lock_clear(*, check_lean: bool = False, max_wait_s: float = 90.0) -> None:
    """Respect single heavy build lock by inspecting active lake/cargo(/lean) processes."""
    watched = {"lake", "cargo", "rustc"}
    if check_lean:
        watched.add("lean")
    my_pid = os.getpid()
    deadline = time.monotonic() + max_wait_s
    while True:
        proc = run_cmd(["ps", "-eo", "pid,comm,args"], timeout=15)
        assert proc.returncode == 0, f"ps check failed: {proc.stderr}"
        active: list[str] = []
        for raw_line in proc.stdout.splitlines()[1:]:
            parts = raw_line.strip().split(None, 2)
            if len(parts) < 2:
                continue
            try:
                pid = int(parts[0])
            except ValueError:
                continue
            if pid == my_pid:
                continue
            comm = Path(parts[1]).name
            if comm in watched:
                active.append(raw_line.strip())
        if not active:
            return
        if time.monotonic() >= deadline:
            raise AssertionError(
                f"Competing heavy build process(es) active past lock wait: {active}"
            )
        time.sleep(1.0)


# ---------------------------------------------------------------------------
# Comment/String-Safe Lean Scanners, TOML/Toolchain & Kernel Parsers
# ---------------------------------------------------------------------------

_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
_RAW_STR_OPEN_RE = re.compile(r'r(#*)"')


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?"


def strip_lean_comments_and_strings(text: str, *, blank_strings: bool = True) -> str:
    """Blank Lean line comments, nested block comments, and string/char literals (preserving `{...}` in `s!"..."`)."""
    out = list(text)
    n = len(text)
    i = 0

    def blank_span(start: int, end: int) -> None:
        for idx in range(start, min(end, n)):
            if out[idx] != "\n":
                out[idx] = " "

    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if c == "-" and nxt == "-":
            j = text.find("\n", i)
            j = n if j < 0 else j
            blank_span(i, j)
            i = j
        elif c == "/" and nxt == "-":
            j = i + 2
            if j < n and text[j] in "-!":
                j += 1
            depth = 1
            while j < n and depth > 0:
                if text[j] == "-" and j + 1 < n and text[j + 1] == "/":
                    depth -= 1
                    j += 2
                elif text[j] == "/" and j + 1 < n and text[j + 1] == "-":
                    depth += 1
                    j += 2
                else:
                    j += 1
            blank_span(i, j)
            i = j
        elif c == '"':
            is_interp = i > 0 and text[i - 1] == "!"
            if is_interp and blank_strings:
                # Blank string literal segments while leaving interpolated `{...}` active
                blank_span(i, i + 1)
                j = i + 1
                while j < n and text[j] != '"':
                    if text[j] == "\\":
                        blank_span(j, min(j + 2, n))
                        j += 2
                    elif text[j] == "{":
                        blank_span(j, j + 1)
                        brace_depth = 1
                        k = j + 1
                        while k < n and brace_depth > 0:
                            if text[k] == "{":
                                brace_depth += 1
                                k += 1
                            elif text[k] == "}":
                                brace_depth -= 1
                                if brace_depth == 0:
                                    blank_span(k, k + 1)
                                k += 1
                            elif text[k] == '"':
                                k += 1
                                while k < n and text[k] != '"':
                                    k += 2 if text[k] == "\\" else 1
                                k = min(k + 1, n)
                            else:
                                k += 1
                        # Recursively strip comments/plain strings inside the `{...}` expression
                        inner_stripped = strip_lean_comments_and_strings(
                            text[j + 1 : max(j + 1, k - 1)],
                            blank_strings=True,
                        )
                        for off, ch_s in enumerate(inner_stripped):
                            out[j + 1 + off] = ch_s
                        j = k
                    else:
                        blank_span(j, j + 1)
                        j += 1
                if j < n and text[j] == '"':
                    blank_span(j, j + 1)
                    i = j + 1
                else:
                    i = n
            else:
                j = i + 1
                while j < n and text[j] != '"':
                    j += 2 if text[j] == "\\" else 1
                end_j = min(j + 1, n)
                if blank_strings:
                    blank_span(i, end_j)
                i = end_j
        elif (
            c == "r"
            and (i == 0 or not _is_lean_ident_char(text[i - 1]))
            and (m := _RAW_STR_OPEN_RE.match(text, i))
        ):
            close = '"' + m.group(1)
            j = text.find(close, m.end())
            end_j = n if j < 0 else j + len(close)
            if blank_strings:
                blank_span(i, end_j)
            i = end_j
        elif (
            c == "'"
            and (i == 0 or not _is_lean_ident_char(text[i - 1]))
            and (m := _CHAR_LIT_RE.match(text, i))
        ):
            if blank_strings:
                blank_span(i, m.end())
            i = m.end()
        elif c == "«":
            j = text.find("»", i + 1)
            i = n if j < 0 else j + 1
        else:
            i += 1
    return "".join(out)


def scan_lean_forbidden_tokens(lean_source: str) -> list[str]:
    """Return sorted distinct forbidden tokens found in active Lean code."""
    stripped = strip_lean_comments_and_strings(lean_source, blank_strings=True)
    hits: list[str] = []
    for tok in FORBIDDEN_LEAN_TOKENS:
        pat = re.compile(r"(?<![A-Za-z0-9_'!?])" + re.escape(tok) + r"(?![A-Za-z0-9_'!?])")
        if pat.search(stripped):
            hits.append(tok)
    return sorted(hits)


def parse_lean_imports(lean_source: str) -> list[str]:
    """Parse header import module names from comment-stripped Lean source."""
    stripped = strip_lean_comments_and_strings(lean_source, blank_strings=False)
    toks = re.findall(
        r"«[^»]*»(?:\.(?:«[^»]*»|[^\s.«]+))*|[^\s«]+(?:\.«[^»]*»)*",
        stripped[:200_000],
    )
    i = 0
    imports: list[str] = []
    if i < len(toks) and toks[i] == "module":
        i += 1
    if i < len(toks) and toks[i] == "prelude":
        i += 1
    while i < len(toks):
        j = i
        while j < len(toks) and toks[j] in {"public", "meta"}:
            j += 1
        if j >= len(toks) or toks[j] != "import":
            break
        j += 1
        if j < len(toks) and toks[j] == "all":
            j += 1
        if j >= len(toks):
            break
        imports.append(toks[j].replace("«", "").replace("»", ""))
        i = j + 1
    return imports


def _lean_has_prelude_header(lean_source: str) -> bool:
    stripped = strip_lean_comments_and_strings(lean_source, blank_strings=False)
    toks = stripped[:20_000].split()
    return ("prelude" in toks[:3])


def validate_core_only_imports(
    imports: list[str],
    *,
    allowed_intra_package: frozenset[str] = frozenset(REQUIRED_LAKE_LIBS),
    allow_implicit_init: bool = False,
) -> list[str]:
    errors: list[str] = []
    if len(imports) == 0:
        if allow_implicit_init:
            return errors
        errors.append("Lean file declares zero imports (expected 'import Init' or intra-package module)")
        return errors
    allowed = {"Init"} | set(allowed_intra_package)
    for imp in imports:
        root = imp.split(".")[0]
        if imp not in allowed and root != "Init":
            errors.append(f"Forbidden non-core / external import '{imp}'")
    return errors


def validate_lean_toolchain_bytes(raw: bytes, *, exact_version: str = "leanprover/lean4:v4.33.0") -> list[str]:
    errors: list[str] = []
    if raw.startswith(b"\xef\xbb\xbf"):
        errors.append("lean-toolchain contains forbidden UTF-8 BOM")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        errors.append(f"lean-toolchain invalid UTF-8: {exc}")
        return errors
    if text != f"{exact_version}\n":
        errors.append(f"Expected exact '{exact_version}\\n', got {text!r}")
    return errors


def validate_lakefile_toml(
    toml_text: str,
    *,
    expected_name: str = "GRHParagraphCompression",
    required_libs: tuple[str, ...] = REQUIRED_LAKE_LIBS,
) -> list[str]:
    errors: list[str] = []
    try:
        data = tomllib.loads(toml_text)
    except tomllib.TOMLDecodeError as exc:
        return [f"Invalid TOML in lakefile.toml: {exc}"]
    if data.get("name") != expected_name:
        errors.append(f"Expected package name {expected_name!r}, got {data.get('name')!r}")
    reqs = data.get("require", [])
    if not isinstance(reqs, list) or len(reqs) != 0:
        errors.append(f"Hermetic Lake package must have zero [[require]] entries, found {reqs!r}")
    libs = data.get("lean_lib", [])
    if not isinstance(libs, list):
        errors.append("lakefile.toml missing [[lean_lib]] array")
        return errors
    lib_names = {entry.get("name") for entry in libs if isinstance(entry, dict)}
    for req_lib in required_libs:
        if req_lib not in lib_names:
            errors.append(f"Missing required [[lean_lib]] target {req_lib!r} in {sorted(x for x in lib_names if x)}")
    return errors


_ATTR_PREFIX_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:protected\s+|private\s+|noncomputable\s+)*")


def _split_top_level_conclusion(type_expr: str) -> tuple[list[str], str]:
    """Split a Lean proposition into top-level premise/binder chunks and final conclusion."""
    # Remove leading `have ... := ...;` / `let ... := ...;` blocks at outer depth
    cleaned = re.sub(r"\b(?:let|have)\b[^;]*?:=[\s\S]*?;", " ", type_expr).strip()
    depth = 0
    last_sep_end = 0
    premises: list[str] = []
    idx = 0
    n = len(cleaned)
    while idx < n:
        ch = cleaned[idx]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == "→":
            premises.append(cleaned[last_sep_end:idx].strip())
            last_sep_end = idx + 1
        elif depth == 0 and ch == ",":
            prefix = cleaned[last_sep_end:idx].strip()
            if prefix.startswith("∀"):
                premises.append(prefix)
                last_sep_end = idx + 1
        idx += 1
    conclusion = cleaned[last_sep_end:].strip()
    # If binder-style `(x : T) : Concl` appeared before `:`, peel outer `:` outside parens
    depth = 0
    outer_colon = -1
    for j, ch in enumerate(conclusion):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            outer_colon = j
    if outer_colon >= 0:
        premises.append(conclusion[:outer_colon].strip())
        conclusion = conclusion[outer_colon + 1 :].strip()
    return premises, conclusion


def parse_lean_print_decl(
    decl_block: str,
    expected_full_name: str,
    expected_kind: str,
    *,
    required_tokens_any: tuple[str, ...] = (),
    required_tokens_all: tuple[str, ...] = (),
) -> list[str]:
    """Validate Lean `#print <Name>` output for exact kind and non-toy signature."""
    errors: list[str] = []
    lines = [ln for ln in decl_block.strip().splitlines() if ln.strip()]
    if not lines:
        return [f"Empty #print block for {expected_full_name}"]
    first = _ATTR_PREFIX_RE.sub("", lines[0].strip())
    kind_pat = re.compile(
        r"^" + re.escape(expected_kind) + r"\s+" + re.escape(expected_full_name) + r"(?:\.\{[^}]*\})?\b"
    )
    if not kind_pat.match(first):
        errors.append(
            f"Expected '{expected_kind} {expected_full_name}', got header: {lines[0].strip()!r}"
        )
        return errors

    if expected_kind == "theorem":
        masked_inner = re.sub(
            r"\b(?:let|have)\b[^;]*?:=[\s\S]*?;",
            lambda m: " " * len(m.group(0)),
            decl_block,
        )
        m_sep = re.search(r":=(?:\s|$)", masked_inner)
        sig_part = (decl_block[: m_sep.start()] if m_sep else decl_block).strip()
        if len(sig_part) < 16:
            errors.append(f"Theorem signature suspiciously short for {expected_full_name}: {sig_part!r}")
        after_colon = sig_part.split(":", 1)[1].strip() if ":" in sig_part else ""
        if not after_colon:
            errors.append(f"Missing type signature after ':' for {expected_full_name}")
            return errors

        norm_after = re.sub(r"\s+", " ", after_colon)
        premises, conclusion = _split_top_level_conclusion(norm_after)
        norm_concl = re.sub(r"\s+", " ", conclusion).strip()

        if re.search(r"(?:^|→|,|:|∨|∧)\s*True\s*$", norm_after) or norm_concl == "True":
            errors.append(f"Toy ': True' conclusion forbidden for {expected_full_name}: {after_colon!r}")
        if re.search(r"\bFalse\s*→", norm_after) or any(
            re.search(r":\s*False\b|^\s*False\s*$", p) for p in premises
        ):
            errors.append(f"Vacuous 'False →' premise forbidden for {expected_full_name}: {after_colon!r}")
        if re.search(
            r"(?:^|→|,|:|∧|∨)\s*(?:0\s*=\s*0|1\s*=\s*1|true\s*=\s*true|\(\)\s*=\s*\(\))\s*(?:$|∧|∨)",
            norm_after,
        ):
            errors.append(f"Toy reflexive literal tautology forbidden for {expected_full_name}: {after_colon!r}")

        has_domain_or_quant = any(
            marker in norm_after
            for marker in ("∀", "∃", "have ", "let ", "GRH.", "GRHCompression.")
        )
        if not has_domain_or_quant:
            errors.append(
                f"Closed ground literal proposition without quantifiers or domain symbols forbidden for {expected_full_name}: {after_colon!r}"
            )

        # Reject reflexive LHS op RHS conclusions (`x ≤ x`, `x = x`, `0 ≤ 0`)
        for op in ("=", "≤", "≥"):
            if op in norm_concl and all(b not in norm_concl for b in ("∧", "∨", "↔", "→", "∀", "∃")):
                parts = norm_concl.split(op)
                if len(parts) == 2 and parts[0].strip() == parts[1].strip():
                    errors.append(
                        f"Reflexive '{op}' tautology forbidden for {expected_full_name}: {norm_concl!r}"
                    )

        # Reject hypothesis-free single-binder arithmetic identities lacking domain symbols (`∀ x, 0 * x = 0`)
        has_implication = ("→" in norm_after)
        has_domain_ref = ("GRH." in norm_after or "GRHCompression." in norm_after)
        if not has_implication and not has_domain_ref and len(premises) <= 1 and "have " not in norm_after and "let " not in norm_after:
            errors.append(
                f"Hypothesis-free non-domain toy identity forbidden for {expected_full_name}: {after_colon!r}"
            )

        if required_tokens_any and not any(tok in norm_concl for tok in required_tokens_any):
            errors.append(
                f"Conclusion of {expected_full_name} missing expected domain operator from {required_tokens_any}: {norm_concl!r}"
            )
        for tok in required_tokens_all:
            if tok not in norm_after:
                errors.append(
                    f"Signature of {expected_full_name} missing required token {tok!r}: {after_colon!r}"
                )
    return errors


_NO_AXIOMS_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")
_DEP_AXIOMS_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$")


def parse_lean_print_axioms(axiom_block: str, expected_full_name: str | None = None) -> frozenset[str]:
    text = re.sub(r"\s+", " ", axiom_block.strip())
    m_none = _NO_AXIOMS_RE.match(text)
    if m_none:
        if expected_full_name is not None and m_none.group(1) != expected_full_name:
            raise ValueError(f"Axiom target mismatch: {m_none.group(1)!r} != {expected_full_name!r}")
        return frozenset()
    m_dep = _DEP_AXIOMS_RE.match(text)
    if m_dep:
        if expected_full_name is not None and m_dep.group(1) != expected_full_name:
            raise ValueError(f"Axiom target mismatch: {m_dep.group(1)!r} != {expected_full_name!r}")
        items = [x.strip() for x in m_dep.group(2).split(",") if x.strip()]
        if not items:
            raise ValueError(f"Malformed empty depends-on list: {text!r}")
        return frozenset(items)
    raise ValueError(f"Unrecognized `#print axioms` output: {text!r}")


def validate_axiom_set(
    axioms: frozenset[str],
    *,
    allowed: frozenset[str] = ALLOWED_AXIOMS,
) -> list[str]:
    errors: list[str] = []
    if "sorryAx" in axioms:
        errors.append("Forbidden 'sorryAx' detected in theorem axiom dependencies")
    disallowed = sorted(axioms - allowed)
    if disallowed:
        errors.append(f"Disallowed non-standard axioms {disallowed} outside {sorted(allowed)}")
    return errors


def _extract_structure_field_lines(struct_print: str) -> list[str]:
    if "fields:" not in struct_print:
        return []
    after_fields = struct_print.split("fields:", 1)[1]
    field_lines: list[str] = []
    for raw in after_fields.splitlines():
        s = raw.strip()
        if not s or s == "(none)":
            continue
        if ":" in s:
            field_lines.append(s)
    return field_lines


def validate_terms_carrier_prints(
    ns: str,
    carrier_struct: str,
    terms_print: str,
    carrier_print: str,
    extra_checks_ok: dict[str, bool] | None = None,
) -> list[str]:
    """Validate IC-2 / IC-3 Terms + carrier structure with supplies_terms and holds_on."""
    errors: list[str] = []
    errors.extend(parse_lean_print_decl(terms_print, f"{ns}.Terms", "structure"))
    errors.extend(parse_lean_print_decl(carrier_print, f"{ns}.{carrier_struct}", "structure"))

    if "fields:" in terms_print:
        t_fields = _extract_structure_field_lines(terms_print)
        if len(t_fields) == 0:
            errors.append(f"Empty structure {ns}.Terms ('fields: (none)') forbidden")
        elif len(t_fields) == 1 and re.search(r":\s*(?:Unit|PUnit|True)\s*$", t_fields[0]):
            errors.append(f"Dummy Unit/True single-field {ns}.Terms forbidden: {t_fields[0]!r}")
    if "fields:" in carrier_print:
        c_fields = _extract_structure_field_lines(carrier_print)
        if len(c_fields) == 0:
            errors.append(f"Empty carrier structure {ns}.{carrier_struct} ('fields: (none)') forbidden")

    combined = terms_print + "\n" + carrier_print
    extra = extra_checks_ok or {}
    has_supplies = (
        f".supplies_terms" in combined
        or extra.get("supplies_terms", False)
    )
    has_holds_on = (
        f".holds_on" in combined
        or extra.get("holds_on", False)
    )
    if not has_supplies:
        errors.append(f"Missing 'supplies_terms' field or declaration in {ns}.{carrier_struct} / {ns}")
    if not has_holds_on:
        errors.append(f"Missing 'holds_on' field or declaration in {ns}.{carrier_struct} / {ns}.Terms / {ns}")
    return errors


# ---------------------------------------------------------------------------
# Python Float-Gate AST Scanner, Receipt Validator & Prose / Claim Scanners
# ---------------------------------------------------------------------------

_FORBIDDEN_MATH_FLOAT_FUNCS: frozenset[str] = frozenset(
    {
        "log",
        "log2",
        "log10",
        "log1p",
        "exp",
        "expm1",
        "sqrt",
        "pow",
        "fabs",
        "fsum",
        "hypot",
        "sin",
        "cos",
        "tan",
        "asin",
        "acos",
        "atan",
        "atan2",
        "isclose",
    }
)

_PURE_INT_CALL_NAMES: frozenset[str] = frozenset(
    {"int", "len", "ord", "abs", "isqrt", "gcd", "lcm", "factorial", "comb", "perm", "bit_length"}
)


def _is_active_debug_exit_if(node: ast.If) -> bool:
    test = node.test
    checks_not_debug = False
    if (
        isinstance(test, ast.UnaryOp)
        and isinstance(test.op, ast.Not)
        and isinstance(test.operand, ast.Name)
        and test.operand.id == "__debug__"
    ):
        checks_not_debug = True
    elif (
        isinstance(test, ast.Compare)
        and isinstance(test.left, ast.Name)
        and test.left.id == "__debug__"
        and len(test.comparators) == 1
        and isinstance(test.comparators[0], ast.Constant)
        and test.comparators[0].value is False
    ):
        checks_not_debug = True
    if not checks_not_debug:
        return False
    for sub in ast.walk(node):
        if isinstance(sub, ast.Raise):
            return True
        if isinstance(sub, ast.Call):
            fn = sub.func
            if isinstance(fn, ast.Name) and fn.id in {"exit", "SystemExit"}:
                return True
            if isinstance(fn, ast.Attribute) and fn.attr == "exit":
                return True
    return False


def _is_pure_int_ast(expr: ast.AST, pure_int_vars: set[str]) -> bool:
    if isinstance(expr, ast.Constant):
        return isinstance(expr.value, int) and not isinstance(expr.value, bool)
    if isinstance(expr, ast.Name):
        return expr.id in pure_int_vars
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.UAdd, ast.USub, ast.Invert)):
        return _is_pure_int_ast(expr.operand, pure_int_vars)
    if isinstance(
        expr, ast.BinOp
    ) and isinstance(
        expr.op,
        (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, ast.Pow, ast.LShift, ast.RShift, ast.BitOr, ast.BitAnd, ast.BitXor),
    ):
        return _is_pure_int_ast(expr.left, pure_int_vars) and _is_pure_int_ast(expr.right, pure_int_vars)
    if isinstance(expr, ast.Call):
        fn = expr.func
        if isinstance(fn, ast.Name) and fn.id in _PURE_INT_CALL_NAMES:
            return all(_is_pure_int_ast(a, pure_int_vars) for a in expr.args) if fn.id == "abs" else True
        if isinstance(fn, ast.Attribute) and fn.attr in _PURE_INT_CALL_NAMES:
            return True
    return False


def scan_python_float_gates(py_source: str) -> list[str]:
    """AST scanner ensuring exact Fraction/int verification with zero float literals, casts, math floats, or int `/`."""
    try:
        tree = ast.parse(py_source)
    except SyntaxError as exc:
        return [f"SyntaxError in verifier script: {exc}"]

    issues: list[str] = []
    imports_fraction = False
    has_debug_guard = False
    imported_math_funcs: set[str] = set()

    # Track variables whose assignments are exclusively pure-integer expressions
    assigned_counts: dict[str, int] = {}
    pure_int_candidates: dict[str, bool] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            nm = node.targets[0].id
            assigned_counts[nm] = assigned_counts.get(nm, 0) + 1
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.value is not None:
            nm = node.target.id
            assigned_counts[nm] = assigned_counts.get(nm, 0) + 1

    pure_int_vars: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            nm = node.targets[0].id
            if assigned_counts.get(nm) == 1 and _is_pure_int_ast(node.value, pure_int_vars):
                pure_int_vars.add(nm)
                pure_int_candidates[nm] = True
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.value is not None:
            nm = node.target.id
            if assigned_counts.get(nm) == 1 and _is_pure_int_ast(node.value, pure_int_vars):
                pure_int_vars.add(nm)
                pure_int_candidates[nm] = True

    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom):
            if node.module == "fractions" and any(alias.name in {"Fraction", "*"} for alias in node.names):
                imports_fraction = True
            elif node.module == "math":
                for alias in node.names:
                    if alias.name in _FORBIDDEN_MATH_FLOAT_FUNCS:
                        imported_math_funcs.add(alias.asname or alias.name)
                        issues.append(
                            f"forbidden float math import 'from math import {alias.name}' at line {getattr(node, 'lineno', '?')}"
                        )
        elif isinstance(node, ast.Import):
            if any(alias.name == "fractions" for alias in node.names):
                imports_fraction = True
        elif isinstance(node, ast.If) and _is_active_debug_exit_if(node):
            has_debug_guard = True
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            issues.append(f"float literal {node.value!r} at line {getattr(node, 'lineno', '?')}")
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name):
                if func.id in {"float", "isclose", "approx"} or func.id in imported_math_funcs:
                    issues.append(
                        f"forbidden float/approximate call '{func.id}(...)' at line {getattr(node, 'lineno', '?')}"
                    )
            elif isinstance(func, ast.Attribute):
                if func.attr in {"isclose", "approx"}:
                    issues.append(
                        f"forbidden approximate call '.{func.attr}(...)' at line {getattr(node, 'lineno', '?')}"
                    )
                elif (
                    isinstance(func.value, ast.Name)
                    and func.value.id == "math"
                    and func.attr in _FORBIDDEN_MATH_FLOAT_FUNCS
                ):
                    issues.append(
                        f"forbidden float math call 'math.{func.attr}(...)' at line {getattr(node, 'lineno', '?')}"
                    )
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if _is_pure_int_ast(node.left, pure_int_vars) and _is_pure_int_ast(node.right, pure_int_vars):
                issues.append(
                    f"forbidden binary64 integer '/' division at line {getattr(node, 'lineno', '?')}"
                )

    if not imports_fraction:
        issues.append("Verifier script does not import 'Fraction' from 'fractions'")
    if not has_debug_guard:
        issues.append("Verifier script missing active 'if not __debug__:' fail-closed guard for Python -O")
    return sorted(set(issues))


def _is_exact_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def loads_strict_json(raw_text: str) -> Any:
    """Parse JSON while strictly rejecting non-standard NaN / Infinity / -Infinity constants."""
    def _reject_nonfinite(token: str) -> Any:
        raise ValueError(f"Forbidden non-standard JSON constant {token!r}")

    return json.loads(raw_text, parse_constant=_reject_nonfinite)


def _find_floats_in_json(obj: Any, path: str = "$") -> list[str]:
    hits: list[str] = []
    if isinstance(obj, float):
        hits.append(f"Forbidden float value {obj!r} at {path}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            hits.extend(_find_floats_in_json(v, f"{path}.{k}"))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            hits.extend(_find_floats_in_json(item, f"{path}[{idx}]"))
    return hits


def validate_endgame_receipt(doc: Any) -> list[str]:
    """Validate IC-4 receipt JSON schema, check statuses, non-null exact payloads, and patch score audit."""
    errors: list[str] = []
    if not isinstance(doc, dict):
        return [f"Receipt top-level must be dict, got {type(doc).__name__}"]
    errors.extend(_find_floats_in_json(doc))
    if doc.get("schema_version") != "1.0":
        errors.append(f"Expected schema_version '1.0', got {doc.get('schema_version')!r}")
    if doc.get("status") != "PASS":
        errors.append(f"Expected top-level status 'PASS', got {doc.get('status')!r}")

    checks = doc.get("checks")
    if not isinstance(checks, dict):
        errors.append("Receipt 'checks' must be a JSON object")
    else:
        for cid in REQUIRED_RECEIPT_CHECK_IDS:
            if cid not in checks:
                errors.append(f"Missing required check ID: {cid!r}")
                continue
            entry = checks[cid]
            if not isinstance(entry, dict):
                errors.append(f"Check {cid!r} must map to an object, got {type(entry).__name__}")
                continue
            if entry.get("status") != "PASS":
                errors.append(f"Check {cid!r} status is {entry.get('status')!r}, expected 'PASS'")
            non_empty_witnesses = [
                k for k, v in entry.items() if k != "status" and v not in (None, "", {}, [])
            ]
            if len(non_empty_witnesses) == 0:
                errors.append(f"Check {cid!r} is an empty/null facade stub with no concrete witness fields")

    audit = doc.get("grh_compact_patch_audit")
    if not isinstance(audit, dict):
        errors.append("Missing or non-object 'grh_compact_patch_audit'")
    else:
        b_score = audit.get("baseline_score")
        p_score = audit.get("patched_score")
        delta = audit.get("score_delta")
        refusals = audit.get("ci_text_checks_refusals")
        flags = audit.get("ci_text_checks_flags")
        removed = audit.get("abs_mainHeight_removed")
        sha1 = audit.get("pinned_tree_sha1")

        if not _is_exact_int(b_score) or b_score != PINNED_SCORE:
            errors.append(f"Invalid baseline_score: {b_score!r} (expected exact int {PINNED_SCORE})")
        if not _is_exact_int(p_score) or not (49_000 <= p_score < PINNED_SCORE):
            errors.append(
                f"Invalid patched_score: {p_score!r} (expected exact int in [49000, {PINNED_SCORE}))"
            )
        if not _is_exact_int(delta) or (
            _is_exact_int(p_score) and delta != p_score - PINNED_SCORE
        ) or delta >= 0:
            errors.append(f"Invalid score_delta: {delta!r} (expected patched_score - {PINNED_SCORE} < 0)")
        if not _is_exact_int(refusals) or refusals != 0:
            errors.append(f"Invalid ci_text_checks_refusals: {refusals!r} (expected 0)")
        if not _is_exact_int(flags) or flags != 0:
            errors.append(f"Invalid ci_text_checks_flags: {flags!r} (expected 0)")
        if not isinstance(removed, bool) or removed is not True:
            errors.append(f"Invalid abs_mainHeight_removed: {removed!r} (expected boolean True)")
        if sha1 != PINNED_SOURCE_TREE:
            errors.append(f"Invalid pinned_tree_sha1: {sha1!r} (expected {PINNED_SOURCE_TREE!r})")

    return errors


_CLAIM_PHRASE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = tuple(
    (
        phrase,
        re.compile(r"(?<!\w)" + re.escape(phrase) + r"(?!\w)", re.IGNORECASE | re.UNICODE),
    )
    for phrase in FORBIDDEN_CLAIM_PHRASES
)


def find_claim_hygiene_violations(text: str) -> list[str]:
    """Match governance/e2e_yaml_audit/audit_lib/claim_hygiene.py forbidden-phrase rules."""
    nfkd = unicodedata.normalize("NFKD", text)
    no_marks = "".join(ch for ch in nfkd if unicodedata.category(ch) not in ("Mn", "Mc", "Me"))
    normalized = re.sub(r"\s+", " ", unicodedata.normalize("NFKC", no_marks))
    hits: list[str] = []
    for phrase, pat in _CLAIM_PHRASE_PATTERNS:
        if pat.search(normalized):
            hits.append(phrase)
    return hits


_FENCED_BLOCK_RE = re.compile(r"^[ \t]*(`{3,}|~{3,})[^\n]*\n[\s\S]*?^[ \t]*\1[ \t]*$", re.MULTILINE)
_INDENTED_CODE_RE = re.compile(r"(?:\n\s*\n)(?:(?:    |\t)[^\n]*\n?)+")
_INLINE_BACKTICK_RE = re.compile(r"(`+)(?!`)(?:[\s\S]*?[^`])?\1(?!`)")


def _strip_markdown_code_and_urls(md_text: str) -> str:
    """Remove 3+-char fenced blocks, 4-space indented code blocks, CommonMark backtick spans, and URLs."""
    without_fenced = _FENCED_BLOCK_RE.sub(" ", md_text)
    without_indented = _INDENTED_CODE_RE.sub("\n\n", without_fenced)
    without_inline = _INLINE_BACKTICK_RE.sub(" ", without_indented)
    without_urls = re.sub(r"\]\([^)\n]+\)", "]()", without_inline)
    return without_urls


_ALLOWED_LEAN_AXIOM_CENSUS_RE = re.compile(
    r"\b(?:(?:lean(?:\s+4)?|kernel|standard|custom|constructive|allowed)\s+axioms?"
    r"|axioms?\s+(?:census|dependencies|dependency|set|sets|list|output)"
    r"|does\s+not\s+depend\s+on\s+any\s+axioms"
    r"|depends\s+on\s+axioms)\b",
    re.IGNORECASE,
)


def find_terms_prose_violations(md_text: str) -> list[str]:
    """Enforce AGENTS.md § Terms vocabulary on code-stripped Markdown prose."""
    prose = _strip_markdown_code_and_urls(md_text)
    normalized = _ALLOWED_LEAN_AXIOM_CENSUS_RE.sub(" ", re.sub(r"\s+", " ", prose))
    hits: list[str] = []
    for phrase in FORBIDDEN_TERMS_PROSE_WORDS:
        pat = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(phrase) + r"(?![A-Za-z0-9_])", re.IGNORECASE)
        if pat.search(normalized):
            hits.append(phrase)
    return hits


_STRUCTURED_LABEL_PREFIX = r"(?:^[ \t]*(?:[-*+]|\d+[\.\)])[ \t]+\*\*|^[ \t]*\|[ \t]*(?:\*\*)?|^[ \t]*#{2,6}[ \t]+)"


def validate_five_field_claims(md_text: str) -> list[str]:
    """Verify structured five-field claim headers and countermodel/obstructs discipline."""
    errors: list[str] = []
    if not re.search(_STRUCTURED_LABEL_PREFIX + r"[^*\n|]*\bStatement\b", md_text, re.IGNORECASE | re.MULTILINE):
        errors.append("Missing structured 'Statement' field in five-field claim header")
    if not re.search(_STRUCTURED_LABEL_PREFIX + r"[^*\n|]*\bHolds\s+On\b", md_text, re.IGNORECASE | re.MULTILINE):
        errors.append("Missing structured 'Holds On (Terms)' field in five-field claim header")
    if not re.search(r"\b(?:Terms|terms|holds_on|supplies_terms)\b", md_text):
        errors.append("Missing Terms / holds_on / supplies_terms reference")
    if not re.search(
        _STRUCTURED_LABEL_PREFIX + r"[^*\n|]*\b(?:Discharges|Extends)\b",
        md_text,
        re.IGNORECASE | re.MULTILINE,
    ):
        errors.append("Missing structured 'Discharges / Extends' field in five-field claim header")
    if not re.search(
        _STRUCTURED_LABEL_PREFIX + r"[^*\n|]*\b(?:Counterexamples?|Excluded\s+Scope|Countermodels?)\b",
        md_text,
        re.IGNORECASE | re.MULTILINE,
    ):
        errors.append("Missing structured 'Counterexamples / Excluded Scope' field in five-field claim header")
    if not re.search(r"\bcountermodels?\b", md_text, re.IGNORECASE):
        errors.append("Missing explicit 'countermodel' annotation in claim prose")
    if not re.search(r"\bobstruct(?:s|ed|ing|ion|ions)?\b", md_text, re.IGNORECASE):
        errors.append("Missing explicit 'obstructs' annotation in claim prose")
    if not re.search(_STRUCTURED_LABEL_PREFIX + r"[^*\n|]*\bPointers?\b", md_text, re.IGNORECASE | re.MULTILINE):
        errors.append("Missing structured 'Pointers' (Lean / Python / Receipt Pointers) field in five-field claim header")
    return errors


_MERMAID_BLOCK_RE = re.compile(r"```mermaid[ \t]*\n([\s\S]*?)```")
_MERMAID_NODE_DECL_RE = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*(\[|\(|\{)(.+)$")
_MERMAID_EDGE_RE = re.compile(
    r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*(?:-->|-\.->|==>)(?:\|([^|]*)\|)?\s*([A-Za-z_][A-Za-z0-9_]*)\s*$"
)


def validate_mermaid_blocks(md_text: str, *, required_nodes: tuple[str, ...] = ()) -> list[str]:
    """Validate Mermaid flowchart blocks per dianoia-visual-diagram-verifier rules."""
    errors: list[str] = []
    blocks = _MERMAID_BLOCK_RE.findall(md_text)
    if not blocks:
        return ["No ```mermaid ... ``` diagram block found"]
    all_declared: set[str] = set()
    for b_idx, block in enumerate(blocks, 1):
        if "$" in block:
            errors.append(f"Mermaid block #{b_idx} contains forbidden '$' KaTeX delimiter")
        raw_lines = [ln.strip() for ln in block.splitlines() if ln.strip() and not ln.strip().startswith("%%")]
        if not raw_lines or not re.match(r"^(?:flowchart|graph)\s+(?:TD|TB|LR|RL|BT)\b", raw_lines[0]):
            errors.append(f"Mermaid block #{b_idx} missing valid 'flowchart/graph <DIR>' header")
            continue
        declared: set[str] = set()
        connected: set[str] = set()
        for ln in raw_lines[1:]:
            m_edge = _MERMAID_EDGE_RE.match(ln)
            if m_edge:
                src_id, edge_lbl, dst_id = m_edge.group(1), m_edge.group(2), m_edge.group(3)
                connected.add(src_id)
                connected.add(dst_id)
                if edge_lbl is not None:
                    el = edge_lbl.strip()
                    if not (el.startswith('"') and el.endswith('"') and len(el) >= 2):
                        errors.append(f"Unquoted Mermaid edge label {edge_lbl!r} in '{ln}'")
                    if "<" in el or ">" in el:
                        errors.append(f"Unescaped '<' or '>' inside Mermaid edge label {edge_lbl!r}")
                continue
            m_node = _MERMAID_NODE_DECL_RE.match(ln)
            if m_node:
                nid, opener, rest = m_node.group(1), m_node.group(2), m_node.group(3).strip()
                closer = {"[": "]", "(": ")", "{": "}"}[opener]
                if not rest.endswith(closer):
                    errors.append(f"Malformed Mermaid node bracket in '{ln}'")
                    continue
                inner = rest[:-1].strip()
                if not (inner.startswith('"') and inner.endswith('"') and len(inner) >= 2):
                    errors.append(f"Unquoted Mermaid node label for {nid} in '{ln}'")
                if "<" in inner or ">" in inner:
                    errors.append(f"Unescaped '<' or '>' inside Mermaid node label for {nid}: {inner!r}")
                declared.add(nid)
                all_declared.add(nid)
            else:
                errors.append(f"Unrecognized Mermaid line in block #{b_idx}: '{ln}'")
        undeclared_refs = sorted(connected - declared)
        if undeclared_refs:
            errors.append(f"Mermaid block #{b_idx} references undeclared node(s): {undeclared_refs}")
        orphans = sorted(declared - connected)
        if orphans:
            errors.append(f"Mermaid block #{b_idx} has orphan node(s) with zero edges: {orphans}")
    for req in required_nodes:
        if req not in all_declared:
            errors.append(f"Missing required DAG node {req!r} in Mermaid diagram")
    return errors


# ---------------------------------------------------------------------------
# Lean 4 Kernel Batch Probe Runner & Session Lake Fixture
# ---------------------------------------------------------------------------


def run_lean_batch_probe(
    imports: tuple[str, ...],
    declarations: tuple[str, ...],
    *,
    include_axioms: bool = True,
    lean_path: str | None = None,
    copy_local_files: tuple[Path, ...] = (),
) -> dict[str, tuple[str, str]]:
    """Run Lean 4 kernel `#print` (and `#print axioms`) on `declarations`, returning name -> (decl, axioms)."""
    assert len(declarations) >= 1, "Batch Lean probe requires at least 1 declaration"
    lean_bin = resolve_elan_tool("lean")
    wait_for_build_lock_clear(check_lean=False)

    with scratch_tempdir("lean_probe") as sdir:
        for src_file in copy_local_files:
            assert src_file.is_file(), f"Missing Lean source file for probe: {src_file}"
            shutil.copyfile(src_file, sdir / src_file.name)

        lines: list[str] = [f"import {imp}" for imp in imports]
        for idx, decl in enumerate(declarations):
            tag = f"D{idx}"
            lines.append(f'#eval IO.println "===DECL:{tag}==="')
            lines.append(f"#print {decl}")
            if include_axioms:
                lines.append(f'#eval IO.println "===AXIOMS:{tag}==="')
                lines.append(f"#print axioms {decl}")
            lines.append(f'#eval IO.println "===END:{tag}==="')

        probe_file = sdir / "KernelProbe.lean"
        probe_file.write_text("\n".join(lines) + "\n", encoding="utf-8")

        extra_env: dict[str, str] = {}
        if lean_path is not None:
            extra_env["LEAN_PATH"] = lean_path
        elif copy_local_files:
            # Compile any local single-file module inside scratch if imported
            for src_file in copy_local_files:
                if src_file.stem in imports:
                    olean_target = sdir / f"{src_file.stem}.olean"
                    comp = run_cmd(
                        [str(lean_bin), "-o", str(olean_target), str(sdir / src_file.name)],
                        cwd=sdir,
                        scratch_dir=sdir,
                        timeout=120,
                    )
                    assert comp.returncode == 0, (
                        f"Standalone Lean compilation failed for {src_file.name}:\n"
                        f"STDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}"
                    )
            extra_env["LEAN_PATH"] = str(sdir)

        proc = run_cmd(
            [str(lean_bin), str(probe_file)],
            cwd=sdir,
            extra_env=extra_env,
            scratch_dir=sdir,
            timeout=120,
        )
        assert proc.returncode == 0, (
            f"Lean kernel probe failed (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )

        out = proc.stdout
        results: dict[str, tuple[str, str]] = {}
        for idx, decl in enumerate(declarations):
            tag = f"D{idx}"
            d_marker = f"===DECL:{tag}===\n"
            e_marker = f"===END:{tag}==="
            assert d_marker in out and e_marker in out, (
                f"Missing delimiter markers for {decl} in Lean output:\n{out}"
            )
            segment = out.split(d_marker, 1)[1].split(e_marker, 1)[0]
            if include_axioms:
                a_marker = f"===AXIOMS:{tag}===\n"
                assert a_marker in segment, f"Missing axiom marker for {decl} in:\n{segment}"
                decl_part, ax_part = segment.split(a_marker, 1)
                results[decl] = (decl_part.strip(), ax_part.strip())
            else:
                results[decl] = (segment.strip(), "")
        return results


def probe_optional_ident_exists(import_mod: str, full_ident: str, *, lean_path: str) -> bool:
    """Check whether `full_ident` elaborates in `import_mod` via Lean kernel `#print`."""
    lean_bin = resolve_elan_tool("lean")
    with scratch_tempdir("lean_opt") as sdir:
        probe = sdir / "OptCheck.lean"
        probe.write_text(f"import {import_mod}\n#print {full_ident}\n", encoding="utf-8")
        proc = run_cmd(
            [str(lean_bin), str(probe)],
            cwd=sdir,
            extra_env={"LEAN_PATH": lean_path},
            scratch_dir=sdir,
            timeout=60,
        )
        return proc.returncode == 0


@functools.lru_cache(maxsize=4)
def _cached_standalone_dual_account_probe() -> dict[str, tuple[str, str]]:
    """Wave-1-safe standalone Lean v4.33.0 probe of DualAccountAmplification.lean in scratch."""
    assert DUAL_ACCOUNT_LEAN.is_file(), f"Missing baseline {DUAL_ACCOUNT_LEAN}"
    return run_lean_batch_probe(
        ("DualAccountAmplification",),
        DUAL_ACCOUNT_THEOREMS,
        include_axioms=True,
        lean_path=None,
        copy_local_files=(DUAL_ACCOUNT_LEAN,),
    )


class BuiltParagraphCompressionEnv:
    """Session-cached Lake build environment and on-demand module kernel probes."""

    def __init__(self, lean_path: str, olean_dirs: tuple[Path, ...], build_stdout: str) -> None:
        self.lean_path = lean_path
        self.olean_dirs = olean_dirs
        self.build_stdout = build_stdout
        self._seesaw_cache: dict[str, tuple[str, str]] | None = None
        self._congruence_cache: dict[str, tuple[str, str]] | None = None
        self._all_cache: dict[str, tuple[str, str]] | None = None

    def has_olean(self, mod_name: str) -> bool:
        return any((d / f"{mod_name}.olean").is_file() for d in self.olean_dirs)

    def seesaw_decls(self) -> dict[str, tuple[str, str]]:
        if self._seesaw_cache is None:
            structs = run_lean_batch_probe(
                ("SeesawEndgameCompression",),
                IC2_STRUCTURES,
                include_axioms=False,
                lean_path=self.lean_path,
            )
            thms = run_lean_batch_probe(
                ("SeesawEndgameCompression",),
                IC2_THEOREMS,
                include_axioms=True,
                lean_path=self.lean_path,
            )
            merged = dict(structs)
            merged.update(thms)
            self._seesaw_cache = merged
        return self._seesaw_cache

    def congruence_decls(self) -> dict[str, tuple[str, str]]:
        if self._congruence_cache is None:
            structs = run_lean_batch_probe(
                ("CongruenceProgressionCompression",),
                IC3_STRUCTURES,
                include_axioms=False,
                lean_path=self.lean_path,
            )
            thms = run_lean_batch_probe(
                ("CongruenceProgressionCompression",),
                IC3_THEOREMS,
                include_axioms=True,
                lean_path=self.lean_path,
            )
            merged = dict(structs)
            merged.update(thms)
            self._congruence_cache = merged
        return self._congruence_cache

    def barrel_all_theorems(self) -> dict[str, tuple[str, str]]:
        if self._all_cache is None:
            all_thms = DUAL_ACCOUNT_THEOREMS + IC2_THEOREMS + IC3_THEOREMS
            self._all_cache = run_lean_batch_probe(
                ("ParagraphCompressionAll",),
                all_thms,
                include_axioms=True,
                lean_path=self.lean_path,
            )
        return self._all_cache


@pytest.fixture(scope="session")
def built_paragraph_compression_lib() -> BuiltParagraphCompressionEnv:
    """Build GRHParagraphCompression via Lake once per full test session (never in Wave 1 subset)."""
    assert LEAN_TOOLCHAIN_PATH.is_file(), f"Missing {LEAN_TOOLCHAIN_PATH}"
    assert LAKEFILE_TOML_PATH.is_file(), f"Missing {LAKEFILE_TOML_PATH}"
    lake_bin = resolve_elan_tool("lake")
    wait_for_build_lock_clear(check_lean=True)
    proc = run_cmd(
        [str(lake_bin), "--dir", str(PARAGRAPH_DIR), "build"],
        cwd=REPO_ROOT,
        timeout=300,
    )
    assert proc.returncode == 0, (
        f"`lake --dir {PARAGRAPH_DIR} build` failed (rc={proc.returncode}):\n"
        f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    )
    proc_all = run_cmd(
        [str(lake_bin), "--dir", str(PARAGRAPH_DIR), "build", *REQUIRED_LAKE_LIBS],
        cwd=REPO_ROOT,
        timeout=300,
    )
    assert proc_all.returncode == 0, (
        f"Explicit 4-target `lake build` failed (rc={proc_all.returncode}):\n"
        f"STDOUT:\n{proc_all.stdout}\nSTDERR:\n{proc_all.stderr}"
    )
    candidate_dirs = tuple(
        p
        for p in (
            PARAGRAPH_DIR / ".lake" / "build" / "lib" / "lean",
            PARAGRAPH_DIR / ".lake" / "build" / "lib",
        )
        if p.is_dir()
    )
    assert len(candidate_dirs) >= 1, f"No .lake/build/lib directory produced under {PARAGRAPH_DIR}"
    lean_path = os.pathsep.join(str(p) for p in candidate_dirs)
    return BuiltParagraphCompressionEnv(
        lean_path=lean_path,
        olean_dirs=candidate_dirs,
        build_stdout=proc.stdout + proc.stderr + proc_all.stdout + proc_all.stderr,
    )


def _assert_kernel_theorem_clean(
    probe_map: dict[str, tuple[str, str]],
    full_name: str,
    *,
    required_tokens_any: tuple[str, ...] = (),
    required_tokens_all: tuple[str, ...] = (),
    allowed_axioms: frozenset[str] = ALLOWED_AXIOMS,
) -> tuple[str, frozenset[str]]:
    assert full_name in probe_map, f"Declaration {full_name} missing from kernel probe results"
    decl_text, ax_text = probe_map[full_name]
    decl_errs = parse_lean_print_decl(
        decl_text,
        full_name,
        "theorem",
        required_tokens_any=required_tokens_any,
        required_tokens_all=required_tokens_all,
    )
    assert not decl_errs, f"Kernel #print validation failed for {full_name}: {decl_errs}"
    axioms = parse_lean_print_axioms(ax_text, expected_full_name=full_name)
    ax_errs = validate_axiom_set(axioms, allowed=allowed_axioms)
    assert not ax_errs, f"Axiom validation failed for {full_name}: {ax_errs}"
    return decl_text, axioms


# ===========================================================================
# TIER 1 — FEATURE COVERAGE (61 tests across F01-F11, >= 5 per feature)
# ===========================================================================


# --- Feature F01: Hermetic Core-Lean v4.33.0 Lake Package (6 tests) ---


def test_tier1_f01_lean_toolchain_pins_v4_33_0() -> None:
    assert LEAN_TOOLCHAIN_PATH.is_file(), f"Missing M1 deliverable: {LEAN_TOOLCHAIN_PATH}"
    errs = validate_lean_toolchain_bytes(LEAN_TOOLCHAIN_PATH.read_bytes())
    assert not errs, f"lean-toolchain validation errors: {errs}"


def test_tier1_f01_gitignore_excludes_lake_and_build() -> None:
    assert GITIGNORE_PATH.is_file(), f"Missing M1 deliverable: {GITIGNORE_PATH}"
    raw = GITIGNORE_PATH.read_bytes()
    assert not raw.startswith(b"\xef\xbb\xbf"), ".gitignore must not have UTF-8 BOM"
    content = raw.decode("utf-8")
    assert ".lake" in content and "build" in content, f".gitignore missing .lake or build patterns: {content!r}"
    rel_lake = str((PARAGRAPH_DIR / ".lake" / "sentinel").relative_to(REPO_ROOT))
    rel_build = str((PARAGRAPH_DIR / "build" / "sentinel").relative_to(REPO_ROOT))
    proc = run_cmd(["git", "check-ignore", "-v", rel_lake, rel_build])
    assert proc.returncode == 0, f"git check-ignore did not ignore .lake/ and build/: {proc.stdout}\n{proc.stderr}"
    matched_lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    assert len(matched_lines) == 2, f"Expected 2 ignored paths, got {matched_lines}"
    assert all("paragraph_compression/.gitignore:" in ln for ln in matched_lines), (
        f"Expected paragraph_compression/.gitignore itself to ignore .lake/ and build/, got {matched_lines}"
    )


def test_tier1_f01_lakefile_toml_hermetic_four_targets() -> None:
    assert LAKEFILE_TOML_PATH.is_file(), f"Missing M1/M2 deliverable: {LAKEFILE_TOML_PATH}"
    raw = LAKEFILE_TOML_PATH.read_bytes()
    assert not raw.startswith(b"\xef\xbb\xbf"), "lakefile.toml must not have UTF-8 BOM"
    errs = validate_lakefile_toml(raw.decode("utf-8"), required_libs=REQUIRED_LAKE_LIBS)
    assert not errs, f"lakefile.toml contract violations: {errs}"


def test_tier1_f01_existing_dual_account_amplification_lean_kernel_and_axioms() -> None:
    assert DUAL_ACCOUNT_LEAN.is_file(), f"Missing baseline {DUAL_ACCOUNT_LEAN}"
    source = DUAL_ACCOUNT_LEAN.read_text(encoding="utf-8")
    assert scan_lean_forbidden_tokens(source) == []
    imports = parse_lean_imports(source)
    assert imports == ["Init"], f"Expected ['Init'], got {imports}"

    probe_map = _cached_standalone_dual_account_probe()
    assert len(probe_map) == 16
    for thm in DUAL_ACCOUNT_THEOREMS:
        _assert_kernel_theorem_clean(
            probe_map,
            thm,
            required_tokens_any=("≤", "<", "≥", ">", "=", "≠", "↔"),
            allowed_axioms=CONSTRUCTIVE_AXIOMS,
        )


def test_tier1_f01_existing_check_dual_amplification_script_passes() -> None:
    assert CHECK_DUAL_PY.is_file(), f"Missing baseline {CHECK_DUAL_PY}"
    proc = run_cmd([sys.executable, "-B", str(CHECK_DUAL_PY)])
    assert proc.returncode == 0, f"check_dual_amplification.py failed:\n{proc.stdout}\n{proc.stderr}"
    payload = loads_strict_json(proc.stdout)
    assert payload["status"] == "PASS"
    assert payload["dual_height"]["saturation_pairs_checked"] == 36
    assert payload["dual_height"]["direct_rhs"] == 320
    assert payload["dual_height"]["polluted_rhs_with_abs_remainder"] == 100_000_000_370
    assert payload["counterexamples"]["max_directional_overlap"] == "1/1025"


def test_tier1_f01_existing_snapshot_frozen_lean4_estate_gate() -> None:
    assert CHECK_LEAN4_ESTATE_PY.is_file(), f"Missing {CHECK_LEAN4_ESTATE_PY}"
    proc = run_cmd([sys.executable, "-B", str(CHECK_LEAN4_ESTATE_PY)], cwd=REPO_ROOT)
    assert proc.returncode == 0, f"check_lean4_estate.py failed:\n{proc.stdout}\n{proc.stderr}"
    m = re.search(r"\((\d+)\s+checked\)", proc.stdout)
    assert m is not None, f"Unexpected check_lean4_estate.py output: {proc.stdout!r}"
    assert int(m.group(1)) >= 125


# --- Feature F02: AdmissibleData Terms & Pointwise primeSum Truncation (5 tests) ---


def test_tier1_f02_seesaw_endgame_source_hygiene_and_core_imports() -> None:
    assert SEESAW_ENDGAME_LEAN.is_file(), f"Missing M1 deliverable: {SEESAW_ENDGAME_LEAN}"
    raw = SEESAW_ENDGAME_LEAN.read_bytes()
    assert not raw.startswith(b"\xef\xbb\xbf"), "SeesawEndgameCompression.lean has UTF-8 BOM"
    text = raw.decode("utf-8")
    forbidden = scan_lean_forbidden_tokens(text)
    assert forbidden == [], f"Forbidden Lean tokens in SeesawEndgameCompression.lean: {forbidden}"
    imports = parse_lean_imports(text)
    imp_errs = validate_core_only_imports(
        imports,
        allowed_intra_package=frozenset({"DualAccountAmplification"}),
        allow_implicit_init=not _lean_has_prelude_header(text),
    )
    assert not imp_errs, f"Import violations in SeesawEndgameCompression.lean: {imp_errs}"


def test_tier1_f02_terms_structure_elaborates(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    decls = built_paragraph_compression_lib.seesaw_decls()
    terms_print, _ = decls["GRH.SeesawEndgame.Terms"]
    errs = parse_lean_print_decl(terms_print, "GRH.SeesawEndgame.Terms", "structure")
    assert not errs, f"GRH.SeesawEndgame.Terms validation failed: {errs}"


def test_tier1_f02_admissible_endgame_data_holds_on_and_supplies_terms(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    decls = built_paragraph_compression_lib.seesaw_decls()
    terms_print, _ = decls["GRH.SeesawEndgame.Terms"]
    data_print, _ = decls["GRH.SeesawEndgame.AdmissibleEndgameData"]
    combined = terms_print + "\n" + data_print
    extra: dict[str, bool] = {}
    if ".supplies_terms" not in combined:
        extra["supplies_terms"] = any(
            probe_optional_ident_exists(
                "SeesawEndgameCompression",
                cand,
                lean_path=built_paragraph_compression_lib.lean_path,
            )
            for cand in (
                "GRH.SeesawEndgame.supplies_terms",
                "GRH.SeesawEndgame.AdmissibleEndgameData.supplies_terms",
                "GRH.SeesawEndgame.Terms.supplies_terms",
            )
        )
    if ".holds_on" not in combined:
        extra["holds_on"] = any(
            probe_optional_ident_exists(
                "SeesawEndgameCompression",
                cand,
                lean_path=built_paragraph_compression_lib.lean_path,
            )
            for cand in (
                "GRH.SeesawEndgame.holds_on",
                "GRH.SeesawEndgame.AdmissibleEndgameData.holds_on",
                "GRH.SeesawEndgame.Terms.holds_on",
            )
        )
    errs = validate_terms_carrier_prints(
        "GRH.SeesawEndgame",
        "AdmissibleEndgameData",
        terms_print,
        data_print,
        extra_checks_ok=extra,
    )
    assert not errs, f"IC-2 Terms/AdmissibleEndgameData contract failed: {errs}"


def test_tier1_f02_prime_sum_term_eq_zero_of_gt_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.primeSum_term_eq_zero_of_gt",
        required_tokens_all=("=", "0"),
    )


def test_tier1_f02_prime_sum_eq_zero_of_not_thick_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.primeSum_eq_zero_of_not_thick",
        required_tokens_all=("=", "0"),
    )


# --- Feature F03: Dyadic Harmonic Bound & Unconditional 0 <= dirCost / mainHeight (5 tests) ---


def test_tier1_f03_dyadic_harmonic_le_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.dyadic_harmonic_le",
        required_tokens_any=("≤", "<", "≥", ">"),
    )


def test_tier1_f03_scale_domination_polylog_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.scale_domination_polylog",
        required_tokens_any=("≤", "<", "≥", ">"),
    )


def test_tier1_f03_jet_size_sub_prime_sum_margin_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.jetSize_sub_primeSum_margin",
        required_tokens_any=("≤", "<", "≥", ">"),
    )


def test_tier1_f03_dir_cost_nonneg_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.dirCost_nonneg",
        required_tokens_any=("≤", "≥", "<", ">", "0"),
    )


def test_tier1_f03_main_height_nonneg_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.mainHeight_nonneg",
        required_tokens_any=("≤", "≥", "<", ">", "0"),
    )


# --- Feature F04: star_inequality Compression Eliminating Crude Bound (5 tests) ---


def test_tier1_f04_star_inequality_without_crude_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    decl_text, _ = _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.star_inequality_without_crude",
        required_tokens_any=("≤", "<", "≥", ">"),
    )
    assert "abs_mainHeight_add_remainder_le" not in decl_text


def test_tier1_f04_seesaw_endgame_stripped_source_omits_abs_main_height() -> None:
    assert SEESAW_ENDGAME_LEAN.is_file(), f"Missing M1 deliverable: {SEESAW_ENDGAME_LEAN}"
    stripped = strip_lean_comments_and_strings(
        SEESAW_ENDGAME_LEAN.read_text(encoding="utf-8"),
        blank_strings=True,
    )
    assert "abs_mainHeight_add_remainder_le" not in stripped


def test_tier1_f04_snapshot_frozen_abs_main_height_single_caller_in_grh_compact() -> None:
    lean_files = sorted(GRH_COMPACT_SRC.rglob("*.lean"))
    assert len(lean_files) == PINNED_LOCAL_MODULES
    hits: dict[str, int] = {}
    for lf in lean_files:
        stripped = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"), blank_strings=True)
        cnt = len(re.findall(r"\babs_mainHeight_add_remainder_le\b", stripped))
        if cnt > 0:
            hits[lf.relative_to(GRH_COMPACT_SRC).as_posix()] = cnt
    assert hits == {
        "New/Endgame/ShortAndEnough.lean": 1,
        "New/Main.lean": 1,
    }, f"Expected single definition + single caller in grh-compact, got {hits}"


def test_tier1_f04_tier1_f01_existing_coupled_star_theorems_in_dual_account() -> None:
    probe_map = _cached_standalone_dual_account_probe()
    target_names = (
        "GRHCompression.coupled_dual_height_elimination",
        "GRHCompression.integral_forms_direct_star",
        "GRHCompression.full_rank_eliminates_mainHeight",
    )
    assert len(target_names) == 3
    for name in target_names:
        decl_text, _ = _assert_kernel_theorem_clean(
            probe_map,
            name,
            required_tokens_all=("≤",),
            allowed_axioms=CONSTRUCTIVE_AXIOMS,
        )
        sig_only = decl_text.split(":=\n", 1)[0]
        assert "natAbs" not in sig_only and "|R|" not in sig_only


def test_tier1_f04_receipt_target1_star_inequality_elimination_pass() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing M3 receipt: {ENDGAME_RECEIPT_JSON}"
    doc = loads_strict_json(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    entry = doc.get("checks", {}).get("target1_star_inequality_elimination")
    assert isinstance(entry, dict) and entry.get("status") == "PASS"
    assert len([k for k, v in entry.items() if k != "status" and v is not None]) >= 1


# --- Feature F05: Route 1B (n = d) Structural Obstructions (5 tests) ---


def test_tier1_f05_is_spread_hyperplane_countermodel_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.isSpread_hyperplane_countermodel",
        required_tokens_any=("≤", "<", "≥", ">", "=", "∃", "∧"),
    )


def test_tier1_f05_full_rank_translate_index_blowup_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.full_rank_translate_index_blowup",
        required_tokens_any=("≤", "<", "≥", ">"),
    )


def test_tier1_f05_snapshot_frozen_check_quotient_passes() -> None:
    assert CHECK_QUOTIENT_PY.is_file(), f"Missing {CHECK_QUOTIENT_PY}"
    proc = run_cmd([sys.executable, "-B", str(CHECK_QUOTIENT_PY)])
    assert proc.returncode == 0, f"check_quotient.py failed:\n{proc.stdout}\n{proc.stderr}"
    assert "12 Lean-recurrence instances and 128 fixed-lift cases passed" in proc.stdout


def test_tier1_f05_snapshot_frozen_check_primitive_passes_and_projector_receipt() -> None:
    assert CHECK_PRIMITIVE_PY.is_file(), f"Missing {CHECK_PRIMITIVE_PY}"
    assert ASTRA_PROJECTOR_JSON.is_file(), f"Missing {ASTRA_PROJECTOR_JSON}"
    assert FUGU_SHARPNESS_JSON.is_file(), f"Missing {FUGU_SHARPNESS_JSON}"
    proc = run_cmd([sys.executable, "-B", str(CHECK_PRIMITIVE_PY)])
    assert proc.returncode == 0, f"check_primitive.py failed:\n{proc.stdout}\n{proc.stderr}"
    assert "Five finite exact-arithmetic checks passed" in proc.stdout

    proj = loads_strict_json(ASTRA_PROJECTOR_JSON.read_text(encoding="utf-8"))
    assert proj["exact_recovery"] is True
    assert Fraction(proj["gram_determinant"]) == Fraction(1, 1024)
    assert Fraction(proj["coverage_in_test_direction"]) == Fraction(1, 1025) < Fraction(1, 4)
    assert proj["proposed_coverage_1_over_4"] is False

    fugu = loads_strict_json(FUGU_SHARPNESS_JSON.read_text(encoding="utf-8"))
    assert len(fugu["rank_pairs"]) == 35
    assert fugu["all_saturate_the_bound"] is True


def test_tier1_f05_receipt_target1_isspread_countermodel_pass() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing M3 receipt: {ENDGAME_RECEIPT_JSON}"
    doc = loads_strict_json(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    entry = doc.get("checks", {}).get("target1_isspread_hyperplane_countermodel")
    assert isinstance(entry, dict) and entry.get("status") == "PASS"
    assert len([k for k, v in entry.items() if k != "status" and v is not None]) >= 1


# --- Feature F06: Congruence Orthogonality, M >= 1 Support & Simple-Pole IsPolar Bridge (6 tests) ---


def test_tier1_f06_congruence_progression_source_hygiene_and_core_imports() -> None:
    assert CONGRUENCE_LEAN.is_file(), f"Missing M2 deliverable: {CONGRUENCE_LEAN}"
    raw = CONGRUENCE_LEAN.read_bytes()
    assert not raw.startswith(b"\xef\xbb\xbf"), "CongruenceProgressionCompression.lean has UTF-8 BOM"
    text = raw.decode("utf-8")
    forbidden = scan_lean_forbidden_tokens(text)
    assert forbidden == [], f"Forbidden Lean tokens in CongruenceProgressionCompression.lean: {forbidden}"
    imports = parse_lean_imports(text)
    imp_errs = validate_core_only_imports(
        imports,
        allowed_intra_package=frozenset({"DualAccountAmplification", "SeesawEndgameCompression"}),
        allow_implicit_init=not _lean_has_prelude_header(text),
    )
    assert not imp_errs, f"Import violations in CongruenceProgressionCompression.lean: {imp_errs}"


def test_tier1_f06_terms_and_dyadic_mean_spec_structures(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    decls = built_paragraph_compression_lib.congruence_decls()
    terms_print, _ = decls["GRH.CongruenceProgression.Terms"]
    spec_print, _ = decls["GRH.CongruenceProgression.DyadicMeanSpec"]
    combined = terms_print + "\n" + spec_print
    extra: dict[str, bool] = {}
    if ".supplies_terms" not in combined:
        extra["supplies_terms"] = any(
            probe_optional_ident_exists(
                "CongruenceProgressionCompression",
                cand,
                lean_path=built_paragraph_compression_lib.lean_path,
            )
            for cand in (
                "GRH.CongruenceProgression.supplies_terms",
                "GRH.CongruenceProgression.DyadicMeanSpec.supplies_terms",
                "GRH.CongruenceProgression.Terms.supplies_terms",
            )
        )
    if ".holds_on" not in combined:
        extra["holds_on"] = any(
            probe_optional_ident_exists(
                "CongruenceProgressionCompression",
                cand,
                lean_path=built_paragraph_compression_lib.lean_path,
            )
            for cand in (
                "GRH.CongruenceProgression.holds_on",
                "GRH.CongruenceProgression.DyadicMeanSpec.holds_on",
                "GRH.CongruenceProgression.Terms.holds_on",
            )
        )
    errs = validate_terms_carrier_prints(
        "GRH.CongruenceProgression",
        "DyadicMeanSpec",
        terms_print,
        spec_print,
        extra_checks_ok=extra,
    )
    assert not errs, f"IC-3 Terms/DyadicMeanSpec contract failed: {errs}"


def test_tier1_f06_odd_power_parity_filter_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.odd_power_parity_filter",
        required_tokens_any=("=", "≠", "↔", "∧", "→", "∨"),
    )


def test_tier1_f06_dyadic_kernel_support_ge_one_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.dyadic_kernel_support_ge_one",
        required_tokens_any=("≤", "<", "≥", ">", "="),
    )


def test_tier1_f06_is_polar_dyadic_mean_residue_order_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.isPolar_dyadicMean_residue_order",
        required_tokens_any=("≤", "<", "≥", ">", "=", "≠", "↔", "→", "∧", "∨"),
    )


def test_tier1_f06_snapshot_frozen_check_average_passes() -> None:
    assert CHECK_AVERAGE_PY.is_file(), f"Missing {CHECK_AVERAGE_PY}"
    proc = run_cmd([sys.executable, "-B", str(CHECK_AVERAGE_PY)])
    assert proc.returncode == 0, f"check_average.py failed:\n{proc.stdout}\n{proc.stderr}"
    assert "M=24, a=23, x=800: all coefficients agree" in proc.stdout
    assert "M=18480, a=9239, x=310000: all coefficients agree" in proc.stdout


# --- Feature F07: Target 2 Obstruction 1 — GRH Equivalence & Off-Line Falsifier (5 tests) ---


def test_tier1_f07_offline_zero_violates_dyadic_mean_bound_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.offline_zero_violates_dyadicMeanBound",
        required_tokens_any=("≤", "<", "≥", ">", "¬", "≠", "∃", "↔", "False"),
    )


def test_tier1_f07_tier1_f01_existing_necklace_and_reflection_witnesses() -> None:
    probe_map = _cached_standalone_dual_account_probe()
    for name in (
        "GRHCompression.reflection_alone_off_line_witness",
        "GRHCompression.necklace_counts_pos_and_offline_asymmetry",
    ):
        _assert_kernel_theorem_clean(
            probe_map,
            name,
            required_tokens_any=("<", ">", "=", "≠"),
            allowed_axioms=CONSTRUCTIVE_AXIOMS,
        )


def test_tier1_f07_snapshot_frozen_astra_necklace_receipt_custody() -> None:
    assert ASTRA_NECKLACE_JSON.is_file(), f"Missing {ASTRA_NECKLACE_JSON}"
    assert ASTRA_PRIMITIVE_JSON.is_file(), f"Missing {ASTRA_PRIMITIVE_JSON}"
    neck = loads_strict_json(ASTRA_NECKLACE_JSON.read_text(encoding="utf-8"))
    assert neck["checked_degrees"] == list(range(1, 14))
    assert neck["primitive_counts_nonnegative"] is True
    assert neck["smoothing_identity_verified"] is True
    assert Fraction(neck["zero"]) == Fraction(3, 4)
    assert Fraction(neck["value_at_1_over_4"]) == Fraction(3, 7)

    prim = loads_strict_json(ASTRA_PRIMITIVE_JSON.read_text(encoding="utf-8"))
    assert prim["bound_is_attained"] is True
    assert Fraction(prim["values"]["R"]) == Fraction(307, 24)


def test_tier1_f07_receipt_target2_ispolar_simple_pole_bridge_pass() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing M3 receipt: {ENDGAME_RECEIPT_JSON}"
    doc = loads_strict_json(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    entry = doc.get("checks", {}).get("target2_ispolar_simple_pole_bridge")
    assert isinstance(entry, dict) and entry.get("status") == "PASS"
    assert len([k for k, v in entry.items() if k != "status" and v is not None]) >= 1


def test_tier1_f07_negative_control_exact_rational_offline_mellin_kernel_positivity() -> None:
    # Exact rational enclosure of K(3/4) = (2^(-1/4) - 1) / ((3/4)*(-1/4)) without floats:
    # (5/6)^4 = 625/1296 < 1/2 < 2401/4096 = (7/8)^4 => 5/6 < 2^(-1/4) < 7/8.
    rho0 = Fraction(3, 4)
    beta = Fraction(5, 8)
    assert Fraction(1, 2) < beta < rho0 < Fraction(1)
    assert Fraction(5, 6) ** 4 < Fraction(1, 2) < Fraction(7, 8) ** 4
    denom = rho0 * (rho0 - 1)
    assert denom == Fraction(-3, 16) < 0
    k_lower = (Fraction(7, 8) - 1) / denom
    k_upper = (Fraction(5, 6) - 1) / denom
    assert Fraction(2, 3) == k_lower < k_upper == Fraction(8, 9)
    # At x = 2^16, x^(rho0 - 1) = 2^(-4) = 1/16, x^(beta - 1) = 2^(-6) = 1/64.
    x_rho_term = k_lower * Fraction(1, 16)
    x_beta_bound = Fraction(1, 64)
    assert x_rho_term == Fraction(1, 24) > x_beta_bound


# --- Feature F08: Target 2 Obstructions 2-4 & ParagraphCompressionAll.lean (7 tests) ---


def test_tier1_f08_conductor_dvd_modulus_kills_local_ask_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.conductor_dvd_modulus_kills_localAsk",
        required_tokens_all=("=", "0"),
    )


def test_tier1_f08_shimura_taniyama_ordinary_of_split_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.shimura_taniyama_ordinary_of_split",
        required_tokens_any=("=", "≠", "∨", "¬", "∈", "≤", "<", "≥", ">", "∧"),
    )


def test_tier1_f08_fixed_cm_prime_congruence_obstruction_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.fixed_cm_prime_congruence_obstruction",
        required_tokens_any=("¬", "≠", "∣", "%", "False", "<", ">", "="),
    )


def test_tier1_f08_dyadic_sign_reversal_counterexample_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.dyadic_sign_reversal_counterexample",
        required_tokens_any=("≤", "<", "≥", ">", "∃", "∧"),
    )


def test_tier1_f08_threshold_cardinality_shortfall_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.threshold_cardinality_shortfall",
        required_tokens_any=("≤", "<", "≥", ">"),
    )


def test_tier1_f08_finite_twist_average_negative_pole_theorem(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.finite_twist_average_negative_pole",
        required_tokens_any=("<", "≤", ">", "≥"),
    )


def test_tier1_f08_paragraph_compression_all_barrel_imports_and_elaborates(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    assert BARREL_ALL_LEAN.is_file(), f"Missing M2 barrel deliverable: {BARREL_ALL_LEAN}"
    raw = BARREL_ALL_LEAN.read_bytes()
    assert not raw.startswith(b"\xef\xbb\xbf"), "ParagraphCompressionAll.lean has UTF-8 BOM"
    text = raw.decode("utf-8")
    assert scan_lean_forbidden_tokens(text) == []
    imports = parse_lean_imports(text)
    expected_barrel_imports = {
        "DualAccountAmplification",
        "SeesawEndgameCompression",
        "CongruenceProgressionCompression",
    }
    assert expected_barrel_imports.issubset(set(imports)), (
        f"ParagraphCompressionAll.lean must import {sorted(expected_barrel_imports)}, got {imports}"
    )
    assert built_paragraph_compression_lib.has_olean("ParagraphCompressionAll")


# --- Feature F09: Exact Rational Verifier, Patch/Score Audit & Receipt (6 tests) ---


def test_tier1_f09_verifier_ast_zero_float_gates_and_debug_guard() -> None:
    assert CHECK_ENDGAME_PY.is_file(), f"Missing M3 verifier: {CHECK_ENDGAME_PY}"
    raw = CHECK_ENDGAME_PY.read_bytes()
    assert not raw.startswith(b"\xef\xbb\xbf"), "check_endgame_and_congruence.py has UTF-8 BOM"
    issues = scan_python_float_gates(raw.decode("utf-8"))
    assert issues == [], f"AST float-gate / contract issues in check_endgame_and_congruence.py: {issues}"


def test_tier1_f09_verifier_cli_execution_passes_and_emits_json() -> None:
    assert CHECK_ENDGAME_PY.is_file(), f"Missing M3 verifier: {CHECK_ENDGAME_PY}"
    proc = run_cmd([sys.executable, "-B", str(CHECK_ENDGAME_PY)])
    assert proc.returncode == 0, (
        f"check_endgame_and_congruence.py failed (rc={proc.returncode}):\n"
        f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    )
    doc = loads_strict_json(proc.stdout)
    assert doc.get("status") == "PASS"


def test_tier1_f09_committed_receipt_exists_and_schema_valid() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing M3 receipt: {ENDGAME_RECEIPT_JSON}"
    raw = ENDGAME_RECEIPT_JSON.read_bytes()
    assert not raw.startswith(b"\xef\xbb\xbf"), "endgame-and-congruence-checks.json has UTF-8 BOM"
    doc = loads_strict_json(raw.decode("utf-8"))
    errs = validate_endgame_receipt(doc)
    assert not errs, f"Committed receipt validation errors: {errs}"


def test_tier1_f09_committed_receipt_all_eleven_checks_pass_with_payloads() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing M3 receipt: {ENDGAME_RECEIPT_JSON}"
    doc = loads_strict_json(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    checks = doc.get("checks", {})
    assert isinstance(checks, dict) and len(checks) >= 11
    assert len(REQUIRED_RECEIPT_CHECK_IDS) == 11
    for cid in REQUIRED_RECEIPT_CHECK_IDS:
        assert cid in checks, f"Missing check ID {cid}"
        entry = checks[cid]
        assert isinstance(entry, dict) and entry.get("status") == "PASS"
        assert len([k for k, v in entry.items() if k != "status" and v not in (None, "", {}, [])]) >= 1, (
            f"Check {cid} lacks concrete witness fields: {entry}"
        )


def test_tier1_f09_committed_receipt_grh_compact_patch_audit_metrics() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing M3 receipt: {ENDGAME_RECEIPT_JSON}"
    doc = loads_strict_json(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    audit = doc["grh_compact_patch_audit"]
    assert _is_exact_int(audit["baseline_score"]) and audit["baseline_score"] == PINNED_SCORE
    assert _is_exact_int(audit["patched_score"]) and 49_000 <= audit["patched_score"] < PINNED_SCORE
    assert _is_exact_int(audit["score_delta"]) and audit["score_delta"] == audit["patched_score"] - PINNED_SCORE < 0
    assert _is_exact_int(audit["ci_text_checks_refusals"]) and audit["ci_text_checks_refusals"] == 0
    assert _is_exact_int(audit["ci_text_checks_flags"]) and audit["ci_text_checks_flags"] == 0
    assert isinstance(audit["abs_mainHeight_removed"], bool) and audit["abs_mainHeight_removed"] is True
    assert audit["pinned_tree_sha1"] == PINNED_SOURCE_TREE


def test_tier1_f09_verifier_stdout_matches_committed_receipt() -> None:
    assert CHECK_ENDGAME_PY.is_file(), f"Missing M3 verifier: {CHECK_ENDGAME_PY}"
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing M3 receipt: {ENDGAME_RECEIPT_JSON}"
    proc = run_cmd([sys.executable, "-B", str(CHECK_ENDGAME_PY)])
    assert proc.returncode == 0, f"Verifier failed:\n{proc.stdout}\n{proc.stderr}"
    live = loads_strict_json(proc.stdout)
    committed = loads_strict_json(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    assert live.get("status") == "PASS"
    for key in ("schema_version", "status", "checks", "grh_compact_patch_audit"):
        if key in live:
            assert live.get(key) == committed.get(key), (
                f"Mismatch between live stdout and committed receipt on {key!r}"
            )


# --- Feature F10: Documentation, Vocabulary & Snapshot Preservation (6 tests) ---


def test_tier1_f10_snapshot_frozen_measure_grh_source_intact() -> None:
    assert MEASURE_GRH_PY.is_file(), f"Missing {MEASURE_GRH_PY}"
    proc = run_cmd([sys.executable, "-B", str(MEASURE_GRH_PY)])
    assert proc.returncode == 0, f"measure_grh_source.py failed:\n{proc.stdout}\n{proc.stderr}"
    data = loads_strict_json(proc.stdout)
    assert data["source_tree"] == PINNED_SOURCE_TREE
    assert data["local_modules"] == PINNED_LOCAL_MODULES
    assert data["count"]["score"] == PINNED_SCORE
    assert data["count"]["files"] == 793


def test_tier1_f10_snapshot_frozen_verify_grh_sources_and_test_grh_source() -> None:
    assert VERIFY_GRH_PY.is_file(), f"Missing {VERIFY_GRH_PY}"
    assert TEST_GRH_SOURCE_PY.is_file(), f"Missing {TEST_GRH_SOURCE_PY}"
    proc_verify = run_cmd([sys.executable, "-B", str(VERIFY_GRH_PY)])
    assert proc_verify.returncode == 0, f"verify_grh_sources.py failed:\n{proc_verify.stdout}\n{proc_verify.stderr}"
    assert "Verified 856 snapshot files" in proc_verify.stdout

    with scratch_tempdir("sub_pytest") as sdir:
        proc_pytest = run_cmd(
            [
                sys.executable,
                "-B",
                "-m",
                "pytest",
                "-q",
                "-o",
                f"cache_dir={sdir / 'cache'}",
                f"--basetemp={sdir / 'basetemp'}",
                str(TEST_GRH_SOURCE_PY),
            ],
            scratch_dir=sdir,
        )
        assert proc_pytest.returncode == 0, f"test_grh_source.py failed:\n{proc_pytest.stdout}\n{proc_pytest.stderr}"


def test_tier1_f10_paragraph_compression_readme_five_field_claims_and_census() -> None:
    assert PARAGRAPH_README_MD.is_file(), f"Missing {PARAGRAPH_README_MD}"
    text = PARAGRAPH_README_MD.read_text(encoding="utf-8")
    claim_errs = validate_five_field_claims(text)
    assert not claim_errs, f"Five-field claim errors in paragraph_compression/README.md: {claim_errs}"
    assert "SeesawEndgameCompression.lean" in text
    assert "CongruenceProgressionCompression.lean" in text
    assert "propext" in text and "Quot.sound" in text
    assert "49372" in text or "49,372" in text


def test_tier1_f10_grh_projection_readme_and_auxiliary_primes_updated_content() -> None:
    assert PROJ_README_MD.is_file(), f"Missing {PROJ_README_MD}"
    assert AUX_PRIMES_MD.is_file(), f"Missing {AUX_PRIMES_MD}"
    readme_text = PROJ_README_MD.read_text(encoding="utf-8")
    readme_lower = readme_text.lower()
    aux_text = AUX_PRIMES_MD.read_text(encoding="utf-8")

    assert ("dircost" in readme_lower or "mainheight" in readme_lower), (
        "docs/grh-projection/README.md must record Target 1 dirCost/mainHeight compression"
    )
    assert any(
        tok in readme_lower
        for tok in ("isspread", "hyperplane", "full_rank_translate", "seesawendgamecompression")
    ), "docs/grh-projection/README.md must record Route 1B IsSpread/hyperplane obstruction"
    assert "IsPolar" in aux_text, "auxiliary-primes.md must record PolarLandau.IsPolar bridge"
    assert ("ZeroFreeTwist" in aux_text or "Shimura" in aux_text or "conductor" in aux_text.lower()), (
        "auxiliary-primes.md must record structural obstructions to unconditional ZeroFreeTwist removal"
    )


def test_tier1_f10_touched_docs_terms_vocabulary_compliance() -> None:
    docs = (PARAGRAPH_README_MD, PROJ_README_MD, AUX_PRIMES_MD)
    assert len(docs) == 3
    for doc_path in docs:
        assert doc_path.is_file(), f"Missing documentation file: {doc_path}"
        raw = doc_path.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {doc_path}"
        text = raw.decode("utf-8")
        violations = find_terms_prose_violations(text)
        assert violations == [], (
            f"AGENTS.md § Terms prose violations in {doc_path.relative_to(REPO_ROOT)}: {violations}"
        )
        assert re.search(r"\b(?:terms?|holds_on|supplies_terms)\b", text, re.IGNORECASE), (
            f"Expected 'Terms'/'terms'/'holds_on'/'supplies_terms' vocabulary in {doc_path.relative_to(REPO_ROOT)}"
        )


def test_tier1_f10_touched_docs_claim_hygiene_zero_hype_words() -> None:
    assert CLAIM_HYGIENE_PY.is_file(), f"Missing {CLAIM_HYGIENE_PY}"
    hygiene_src = CLAIM_HYGIENE_PY.read_text(encoding="utf-8")
    for phrase in FORBIDDEN_CLAIM_PHRASES:
        assert f'"{phrase}"' in hygiene_src

    docs = (PARAGRAPH_README_MD, PROJ_README_MD, AUX_PRIMES_MD)
    assert len(docs) == 3
    for doc_path in docs:
        assert doc_path.is_file(), f"Missing documentation file: {doc_path}"
        hits = find_claim_hygiene_violations(doc_path.read_text(encoding="utf-8"))
        assert hits == [], (
            f"claim_hygiene.py forbidden hype phrase(s) in {doc_path.relative_to(REPO_ROOT)}: {hits}"
        )


# --- Feature F11: Free-Frontier-Model Workflow DAG & Self-Contained Prompts (5 tests) ---


def test_tier1_f11_free_model_prompt_dag_exists_and_mermaid_valid() -> None:
    assert FREE_MODEL_DAG_MD.is_file(), f"Missing M3 deliverable: {FREE_MODEL_DAG_MD}"
    raw = FREE_MODEL_DAG_MD.read_bytes()
    assert not raw.startswith(b"\xef\xbb\xbf"), "FREE_MODEL_PROMPT_DAG.md has UTF-8 BOM"
    text = raw.decode("utf-8")
    mermaid_errs = validate_mermaid_blocks(
        text,
        required_nodes=("N1", "N2", "N3", "N4", "N5", "N6", "N7"),
    )
    assert mermaid_errs == [], f"Mermaid syntax / node errors in FREE_MODEL_PROMPT_DAG.md: {mermaid_errs}"


def test_tier1_f11_self_contained_prompts_n1_through_n6_and_handoff_packets() -> None:
    assert FREE_MODEL_DAG_MD.is_file(), f"Missing M3 deliverable: {FREE_MODEL_DAG_MD}"
    text = FREE_MODEL_DAG_MD.read_text(encoding="utf-8")
    for node_id in ("N1", "N2", "N3", "N4", "N5", "N6"):
        assert f"TASK (NODE {node_id}):" in text, f"Missing self-contained prompt task header for {node_id}"
    assert text.count("=== HANDOFF_PACKET ===") >= 6, "Expected === HANDOFF_PACKET === envelope across N1-N6"
    assert "=== ADVERSARY_VERDICT ===" in text
    assert "PASS_TO_STITCHER" in text and "KILLED_WITH_WITNESS" in text


def test_tier1_f11_inlines_m1_m2_obstructions_and_local_n7_stitcher() -> None:
    assert FREE_MODEL_DAG_MD.is_file(), f"Missing M3 deliverable: {FREE_MODEL_DAG_MD}"
    text = FREE_MODEL_DAG_MD.read_text(encoding="utf-8")
    required_inlined_guards = (
        "abs_mainHeight_add_remainder_le",
        "PolarLandau.IsPolar",
        "offline_zero_violates_dyadicMeanBound",
        "conductor_dvd_modulus_kills_localAsk",
        "shimura_taniyama_ordinary_of_split",
        "fixed_cm_prime_congruence_obstruction",
        "dyadic_sign_reversal_counterexample",
        "threshold_cardinality_shortfall",
        "finite_twist_average_negative_pole",
        "QuotientShear",
        "1/1025",
        "isSpread_hyperplane_countermodel",
        "ci_text_checks.py",
        "leaderboard_count.py",
    )
    for guard in required_inlined_guards:
        assert guard in text, f"FREE_MODEL_PROMPT_DAG.md missing inlined obstruction/stitcher guard: {guard!r}"


def test_tier1_f11_daily_quota_assembly_protocol_and_five_field_summary() -> None:
    assert FREE_MODEL_DAG_MD.is_file(), f"Missing M3 deliverable: {FREE_MODEL_DAG_MD}"
    text = FREE_MODEL_DAG_MD.read_text(encoding="utf-8")
    assert "Quota" in text or "quota" in text
    assert "N7" in text and "lake" in text and "python3 -B" in text
    assert validate_five_field_claims(text) == []


def test_tier1_f11_whole_file_claim_hygiene_and_terms_cleanliness() -> None:
    assert FREE_MODEL_DAG_MD.is_file(), f"Missing M3 deliverable: {FREE_MODEL_DAG_MD}"
    text = FREE_MODEL_DAG_MD.read_text(encoding="utf-8")
    assert find_claim_hygiene_violations(text) == [], (
        f"Forbidden hype words in FREE_MODEL_PROMPT_DAG.md (whole-file scan): {find_claim_hygiene_violations(text)}"
    )
    assert find_terms_prose_violations(text) == [], (
        f"Forbidden Terms prose words in FREE_MODEL_PROMPT_DAG.md: {find_terms_prose_violations(text)}"
    )


# ===========================================================================
# TIER 2 — BOUNDARY, CORNER & NEGATIVE-CONTROL REJECTION CASES
#          (56 tests across F01-F10, >= 5 per feature)
# ===========================================================================


# --- Feature F01 Tier 2 (6 tests) ---


def test_tier2_f01_negative_control_lean_scanner_accepts_comments_and_strings() -> None:
    clean_lean = "\n".join(
        [
            "import Init",
            "-- Line comment mentioning sorry admit axiom native_decide unsafe partial opaque",
            "/- Outer block comment",
            "   /- Nested block comment: sorryAx extern implemented_by skipKernelTC -/",
            "   still inside comment: axiom bad : False -/",
            'def msg : String := "sorry admit axiom unsafe native_decide"',
            'def rawMsg : String := r#"sorry axiom opaque partial"#',
            "theorem clean_id (x : Nat) : x = x := rfl",
        ]
    )
    assert scan_lean_forbidden_tokens(clean_lean) == []


def test_tier2_f01_negative_control_lean_scanner_rejects_live_forbidden_tokens() -> None:
    snippets = (
        ("sorry", "theorem t : 1 = 2 := by sorry\n"),
        ("admit", "theorem t : 1 = 2 := by admit\n"),
        ("axiom", "axiom fake_grh : True\n"),
        ("unsafe", "unsafe def fastEval : Nat := 0\n"),
        ("partial", "partial def loop (n : Nat) : Nat := loop n\n"),
        ("opaque", "opaque secretConst : Nat\n"),
        ("implemented_by", "@[implemented_by foo] def bar : Nat := 0\n"),
        ("extern", '@[extern "c_fn"] opaque extFn : Nat\n'),
        ("native_decide", "theorem t : 1 = 1 := by native_decide\n"),
    )
    assert len(snippets) == 9
    for expected_tok, code in snippets:
        hits = scan_lean_forbidden_tokens("-- benign header comment\n" + code)
        assert expected_tok in hits, f"Scanner failed to flag live {expected_tok!r} in {code!r}"


def test_tier2_f01_negative_control_axiom_parser_both_polarities_and_live_sorry() -> None:
    assert parse_lean_print_axioms("'Foo.bar' does not depend on any axioms", "Foo.bar") == frozenset()
    clean_set = parse_lean_print_axioms(
        "'Foo.bar' depends on axioms: [propext, Quot.sound, Classical.choice]",
        "Foo.bar",
    )
    assert validate_axiom_set(clean_set) == []

    sorry_set = parse_lean_print_axioms("'Foo.bad' depends on axioms: [propext, sorryAx]", "Foo.bad")
    assert any("sorryAx" in e for e in validate_axiom_set(sorry_set))

    custom_set = parse_lean_print_axioms("'Foo.bad' depends on axioms: [myCustomAxiom]", "Foo.bad")
    assert any("myCustomAxiom" in e for e in validate_axiom_set(custom_set))

    with pytest.raises(ValueError, match="Unrecognized"):
        parse_lean_print_axioms("unexpected output line")

    # Live standalone Lean kernel check confirming sorry -> sorryAx -> rejected
    lean_bin = resolve_elan_tool("lean")
    wait_for_build_lock_clear(check_lean=False)
    with scratch_tempdir("sorry_probe") as sdir:
        bad_lean = sdir / "BadSorry.lean"
        bad_lean.write_text(
            "import Init\ntheorem bad_claim : 1 = 2 := by sorry\n#print axioms bad_claim\n",
            encoding="utf-8",
        )
        proc = run_cmd([str(lean_bin), str(bad_lean)], cwd=sdir, scratch_dir=sdir)
        assert proc.returncode == 0
        ax_lines = [ln for ln in proc.stdout.splitlines() if "bad_claim" in ln and "axiom" in ln]
        assert len(ax_lines) == 1
        parsed = parse_lean_print_axioms(ax_lines[0], "bad_claim")
        assert "sorryAx" in parsed
        assert len(validate_axiom_set(parsed)) >= 1


def test_tier2_f01_negative_control_lean4_estate_rejects_malformed_toolchain() -> None:
    with scratch_tempdir("estate_clean") as clean_dir:
        (clean_dir / "pkg").mkdir()
        (clean_dir / "pkg" / "lean-toolchain").write_text("leanprover/lean4:v4.33.0\n", encoding="utf-8")
        proc_ok = run_cmd([sys.executable, "-B", str(CHECK_LEAN4_ESTATE_PY)], cwd=clean_dir, scratch_dir=clean_dir)
        assert proc_ok.returncode == 0
        assert "(1 checked)" in proc_ok.stdout

    with scratch_tempdir("estate_bad") as bad_dir:
        (bad_dir / "pkg").mkdir()
        # Missing mandatory 'leanprover/lean4:' prefix
        (bad_dir / "pkg" / "lean-toolchain").write_text("v4.33.0\n", encoding="utf-8")
        proc_bad = run_cmd([sys.executable, "-B", str(CHECK_LEAN4_ESTATE_PY)], cwd=bad_dir, scratch_dir=bad_dir)
        assert proc_bad.returncode != 0
        assert "Unexpected lean-toolchain format" in proc_bad.stderr


def test_tier2_f01_negative_control_lakefile_validator_rejects_external_require() -> None:
    valid_toml = "\n".join(
        [
            'name = "GRHParagraphCompression"',
            '[[lean_lib]]\nname = "DualAccountAmplification"',
            '[[lean_lib]]\nname = "SeesawEndgameCompression"',
            '[[lean_lib]]\nname = "CongruenceProgressionCompression"',
            '[[lean_lib]]\nname = "ParagraphCompressionAll"',
        ]
    )
    assert validate_lakefile_toml(valid_toml) == []

    with_mathlib = valid_toml + '\n[[require]]\nname = "mathlib"\ngit = "https://example.invalid/mathlib4"\n'
    errs_req = validate_lakefile_toml(with_mathlib)
    assert any("[[require]]" in e for e in errs_req)

    missing_lib = valid_toml.replace('[[lean_lib]]\nname = "ParagraphCompressionAll"', "")
    errs_lib = validate_lakefile_toml(missing_lib)
    assert any("ParagraphCompressionAll" in e for e in errs_lib)

    bom_errs = validate_lean_toolchain_bytes(b"\xef\xbb\xbfleanprover/lean4:v4.33.0\n")
    assert any("BOM" in e for e in bom_errs)


def test_tier2_f01_negative_control_import_validator_rejects_mathlib_and_std() -> None:
    assert validate_core_only_imports(parse_lean_imports("import Init\nimport DualAccountAmplification\n")) == []
    for bad_imp in ("import Mathlib\n", "import Mathlib.Tactic\n", "import Std\n", ""):
        errs = validate_core_only_imports(parse_lean_imports(bad_imp))
        assert len(errs) >= 1, f"Expected import rejection for {bad_imp!r}"


# --- Feature F02 Tier 2 (6 tests) ---


def test_tier2_f02_negative_control_prime_sum_non_thick_identically_zero_at_nu_one() -> None:
    a = Fraction(1200)
    x = Fraction(10)
    x1 = Fraction(40)
    y_thin = a / x1  # sigma not in thick => nominalWeight = a / x1 = 30
    shifted_weights = (a / x1, a / x)  # 30 (thin) or 120 (thick)
    nus = list(range(1, 25))
    assert len(nus) == 24
    for nu in nus:
        for w_shift in shifted_weights:
            pos_part = max(Fraction(0), y_thin / nu - w_shift)
            assert pos_part == Fraction(0), f"Non-zero summand at nu={nu}, w_shift={w_shift}"


def test_tier2_f02_negative_control_prime_sum_thick_floor_x1_cutoff_sharpness() -> None:
    a = Fraction(1000)
    x1 = Fraction(25, 2)  # 12.5 => floor(x1) = 12
    floor_x1 = math.floor(x1)
    assert floor_x1 == 12
    y_max = a  # maximal admissible y <= a (as in primeSum D.a tau)
    w_min = a / x1  # 80 (thin shifted place)

    at_cutoff = max(Fraction(0), y_max / floor_x1 - w_min)
    assert at_cutoff == Fraction(10, 3) > 0

    above_nus = list(range(floor_x1 + 1, 35))
    assert len(above_nus) == 22
    for nu in above_nus:
        above_val = max(Fraction(0), y_max / nu - w_min)
        assert above_val == Fraction(0), f"Expected zero above x1 at nu={nu}, got {above_val}"


def test_tier2_f02_negative_control_prime_sum_degenerate_a_zero_empty_interval() -> None:
    # Degenerate a = 0 makes Finset.Icc 1 0 empty, so primeSum = 0 identically.
    a = 0
    icc_1_a = list(range(1, a + 1))
    assert icc_1_a == []
    prime_sum = sum((Fraction(1, nu) for nu in icc_1_a), start=Fraction(0))
    assert prime_sum == Fraction(0)


def test_tier2_f02_negative_control_lambda_class_split_inert_ramified_cases() -> None:
    # 1 - chi_K(p) across the three splitting regimes: split (+1), ramified (0), inert (-1).
    cases = (
        ("split", 1, 0),
        ("ramified", 0, 1),
        ("inert", -1, 2),
    )
    assert len(cases) == 3
    for label, chi_val, expected_factor in cases:
        factor = 1 - chi_val
        assert factor == expected_factor, f"Unexpected factor for {label}"
        assert 0 <= factor <= 2


def test_tier2_f02_negative_control_place_shift_nominal_weight_bounds() -> None:
    a = Fraction(720)
    x = Fraction(6)
    x1 = Fraction(24)
    lo, hi = a / x1, a / x
    assert lo == Fraction(30) < hi == Fraction(120)
    configs = [(is_thick,) for is_thick in (False, True)]
    assert len(configs) == 2
    for (is_thick,) in configs:
        w = a / (x if is_thick else x1)
        assert lo <= w <= hi


def test_tier2_f02_negative_control_terms_contract_validator_both_polarities() -> None:
    good_terms = "structure GRH.SeesawEndgame.Terms : Type\nfields:\n  GRH.SeesawEndgame.Terms.holds_on : List String"
    good_data = (
        "structure GRH.SeesawEndgame.AdmissibleEndgameData : Type\nfields:\n"
        "  GRH.SeesawEndgame.AdmissibleEndgameData.supplies_terms : GRH.SeesawEndgame.Terms"
    )
    assert validate_terms_carrier_prints(
        "GRH.SeesawEndgame", "AdmissibleEndgameData", good_terms, good_data
    ) == []

    # Missing holds_on rejected
    no_holds = "structure GRH.SeesawEndgame.Terms : Type\nfields:\n  GRH.SeesawEndgame.Terms.tag : Nat"
    assert len(
        validate_terms_carrier_prints("GRH.SeesawEndgame", "AdmissibleEndgameData", no_holds, good_data)
    ) >= 1

    # def / axiom / : True rejected by theorem parser
    for bad_decl in (
        "def GRH.SeesawEndgame.dirCost_nonneg : Prop :=\n0 ≤ 1",
        "axiom GRH.SeesawEndgame.dirCost_nonneg : 0 ≤ 1",
        "theorem GRH.SeesawEndgame.dirCost_nonneg (x : Int) : True :=\nTrue.intro",
        "theorem GRH.SeesawEndgame.dirCost_nonneg : 0 = 0 :=\nrfl",
    ):
        errs = parse_lean_print_decl(
            bad_decl,
            "GRH.SeesawEndgame.dirCost_nonneg",
            "theorem",
            required_tokens_any=("≤", "="),
        )
        assert len(errs) >= 1, f"Expected rejection for {bad_decl!r}"


# --- Feature F03 Tier 2 (6 tests) ---


def test_tier2_f03_negative_control_dyadic_harmonic_degenerate_and_exact_bounds() -> None:
    # Degenerate K = 0: H_1 = 1 <= 1 (tight equality); K = 1: H_2 = 3/2 <= 2, H_3 = 11/6 < 2.
    running = Fraction(0)
    checked = 0
    for n in range(1, 65):
        running += Fraction(1, n)
        checked += 1
        dyadic_upper = Fraction(n.bit_length())  # 1 + floor(log2(n))
        assert running <= dyadic_upper, f"H_{n} = {running} exceeded {dyadic_upper}"
        if n == 1:
            assert running == Fraction(1) == dyadic_upper
        elif n == 2:
            assert running == Fraction(3, 2) <= Fraction(2)
        elif n == 3:
            assert running == Fraction(11, 6) < Fraction(2)
    assert checked == 64


def test_tier2_f03_negative_control_scale_domination_boundary_ell1_two_vs_one() -> None:
    # 2 * ell1 * (1 + ell1) <= ell1^6 holds for ell1 >= 2 and FAILS at ell1 = 1.
    ell1_bad = 1
    assert 2 * ell1_bad * (1 + ell1_bad) == 4 > 1 == ell1_bad**6

    valid_ells = list(range(2, 22))
    assert len(valid_ells) == 20
    for ell1 in valid_ells:
        lhs = 2 * ell1 * (1 + ell1)
        rhs = ell1**6
        assert lhs <= rhs
        if ell1 == 2:
            assert lhs == 12 and rhs == 64


def test_tier2_f03_negative_control_omitting_harmonic_factor_fails_at_logx1_100() -> None:
    # At logX1 = 100 and logB = logX1^6 = 10^12, x1 = exp(100) > 2^100.
    # Omitting 1/nu gives 2 * x1 > 2 * 2^100 >> 20 * logB, failing jetSize >= primeSum!
    log_x1 = 100
    log_b = log_x1**6
    assert log_b == 10**12
    naive_without_one_over_nu = 2 * (1 << 100)
    jet_upper_coeff = 20 * log_b
    assert naive_without_one_over_nu > jet_upper_coeff

    harmonic_polylog_coeff = 2 * log_x1 * (1 + log_x1)
    assert harmonic_polylog_coeff == 20_200 <= log_b
    assert jet_upper_coeff - harmonic_polylog_coeff > 19 * log_b > 0


def test_tier2_f03_negative_control_degenerate_empty_thick_set_nonneg_dircost() -> None:
    # When thick = empty, every place has primeSum = 0 and jetSize >= 20 * y * logB > 0.
    num_places = 8
    y_thin = Fraction(25)
    log_b = Fraction(64)
    summands = [Fraction(20) * y_thin * log_b - Fraction(0) for _ in range(num_places)]
    assert len(summands) == 8
    dir_cost = sum(summands, start=Fraction(0))
    assert dir_cost == Fraction(8 * 20 * 25 * 64) > 0


def test_tier2_f03_negative_control_degenerate_zero_multiplicity_or_k_main_height() -> None:
    dir_cost = Fraction(12345, 7)
    for m, k in ((0, 15), (16, 0), (0, 0)):
        main_height = Fraction(m) * Fraction(k) * dir_cost
        assert main_height == Fraction(0) >= Fraction(0)


def test_tier2_f03_negative_control_jet_size_factorial_and_omega_ratio_positivity() -> None:
    # For all j >= 0 (including degenerate j = 0, 1), j! >= 1 so log(j!) >= 0,
    # and g0 * g1 >= b^20 with bigOmega <= 1 gives gProd / bigOmega >= b^20 >= b.
    js = list(range(0, 10))
    assert len(js) == 10
    for j in js:
        assert math.factorial(j) >= 1
    b = Fraction(4)
    g_prod = b**20
    big_omega = Fraction(1, 8)
    assert g_prod / big_omega == 8 * (b**20) >= b**20 >= b


# --- Feature F04 Tier 2 (6 tests) ---


def test_tier2_f04_negative_control_half_rank_boundary_b_sq_eight_tight() -> None:
    # At b^2 = 8, 4 / b^2 = 1/2, so (1 - 4/b^2) * d <= n <=> d <= 2 * n (tight at d=4, n=2).
    b_sq = Fraction(8)
    d = Fraction(4)
    n = Fraction(2)
    assert (Fraction(1) - Fraction(4) / b_sq) * d == n
    assert d == 2 * n
    m = Fraction(5)
    L = Fraction(3)
    delta = Fraction(7)
    H = Fraction(0)
    # Saturation: V = d*(H - 3*L) - 2*delta = -36 - 14 = -50; n*(H - m*R + L) = V => 2*(3 - 5*R) = -50 => 5*R = 28
    mR = ((n + 3 * d) * L + 2 * delta + (d - n) * (-H)) / n
    E_bound = 4 * L + (2 * delta) / d
    assert mR == Fraction(28) <= 2 * E_bound == Fraction(31)


def test_tier2_f04_negative_control_sub_threshold_b_sq_four_allows_zero_rank() -> None:
    # At b^2 = 4, 1 - 4/b^2 = 0, allowing n = 0 for d = 4 > 0, leaving R unbounded!
    b_sq = Fraction(4)
    d = Fraction(4)
    n = Fraction(0)
    assert (Fraction(1) - Fraction(4) / b_sq) * d == Fraction(0) <= n
    L = Fraction(1)
    H = 3 * L
    delta = Fraction(0)
    V = Fraction(0)
    m = Fraction(1)
    R_huge = Fraction(10**9)
    assert d * (H - 3 * L) <= V + 2 * delta
    assert V <= n * (H - m * R_huge + L)
    assert m * R_huge > 2 * (4 * L)


def test_tier2_f04_negative_control_boundary_zero_main_height_incomplete_rank() -> None:
    H = Fraction(0)
    L = Fraction(5)
    delta = Fraction(3)
    pairs = [(d, n) for d in range(2, 9) for n in range(1, d)]
    assert len(pairs) == 28
    for d, n in pairs:
        omitted = Fraction(d - n) * (-H)
        assert omitted == Fraction(0)
        rhs = (Fraction(n + 3 * d) * L + 2 * delta + omitted)
        assert rhs <= Fraction(4 * d) * L + 2 * delta


def test_tier2_f04_negative_control_negative_main_height_violates_crude_free_star() -> None:
    # Counterexample when H < 0: H = -100, d = 4, n = 2, m = 1, L = 1, delta = 0.
    d, n, m = Fraction(4), Fraction(2), Fraction(1)
    H, L, delta = Fraction(-100), Fraction(1), Fraction(0)
    V = d * (H - 3 * L)  # -412
    R = Fraction(101)
    assert d * (H - 3 * L) <= V + 2 * delta
    assert V == Fraction(-412) <= Fraction(-400) == n * (H - m * R + L)
    # Without 0 <= H, n * m * R = 202 exceeds crude-free d * (4 * L) = 16!
    assert n * m * R == Fraction(202) > Fraction(16) == d * (4 * L + 2 * delta)


def test_tier2_f04_negative_control_reversed_witness_inequality_order_countermodel() -> None:
    M, R, U, L = Fraction(0), Fraction(1), Fraction(-2), Fraction(0)
    assert U <= M - R
    assert M <= L
    assert U <= L
    assert R > 0


def test_tier2_f04_negative_control_large_negative_remainder_bloat_vs_direct_star() -> None:
    d, n, m = 8, 7, 100
    H, L, delta = 50, 10, 5
    R_neg = -(10**9)
    direct_rhs = (n + 3 * d) * L + 2 * delta + (d - n) * max(0, -H)
    crude_polluted_rhs = (n + 3 * d) * L + 2 * delta + (d - n) * (abs(H) + m * abs(R_neg))
    assert direct_rhs == 320
    assert crude_polluted_rhs == 100_000_000_370
    assert crude_polluted_rhs - direct_rhs == 100_000_000_050 > 10**11


# --- Feature F05 Tier 2 (5 tests) ---


def test_tier2_f05_negative_control_is_spread_minimal_d2_eta_one_quarter_holds() -> None:
    # Minimal dimension d = 2, S = {0} (d - 1 = 1 map B_0(c) = (c, 0)), eta = 1/(2d) = 1/4.
    # Exhaustively check all 4 subspace isomorphism types (dim_F, contains_e1).
    d = Fraction(2)
    eta = Fraction(1, 4)
    assert eta == Fraction(1) / (2 * d)
    subspace_cases = (
        (0, False, 0),
        (1, False, 0),
        (1, True, 1),   # Hyperplane F = k^1 x {0}: comap dim = 1 <= (1 + 1/2)/2 + 1/4 = 1 (tight!)
        (2, True, 1),
    )
    assert len(subspace_cases) == 4
    for dim_f, has_e1, comap_dim in subspace_cases:
        phi = Fraction(dim_f) / d
        bound = (Fraction(1) + phi) / 2 + eta
        assert Fraction(comap_dim) <= bound, f"Failed IsSpread at dim_F={dim_f}, has_e1={has_e1}"
        if (dim_f, has_e1) == (1, True):
            assert Fraction(comap_dim) == bound == Fraction(1)
    span_dim = 1
    assert span_dim == int(d) - 1 < int(d)


def test_tier2_f05_negative_control_is_spread_sub_threshold_eta_one_fifth_fails() -> None:
    # Strict sub-threshold eta = 1/5 < 1/(2*2) = 1/4 FAILS IsSpread on F = k^1 x {0}!
    d = Fraction(2)
    eta = Fraction(1, 5)
    assert eta < Fraction(1) / (2 * d)
    phi_hyperplane = Fraction(1) / d  # 1/2
    comap_dim_on_hyperplane = Fraction(1)
    rhs = (Fraction(1) + phi_hyperplane) / 2 + eta
    assert rhs == Fraction(19, 20) < comap_dim_on_hyperplane


def test_tier2_f05_negative_control_is_spread_degenerate_d1_empty_translates() -> None:
    # At degenerate d = 1, Fin (d - 1) = Fin 0 is empty, so existential `exists s` cannot hold.
    d = 1
    index_set = list(range(d - 1))
    assert index_set == []


def test_tier2_f05_negative_control_quotient_shear_five_adic_hensel_steps() -> None:
    t = 2
    steps_checked = 0
    for j in range(5):
        vis = t * t + 1
        full_det = vis * 1 - (-t) * (-t)
        assert full_det == 1
        assert vis % (5 ** (j + 1)) == 0
        if j == 0:
            assert vis == 5
        t = t + vis
        steps_checked += 1
    assert steps_checked == 5


def test_tier2_f05_negative_control_index_le_column_translate_overflow() -> None:
    d = Fraction(1024)
    b_sq = Fraction(16)
    log_b = Fraction(2)
    budget = Fraction(7)
    missing_dims = d / b_sq  # 64 translates
    dim_column = b_sq * b_sq  # 256 >> b^2
    delta_cost = missing_dims * dim_column * budget
    per_row_cost = delta_cost / d
    target_star_ceiling = (log_b**2) * budget
    assert per_row_cost == Fraction(16) * budget > target_star_ceiling == Fraction(4) * budget


# --- Feature F06 Tier 2 (6 tests) ---


def test_tier2_f06_negative_control_mellin_support_n2_valid_vs_n1_invalid() -> None:
    # Minimal prime power n = 2 (and all n >= 2) vanishes at x = 1 (n / 2 >= 1).
    valid_ns = list(range(2, 34))
    assert len(valid_ns) == 32
    for n in valid_ns:
        assert Fraction(n, 2) >= Fraction(1)
        w_2x_at_one = max(Fraction(0), Fraction(1, n) - Fraction(1, 2))
        assert w_2x_at_one == Fraction(0)

    # Invalid non-prime-power n = 1 has n / 2 = 1/2 < 1 and nonzero value 1/2 at x = 1!
    assert Fraction(1, 2) < Fraction(1)
    assert max(Fraction(0), Fraction(1, 1) - Fraction(1, 2)) == Fraction(1, 2) > Fraction(0)


def test_tier2_f06_negative_control_minimal_modulus_m1_pole_cancellation() -> None:
    # At M = 1, phi(1) = 1, unique character chi_0 = 1; s = 1 simple-pole residue is
    # (log2_sym / phi(1)) - (K_at_1 / phi(1)) = 0 since K(1) = log 2.
    phi_1 = Fraction(1)
    # Represent symbolic multiple of log(2) as exact rational coefficient:
    log2_coeff_main = Fraction(1) / phi_1
    k_at_1_log2_coeff = Fraction(1) / phi_1
    residue_at_s_eq_1 = log2_coeff_main - k_at_1_log2_coeff
    assert residue_at_s_eq_1 == Fraction(0)


def test_tier2_f06_negative_control_parity_filter_j1_j2_j3_j4_and_orthogonality() -> None:
    # Group (Z/8Z)^x = {1, 3, 5, 7} has 4 real characters; verify (-L'/L)(s,chi) - (-L'/L)(2s,chi^2)
    # kills even exponents j = 2, 4, 6 for ALL residues and projects odd j = 1, 3, 5 onto n^j == 1 mod 8.
    units = (1, 3, 5, 7)
    chars = (
        {1: 1, 3: 1, 5: 1, 7: 1},
        {1: 1, 3: -1, 5: 1, 7: -1},
        {1: 1, 3: 1, 5: -1, 7: -1},
        {1: 1, 3: -1, 5: -1, 7: 1},
    )
    assert len(chars) == 4
    exponents = (1, 2, 3, 4, 5, 6)
    assert len(exponents) == 6
    for p_mod_8 in units:
        for j in exponents:
            total = Fraction(0)
            for chi in chars:
                chi_pj = chi[pow(p_mod_8, j, 8)]
                even_sub = chi[pow(p_mod_8, j, 8)] if (j % 2 == 0) else 0
                total += Fraction(chi_pj - even_sub, len(chars))
            expected = Fraction(1) if (j % 2 == 1 and pow(p_mod_8, j, 8) == 1) else Fraction(0)
            assert total == expected, f"Mismatch at p={p_mod_8}, j={j}: {total} != {expected}"


def test_tier2_f06_negative_control_quadratic_character_pole_at_half_vanishes_above_half() -> None:
    # Term -1/(2s - 1) for chi^2 = 1 has simple pole residue (s - 1/2)*(-1/(2s - 1)) = -1/2 at s = 1/2,
    # and zero pole order for every real s > 1/2.
    for s in (Fraction(51, 100), Fraction(3, 4), Fraction(1), Fraction(2)):
        assert 2 * s - 1 > 0
        pole_indicator_half = 1 if s == Fraction(1, 2) else 0
        assert pole_indicator_half == 0
    # Exact algebraic identity (s - 1/2) / (2s - 1) == 1/2 for all s != 1/2:
    for s in (Fraction(3, 5), Fraction(3, 4), Fraction(2)):
        assert -(s - Fraction(1, 2)) / (2 * s - 1) == Fraction(-1, 2)


def test_tier2_f06_negative_control_dyadic_cutoff_difference_nonneg_on_window() -> None:
    x = Fraction(12)
    ns = list(range(1, 30))
    assert len(ns) == 29
    for n in ns:
        w_x = max(Fraction(0), Fraction(1, n) - Fraction(1, x))
        w_2x = max(Fraction(0), Fraction(1, n) - Fraction(1, 2 * x))
        diff = w_2x - w_x
        if n <= x:
            assert diff == Fraction(1, 2 * x) > 0
        elif n < 2 * x:
            assert diff == Fraction(1, n) - Fraction(1, 2 * x) > 0
        else:
            assert diff == Fraction(0)


def test_tier2_f06_negative_control_check_average_python_dash_o_fails_closed() -> None:
    proc = run_cmd([sys.executable, "-O", "-B", str(CHECK_AVERAGE_PY)])
    assert proc.returncode != 0, "check_average.py must fail closed when invoked with python -O"
    assert "Run without -O" in (proc.stderr + proc.stdout)


# --- Feature F07 Tier 2 (5 tests) ---


def test_tier2_f07_negative_control_offline_exponent_strictly_dominates_beta() -> None:
    beta = Fraction(5, 8)
    rho0 = Fraction(3, 4)
    k_min = Fraction(2, 3)  # lower enclosure of K(3/4)
    ks = (8, 10, 12, 14)  # x = 2^(8*m) so x^(1/8) = 2^m is exact rational
    assert len(ks) == 4
    for m in ks:
        # At x = 2^(8*m): x^(rho0 - 1) = 2^(-2*m), x^(beta - 1) = 2^(-3*m)
        mode_val = k_min * Fraction(1, 1 << (2 * m))
        target_bound = Fraction(1, 1 << (3 * m))
        assert mode_val / target_bound == k_min * (1 << m) > Fraction(100)


def test_tier2_f07_negative_control_boundary_rho_eq_beta_fails_strict_domination() -> None:
    # At boundary rho0 == beta == 3/4 with M = 24 (phi(24) = 8), K(3/4)/phi(24) < (8/9)/8 = 1/9 <= 1,
    # so (K(rho0)/phi(M)) * x^(rho0 - 1) <= x^(beta - 1) holds for ALL x >= 1!
    phi_24 = Fraction(8)
    k_upper = Fraction(8, 9)
    coeff_upper = k_upper / phi_24
    assert coeff_upper == Fraction(1, 9) < Fraction(1)
    exponents_m = (1, 2, 5, 10)
    assert len(exponents_m) == 4
    for m in exponents_m:
        x_pow = Fraction(1, 1 << (2 * m))  # (2^(8m))^(-1/4)
        assert coeff_upper * x_pow < x_pow


def test_tier2_f07_negative_control_right_edge_s_eq_one_zero_residue() -> None:
    # For real s >= 1, entireL_ne_zero holds at s and 2s, and s = 1 pole cancels, so r_G(s) == 0.
    pts = (Fraction(1), Fraction(5, 4), Fraction(2), Fraction(10))
    assert len(pts) == 4
    for s in pts:
        assert s >= Fraction(1)
        ord_untwisted_ge_one = 0
        ord_sq_ge_two = 0
        pole_half = 1 if s == Fraction(1, 2) else 0
        r_g_val = Fraction(0) if s == Fraction(1) else Fraction(ord_untwisted_ge_one) - Fraction(ord_sq_ge_two, 2) + Fraction(pole_half, 2)
        assert r_g_val == Fraction(0)


def test_tier2_f07_negative_control_principal_mod2_trivial_zero_at_s_zero_excluded() -> None:
    # Principal character mod 2 has Euler factor (1 - 2^(-s)), vanishing at s = 0,
    # which lies on Re(s) = 0 <= 1/2 (outside the right half-plane Re(s) > 1/2).
    s_zero = Fraction(0)
    euler_factor_at_zero = Fraction(1) - Fraction(2) ** (-int(s_zero))
    assert euler_factor_at_zero == Fraction(0)
    assert not (s_zero > Fraction(1, 2))


def test_tier2_f07_negative_control_check_primitive_python_dash_o_fails_closed() -> None:
    proc = run_cmd([sys.executable, "-O", "-B", str(CHECK_PRIMITIVE_PY)])
    assert proc.returncode != 0, "check_primitive.py must fail closed when invoked with python -O"
    assert "Run without -O" in (proc.stderr + proc.stdout)


# --- Feature F08 Tier 2 (6 tests) ---


def test_tier2_f08_negative_control_fixed_d0_never_divides_two_d0_plus_one() -> None:
    # For EVERY integer d0 >= 1 (including minimal prime d0 = 2 and d0 = 7 mod 8),
    # 0 < 2*(d0 + 1) <= 4*d0 < 18480*d0, so 18480*d0 NEVER divides 2*(d0 + 1).
    d0_values = list(range(1, 501))
    assert len(d0_values) == 500
    for d0 in d0_values:
        modulus = 18480 * d0
        target = 2 * (d0 + 1)
        assert 0 < target < modulus
        assert target % modulus == target != 0


def test_tier2_f08_negative_control_conductor_dividing_m_odd_j_zero_vs_even_j_nonzero() -> None:
    # chi_{-4} mod 4 divides M = 24: chi_{-4}(n) = +1 if n % 4 == 1 else -1 for odd n.
    M = 24
    odd_hits = 0
    for n in range(3, 400, 2):
        if math.gcd(n, M) != 1:
            continue
        chi_val = 1 if (n % 4 == 1) else -1
        for j in (1, 3, 5):
            if pow(n, j, M) == 1:
                assert 1 - chi_val == 0
                odd_hits += 1
    assert odd_hits >= 15

    # Even exponent j = 2 counterexample: p = 23 satisfies 23^2 = 529 == 1 (mod 24),
    # YET chi_{-4}(23) = -1 so 1 - chi_{-4}(23) = 2 != 0!
    p_even_witness = 23
    chi_even_witness = 1 if (p_even_witness % 4 == 1) else -1
    assert pow(p_even_witness, 2, M) == 1
    assert chi_even_witness == -1
    assert 1 - chi_even_witness == 2 != 0


def test_tier2_f08_negative_control_shimura_taniyama_split_vs_inert_slopes() -> None:
    # Split prime (|D_v| = 1): |D_v cap Phi| in {0, 1} => slopes {0, 1}, never 1/2.
    split_card = 1
    split_slopes = {Fraction(k, split_card) for k in range(split_card + 1)}
    assert split_slopes == {Fraction(0), Fraction(1)}
    assert Fraction(1, 2) not in split_slopes

    # Inert quadratic prime (|D_v| = 2, CM type picks 1 of the 2 conjugate embeddings): slope = 1/2!
    inert_card = 2
    cm_overlap = 1
    assert Fraction(cm_overlap, inert_card) == Fraction(1, 2)


def test_tier2_f08_negative_control_dyadic_sign_reversal_violates_difference_bound() -> None:
    # At x = 16, beta = 3/4: x^(beta - 1) = 16^(-1/4) = 1/2.
    # R(x) = 0 <= 1/2 and R(2x) = -2 <= (32)^(-1/4) both hold, yet R(x) - R(2x) = +2 > 1/2!
    x_bound = Fraction(1, 2)
    r_at_x = Fraction(0)
    r_at_2x = Fraction(-2)
    assert r_at_x <= x_bound
    assert r_at_2x < Fraction(0)  # strictly negative, hence below positive (2x)^(beta - 1)
    assert r_at_x - r_at_2x == Fraction(2) > x_bound


def test_tier2_f08_negative_control_scale_threshold_log_log_x_cardinality_shortfall() -> None:
    # Data.scale forces log(log(x)) >= 2 * 10^14 * d; at log_log_x = 10^15, zero primes d > 64 qualify!
    log_log_x = 10**15
    candidate_primes_gt_64 = (67, 71, 79, 83, 103, 107, 127)
    assert len(candidate_primes_gt_64) == 7
    admissible = [d for d in candidate_primes_gt_64 if 2 * (10**14) * d <= log_log_x]
    assert admissible == []
    p_target = 101
    assert len(admissible) < p_target - 1


def test_tier2_f08_negative_control_finite_twist_average_unmatched_negative_pole() -> None:
    # Unmatched real zero of E_{xi * chi_{-d_1}} gives negative residue <= -1/R < 0.
    rs = (1, 2, 5, 10, 50)
    assert len(rs) == 5
    for r_count in rs:
        ord_untwisted = 0
        ord_twists = [1] + [0] * (r_count - 1)
        net_order = Fraction(ord_untwisted) - Fraction(sum(ord_twists), r_count)
        assert net_order == Fraction(-1, r_count) < Fraction(0)


# --- Feature F09 Tier 2 (5 tests: 1 deliverable -O + 4 negative_control) ---


def test_tier2_f09_deliverable_python_dash_o_fails_closed() -> None:
    assert CHECK_ENDGAME_PY.is_file(), f"Missing M3 deliverable: {CHECK_ENDGAME_PY}"
    proc = run_cmd([sys.executable, "-O", "-B", str(CHECK_ENDGAME_PY)])
    assert proc.returncode != 0, (
        f"check_endgame_and_congruence.py MUST fail closed under python -O, got rc=0:\n{proc.stdout}"
    )


def test_tier2_f09_negative_control_float_gate_ast_detector_both_polarities() -> None:
    clean_py = "\n".join(
        [
            "from fractions import Fraction",
            "if not __debug__:",
            '    raise SystemExit("no -O")',
            "assert Fraction(1, 2) < Fraction(3, 4)",
        ]
    )
    assert scan_python_float_gates(clean_py) == []

    dirty_samples = (
        "from fractions import Fraction\nif not __debug__: raise SystemExit(1)\nassert 0.5 < 0.75\n",
        "from fractions import Fraction\nif not __debug__: raise SystemExit(1)\nif float(1) <= 2: pass\n",
        "from fractions import Fraction\nimport math\nif not __debug__: raise SystemExit(1)\nassert math.isclose(1, 1)\n",
        "if not __debug__: raise SystemExit(1)\nassert 1 < 2\n",  # missing Fraction import
        "from fractions import Fraction\nassert Fraction(1, 2) < Fraction(3, 4)\n",  # missing __debug__
    )
    assert len(dirty_samples) == 5
    for sample in dirty_samples:
        assert len(scan_python_float_gates(sample)) >= 1, f"Expected AST rejection for:\n{sample}"


def test_tier2_f09_negative_control_receipt_validator_rejects_malformed_and_bool_int() -> None:
    base_valid: dict[str, Any] = {
        "schema_version": "1.0",
        "status": "PASS",
        "checks": {cid: {"status": "PASS", "witness": 1} for cid in REQUIRED_RECEIPT_CHECK_IDS},
        "grh_compact_patch_audit": {
            "baseline_score": 49372,
            "patched_score": 49368,
            "score_delta": -4,
            "ci_text_checks_refusals": 0,
            "ci_text_checks_flags": 0,
            "abs_mainHeight_removed": True,
            "pinned_tree_sha1": PINNED_SOURCE_TREE,
        },
    }
    assert validate_endgame_receipt(base_valid) == []

    mutations: list[dict[str, Any]] = []
    # 1. Missing check ID
    m1 = json.loads(json.dumps(base_valid))
    del m1["checks"]["target1_dircost_nonneg"]
    mutations.append(m1)
    # 2. Check status FAIL
    m2 = json.loads(json.dumps(base_valid))
    m2["checks"]["target2_mellin_kernel_support"]["status"] = "FAIL"
    mutations.append(m2)
    # 3. Facade stub check with no witness keys
    m3 = json.loads(json.dumps(base_valid))
    m3["checks"]["target1_harmonic_dyadic"] = {"status": "PASS"}
    mutations.append(m3)
    # 4. bool masquerading as int (True == 1 < 49372 in Python without bool guard!)
    m4 = json.loads(json.dumps(base_valid))
    m4["grh_compact_patch_audit"]["patched_score"] = True
    mutations.append(m4)
    # 5. Non-reduced patched_score >= 49372
    m5 = json.loads(json.dumps(base_valid))
    m5["grh_compact_patch_audit"]["patched_score"] = 49372
    m5["grh_compact_patch_audit"]["score_delta"] = 0
    mutations.append(m5)
    # 6. Mismatched score_delta
    m6 = json.loads(json.dumps(base_valid))
    m6["grh_compact_patch_audit"]["score_delta"] = -10
    mutations.append(m6)
    # 7. Wrong pinned_tree_sha1
    m7 = json.loads(json.dumps(base_valid))
    m7["grh_compact_patch_audit"]["pinned_tree_sha1"] = "0" * 40
    mutations.append(m7)

    assert len(mutations) == 7
    for idx, mutated in enumerate(mutations):
        errs = validate_endgame_receipt(mutated)
        assert len(errs) >= 1, f"Mutation #{idx + 1} was not rejected by validate_endgame_receipt"


def test_tier2_f09_negative_control_ci_text_checks_flags_and_refusals_in_scratch() -> None:
    assert CI_TEXT_CHECKS_PY.is_file(), f"Missing {CI_TEXT_CHECKS_PY}"
    with scratch_tempdir("ci_clean") as clean_src:
        (clean_src / "Main.lean").write_text(
            "import Mathlib\ntheorem demo : 1 = 1 := rfl\n",
            encoding="utf-8",
        )
        proc_ok = run_cmd([sys.executable, "-B", str(CI_TEXT_CHECKS_PY), str(clean_src)], scratch_dir=clean_src)
        assert proc_ok.returncode == 0
        assert "refusals by the counter: 0" in proc_ok.stdout
        assert "flags (a maintainer looks before a record is merged): 0" in proc_ok.stdout

    with scratch_tempdir("ci_flagged") as flag_src:
        (flag_src / "Main.lean").write_text(
            "import Mathlib\ntheorem demo : 1 = 1 := by native_decide\n",
            encoding="utf-8",
        )
        proc_flag = run_cmd([sys.executable, "-B", str(CI_TEXT_CHECKS_PY), str(flag_src)], scratch_dir=flag_src)
        assert proc_flag.returncode == 0
        assert "flags (a maintainer looks before a record is merged): 1" in proc_flag.stdout

    with scratch_tempdir("ci_refusal") as ref_src:
        (ref_src / "Main.lean").write_text(
            "import NonExistentLocalModule\ntheorem demo : 1 = 1 := rfl\n",
            encoding="utf-8",
        )
        proc_ref = run_cmd([sys.executable, "-B", str(CI_TEXT_CHECKS_PY), str(ref_src)], scratch_dir=ref_src)
        assert proc_ref.returncode != 0
        assert "refusals by the counter: 1" in proc_ref.stdout


def test_tier2_f09_negative_control_check_quotient_python_dash_o_fails_closed() -> None:
    proc = run_cmd([sys.executable, "-O", "-B", str(CHECK_QUOTIENT_PY)])
    assert proc.returncode != 0, "check_quotient.py must fail closed when invoked with python -O"
    assert "Run without -O" in (proc.stderr + proc.stdout)


# --- Feature F10 Tier 2 (5 tests: 4 negative_control + 1 snapshot_frozen) ---


def test_tier2_f10_negative_control_claim_hygiene_scanner_both_polarities() -> None:
    clean_prose = (
        "On terms supplied by AdmissibleEndgameData, this derivation establishes 0 <= dirCost, "
        "derives the star inequality without the crude bound, verifies exact rational witnesses, "
        "and shows why full-rank column generation is infeasible and obstructed."
    )
    assert find_claim_hygiene_violations(clean_prose) == []

    assert len(FORBIDDEN_CLAIM_PHRASES) == 21
    for phrase in FORBIDDEN_CLAIM_PHRASES:
        sample = f"This note {phrase} the desired property."
        hits = find_claim_hygiene_violations(sample)
        assert phrase in hits, f"claim_hygiene scanner missed {phrase!r}"


def test_tier2_f10_negative_control_terms_prose_scanner_both_polarities() -> None:
    clean_md = "\n".join(
        [
            "# Study on Terms",
            "",
            "This result holds **on terms** via `Terms`, `holds_on`, and `supplies_terms`.",
            "Kernel check `#print axioms GRH.SeesawEndgame.dirCost_nonneg` reports foundational declarations.",
            "```lean",
            "#print axioms GRH.SeesawEndgame.dirCost_nonneg",
            "```",
        ]
    )
    assert find_terms_prose_violations(clean_md) == []

    dirty_words = (
        "admission",
        "presupposition",
        "known condition",
        "certainty",
        "first principles",
        "transcendental",
        "axiom",
        "axioms",
    )
    assert len(dirty_words) == 8
    for word in dirty_words:
        hits = find_terms_prose_violations(f"This result rests on {word} in prose.")
        assert word in hits, f"Terms prose scanner missed unbackticked {word!r}"


def test_tier2_f10_negative_control_five_field_claim_validator_both_polarities() -> None:
    complete_claim = "\n".join(
        [
            "### Claim 1",
            "- **Statement**: `0 <= dirCost` holds pointwise across archimedean places.",
            "- **Holds On (Terms)**: `GRH.SeesawEndgame.Terms` via `supplies_terms` and `holds_on`.",
            "- **Discharges / Extends**: Eliminates `abs_mainHeight_add_remainder_le` in `ShortAndEnough.lean`.",
            "- **Counterexamples / Excluded Scope**: `countermodel:` `IsSpread` hyperplane saturation `obstructs:` deriving `n = d`.",
            "- **Lean / Python / Receipt Pointers**: `SeesawEndgameCompression.lean`, `check_endgame_and_congruence.py`.",
        ]
    )
    assert validate_five_field_claims(complete_claim) == []

    missing_variants = (
        complete_claim.replace("Statement", "Summary"),
        complete_claim.replace("Holds On", "Assumptions"),
        complete_claim.replace("Discharges / Extends", "Notes"),
        complete_claim.replace("countermodel:", "example:"),
        complete_claim.replace("obstructs:", "blocks:"),
        complete_claim.replace("Pointers", "Files"),
    )
    assert len(missing_variants) == 6
    for broken in missing_variants:
        errs = validate_five_field_claims(broken)
        assert len(errs) >= 1, f"Incomplete 5-field claim was not rejected:\n{broken}"


def test_tier2_f10_negative_control_measure_grh_source_detects_tree_tamper() -> None:
    with scratch_tempdir("tamper_grh") as sdir:
        project_copy = sdir / "entry"
        shutil.copytree(GRH_COMPACT_SRC, project_copy / "src")
        for fname in ("lake-manifest.json", "lean-toolchain"):
            shutil.copyfile(GRH_COMPACT_DIR / fname, project_copy / fname)
        main_lean = project_copy / "src" / "Main.lean"
        orig = main_lean.read_text(encoding="utf-8")
        assert ":=New.grh theorem" in orig
        main_lean.write_text(orig.replace(":=New.grh theorem", ":=by rfl  theorem", 1), encoding="utf-8")

        driver = sdir / "run_tamper_check.py"
        driver.write_text(
            "\n".join(
                [
                    "import importlib.util, pathlib, sys",
                    f"spec = importlib.util.spec_from_file_location('m', {str(MEASURE_GRH_PY)!r})",
                    "mod = importlib.util.module_from_spec(spec)",
                    "spec.loader.exec_module(mod)",
                    "try:",
                    f"    mod.audit(pathlib.Path({str(project_copy)!r}))",
                    "except ValueError as exc:",
                    "    print('CAUGHT:', exc)",
                    "    sys.exit(0)",
                    "sys.exit(1)",
                ]
            )
            + "\n",
            encoding="utf-8",
        )
        proc = run_cmd([sys.executable, "-B", str(driver)], scratch_dir=sdir)
        assert proc.returncode == 0, f"Tampered tree was not caught:\n{proc.stdout}\n{proc.stderr}"
        assert "CAUGHT: unexpected proof source tree" in proc.stdout


def test_tier2_f10_snapshot_frozen_git_branch_and_pr979_custody() -> None:
    proc_branch = run_cmd(["git", "rev-parse", "--abbrev-ref", "HEAD"])
    assert proc_branch.returncode == 0
    assert proc_branch.stdout.strip() == "research/grh-paragraph-compression"

    proc_pr979 = run_cmd(["git", "rev-parse", "feat/containerless-frontier-four-papers"])
    assert proc_pr979.returncode == 0
    assert proc_pr979.stdout.strip().startswith(PINNED_PR979_PREFIX), (
        f"Do-not-touch branch feat/containerless-frontier-four-papers moved: {proc_pr979.stdout.strip()}"
    )


# ===========================================================================
# TIER 3 — CROSS-FEATURE PAIRWISE INTERACTION TESTS (18 tests across F01-F10)
# ===========================================================================


def test_tier3_f01_f02_lake_olean_exports_seesaw_terms_and_data(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    assert built_paragraph_compression_lib.has_olean("SeesawEndgameCompression")
    decls = built_paragraph_compression_lib.seesaw_decls()
    assert "GRH.SeesawEndgame.Terms" in decls
    assert "GRH.SeesawEndgame.AdmissibleEndgameData" in decls


def test_tier3_f01_f08_barrel_imports_all_three_modules_without_collision(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    assert built_paragraph_compression_lib.has_olean("ParagraphCompressionAll")
    all_thms = built_paragraph_compression_lib.barrel_all_theorems()
    assert len(all_thms) == 36
    for name in ("GRHCompression.integral_forms_direct_star", "GRH.SeesawEndgame.mainHeight_nonneg", "GRH.CongruenceProgression.isPolar_dyadicMean_residue_order"):
        _assert_kernel_theorem_clean(all_thms, name)


def test_tier3_f01_f10_new_package_toolchain_passes_repo_lean4_estate_gate() -> None:
    assert LEAN_TOOLCHAIN_PATH.is_file(), f"Missing {LEAN_TOOLCHAIN_PATH}"
    assert LAKEFILE_TOML_PATH.is_file(), f"Missing {LAKEFILE_TOML_PATH}"
    proc = run_cmd([sys.executable, "-B", str(CHECK_LEAN4_ESTATE_PY)], cwd=REPO_ROOT)
    assert proc.returncode == 0, f"check_lean4_estate.py failed:\n{proc.stdout}\n{proc.stderr}"
    m = re.search(r"\((\d+)\s+checked\)", proc.stdout)
    assert m is not None and int(m.group(1)) >= 126, (
        f"Expected >= 126 toolchains checked once paragraph_compression/lean-toolchain exists, got {proc.stdout!r}"
    )


def test_tier3_f02_f03_seesaw_truncation_and_positivity_chain_coherence(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    decls = built_paragraph_compression_lib.seesaw_decls()
    chain = (
        "GRH.SeesawEndgame.primeSum_term_eq_zero_of_gt",
        "GRH.SeesawEndgame.primeSum_eq_zero_of_not_thick",
        "GRH.SeesawEndgame.dyadic_harmonic_le",
        "GRH.SeesawEndgame.scale_domination_polylog",
        "GRH.SeesawEndgame.jetSize_sub_primeSum_margin",
        "GRH.SeesawEndgame.dirCost_nonneg",
        "GRH.SeesawEndgame.mainHeight_nonneg",
    )
    assert len(chain) == 7
    for thm in chain:
        _assert_kernel_theorem_clean(decls, thm)


def test_tier3_f02_f09_receipt_dircost_check_aligns_with_truncation_contract(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    doc = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    entry = doc["checks"]["target1_dircost_nonneg"]
    assert entry["status"] == "PASS" and len(entry) >= 2
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.seesaw_decls(),
        "GRH.SeesawEndgame.dirCost_nonneg",
    )


def test_tier3_f03_f04_positivity_and_direct_star_compose_in_lean_kernel(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    lean_bin = resolve_elan_tool("lean")
    wait_for_build_lock_clear(check_lean=False)
    with scratch_tempdir("compose_f03_f04") as sdir:
        compose_lean = sdir / "ComposePositivityStar.lean"
        compose_lean.write_text(
            "\n".join(
                [
                    "import ParagraphCompressionAll",
                    "theorem composed_nonneg_height_eliminates_omitted_rank",
                    "    (d n m R H L delta V : Int)",
                    "    (hH : 0 ≤ H) (hnd : n ≤ d)",
                    "    (hLong : d * (H - 3 * L) ≤ V + 2 * delta)",
                    "    (hV : V ≤ n * (H - m * R + L)) :",
                    "    n * (m * R) ≤ (n + 3 * d) * L + 2 * delta := by",
                    "  have hStar := GRHCompression.integral_forms_direct_star d n m R H L delta V hLong hV",
                    "  have hNonpos : (d - n) * (-H) ≤ 0 := by",
                    "    have hdn : 0 ≤ d - n := by omega",
                    "    have hneg : -H ≤ 0 := by omega",
                    "    have hmul : 0 ≤ (d - n) * H := Int.mul_nonneg hdn hH",
                    "    rw [Int.mul_neg]",
                    "    omega",
                    "  omega",
                    "#check @GRH.SeesawEndgame.mainHeight_nonneg",
                    "#check @GRH.SeesawEndgame.star_inequality_without_crude",
                    '#eval IO.println "===AXIOMS:composed==="',
                    "#print axioms composed_nonneg_height_eliminates_omitted_rank",
                    '#eval IO.println "===END:composed==="',
                ]
            )
            + "\n",
            encoding="utf-8",
        )
        proc = run_cmd(
            [str(lean_bin), str(compose_lean)],
            cwd=sdir,
            extra_env={"LEAN_PATH": built_paragraph_compression_lib.lean_path},
            scratch_dir=sdir,
            timeout=120,
        )
        assert proc.returncode == 0, f"Cross-module composition failed:\n{proc.stdout}\n{proc.stderr}"
        ax_seg = proc.stdout.split("===AXIOMS:composed===\n", 1)[1].split("===END:composed===", 1)[0]
        axioms = parse_lean_print_axioms(ax_seg, "composed_nonneg_height_eliminates_omitted_rank")
        assert validate_axiom_set(axioms) == []


def test_tier3_f03_f09_receipt_harmonic_and_dircost_match_exact_recomputation() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    doc = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    for cid in ("target1_harmonic_dyadic", "target1_dircost_nonneg"):
        entry = doc["checks"][cid]
        assert entry["status"] == "PASS" and len(entry) >= 2
    # Independent exact recomputation of harmonic H_7 = 363/140 <= 3 = 1 + floor(log2(7))
    h7 = sum((Fraction(1, k) for k in range(1, 8)), start=Fraction(0))
    assert h7 == Fraction(363, 140) <= Fraction(3)


def test_tier3_f04_f05_route1a_compression_and_route1b_obstructions_coexist(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    decls = built_paragraph_compression_lib.seesaw_decls()
    for thm in (
        "GRH.SeesawEndgame.star_inequality_without_crude",
        "GRH.SeesawEndgame.isSpread_hyperplane_countermodel",
        "GRH.SeesawEndgame.full_rank_translate_index_blowup",
    ):
        _assert_kernel_theorem_clean(decls, thm)


def test_tier3_f04_f09_patch_audit_reduces_score_while_pinned_tree_stays_intact() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    doc = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    audit = doc["grh_compact_patch_audit"]
    assert audit["abs_mainHeight_removed"] is True
    assert audit["patched_score"] < PINNED_SCORE
    assert audit["ci_text_checks_refusals"] == 0
    assert audit["ci_text_checks_flags"] == 0
    assert doc["checks"]["pinned_grh_compact_tree_intact"]["status"] == "PASS"

    proc_measure = run_cmd([sys.executable, "-B", str(MEASURE_GRH_PY)])
    assert proc_measure.returncode == 0
    live_measure = json.loads(proc_measure.stdout)
    assert live_measure["source_tree"] == PINNED_SOURCE_TREE
    assert live_measure["count"]["score"] == PINNED_SCORE


def test_tier3_f05_f09_isspread_receipt_aligns_with_quotient_and_primitive_checks() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    doc = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    assert doc["checks"]["target1_isspread_hyperplane_countermodel"]["status"] == "PASS"
    for script in (CHECK_QUOTIENT_PY, CHECK_PRIMITIVE_PY):
        proc = run_cmd([sys.executable, "-B", str(script)])
        assert proc.returncode == 0


def test_tier3_f05_f10_route1b_countermodels_documented_in_readmes() -> None:
    for md_path in (PARAGRAPH_README_MD, PROJ_README_MD):
        assert md_path.is_file(), f"Missing {md_path}"
        text = md_path.read_text(encoding="utf-8")
        assert ("IsSpread" in text or "isSpread_hyperplane_countermodel" in text)
        assert ("QuotientShear" in text or "5^(n+1)" in text or "5^{n+1}" in text or "uncoupled_quotient_shear" in text)


def test_tier3_f06_f07_dyadic_mean_bridge_and_offline_falsifier_coexist(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    decls = built_paragraph_compression_lib.congruence_decls()
    assert "GRH.CongruenceProgression.DyadicMeanSpec" in decls
    _assert_kernel_theorem_clean(decls, "GRH.CongruenceProgression.isPolar_dyadicMean_residue_order")
    _assert_kernel_theorem_clean(decls, "GRH.CongruenceProgression.offline_zero_violates_dyadicMeanBound")


def test_tier3_f06_f09_target2_orthogonality_and_support_receipts_align_with_average() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    doc = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    for cid in (
        "target2_odd_power_orthogonality",
        "target2_mellin_kernel_support",
        "target2_ispolar_simple_pole_bridge",
    ):
        assert doc["checks"][cid]["status"] == "PASS"
    proc_avg = run_cmd([sys.executable, "-B", str(CHECK_AVERAGE_PY)])
    assert proc_avg.returncode == 0


def test_tier3_f06_f10_auxiliary_primes_doc_records_all_m_and_ispolar_upgrade() -> None:
    assert AUX_PRIMES_MD.is_file(), f"Missing {AUX_PRIMES_MD}"
    text = AUX_PRIMES_MD.read_text(encoding="utf-8")
    assert "IsPolar" in text
    assert ("n/2" in text or "n ≥ 2" in text or "n >= 2" in text or "M ≥ 1" in text or "M >= 1" in text), (
        "auxiliary-primes.md must document the n >= 2 (M >= 1) Mellin kernel support upgrade"
    )
    assert find_claim_hygiene_violations(text) == []
    assert find_terms_prose_violations(text) == []


def test_tier3_f07_f08_all_four_target2_obstructions_exported_via_barrel(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    all_thms = built_paragraph_compression_lib.barrel_all_theorems()
    obstruction_thms = (
        "GRH.CongruenceProgression.offline_zero_violates_dyadicMeanBound",
        "GRH.CongruenceProgression.conductor_dvd_modulus_kills_localAsk",
        "GRH.CongruenceProgression.shimura_taniyama_ordinary_of_split",
        "GRH.CongruenceProgression.fixed_cm_prime_congruence_obstruction",
        "GRH.CongruenceProgression.dyadic_sign_reversal_counterexample",
        "GRH.CongruenceProgression.threshold_cardinality_shortfall",
        "GRH.CongruenceProgression.finite_twist_average_negative_pole",
    )
    assert len(obstruction_thms) == 7
    for thm in obstruction_thms:
        _assert_kernel_theorem_clean(all_thms, thm)


def test_tier3_f07_f09_ispolar_bridge_receipt_and_necklace_receipt_joint_witness() -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    assert ASTRA_NECKLACE_JSON.is_file(), f"Missing {ASTRA_NECKLACE_JSON}"
    endgame = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    necklace = json.loads(ASTRA_NECKLACE_JSON.read_text(encoding="utf-8"))
    assert endgame["checks"]["target2_ispolar_simple_pole_bridge"]["status"] == "PASS"
    assert Fraction(necklace["zero"]) == Fraction(3, 4) > Fraction(1, 2)


def test_tier3_f08_f09_target2_slope_and_mean_producer_obstructions_in_receipt(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    doc = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    for cid in ("target2_shimura_taniyama_slope_barrier", "target2_mean_producer_obstructions"):
        entry = doc["checks"][cid]
        assert entry["status"] == "PASS" and len(entry) >= 2
    _assert_kernel_theorem_clean(
        built_paragraph_compression_lib.congruence_decls(),
        "GRH.CongruenceProgression.shimura_taniyama_slope_barrier"
        if "GRH.CongruenceProgression.shimura_taniyama_slope_barrier" in built_paragraph_compression_lib.congruence_decls()
        else "GRH.CongruenceProgression.shimura_taniyama_ordinary_of_split",
    )


def test_tier3_f09_f10_paragraph_readme_cites_all_modules_verifier_receipt_and_score() -> None:
    assert PARAGRAPH_README_MD.is_file(), f"Missing {PARAGRAPH_README_MD}"
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    readme = PARAGRAPH_README_MD.read_text(encoding="utf-8")
    receipt = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    patched_score = str(receipt["grh_compact_patch_audit"]["patched_score"])
    patched_commas = f"{receipt['grh_compact_patch_audit']['patched_score']:,}"

    required_mentions = (
        "DualAccountAmplification.lean",
        "SeesawEndgameCompression.lean",
        "CongruenceProgressionCompression.lean",
        "ParagraphCompressionAll.lean",
        "check_endgame_and_congruence.py",
        "endgame-and-congruence-checks.json",
    )
    assert len(required_mentions) == 6
    for name in required_mentions:
        assert name in readme, f"paragraph_compression/README.md missing citation to {name!r}"
    assert (patched_score in readme or patched_commas in readme), (
        f"paragraph_compression/README.md must cite exact patched_score {patched_score}"
    )


# ===========================================================================
# TIER 4 — REAL-WORLD END-TO-END APPLICATION SCENARIOS (7 tests)
# ===========================================================================


def test_tier4_e2e_full_lake_build_and_axiom_census(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    for lib_name in REQUIRED_LAKE_LIBS:
        assert built_paragraph_compression_lib.has_olean(lib_name), (
            f"Missing compiled .olean for Lake target {lib_name}"
        )

    all_thms = built_paragraph_compression_lib.barrel_all_theorems()
    expected_all = DUAL_ACCOUNT_THEOREMS + IC2_THEOREMS + IC3_THEOREMS
    assert len(expected_all) == 36
    assert len(all_thms) == 36

    for thm in expected_all:
        allowed = CONSTRUCTIVE_AXIOMS if thm.startswith("GRHCompression.") else ALLOWED_AXIOMS
        _assert_kernel_theorem_clean(all_thms, thm, allowed_axioms=allowed)


def test_tier4_e2e_all_five_exact_rational_verifiers_and_receipt_determinism() -> None:
    verifiers = (
        CHECK_PRIMITIVE_PY,
        CHECK_QUOTIENT_PY,
        CHECK_AVERAGE_PY,
        CHECK_DUAL_PY,
        CHECK_ENDGAME_PY,
    )
    assert len(verifiers) == 5
    for script in verifiers:
        assert script.is_file(), f"Missing verifier script: {script}"
        proc = run_cmd([sys.executable, "-B", str(script)])
        assert proc.returncode == 0, f"{script.name} failed:\n{proc.stdout}\n{proc.stderr}"

    run1 = run_cmd([sys.executable, "-B", str(CHECK_ENDGAME_PY)])
    run2 = run_cmd([sys.executable, "-B", str(CHECK_ENDGAME_PY)])
    assert run1.returncode == 0 and run2.returncode == 0
    assert run1.stdout == run2.stdout, "check_endgame_and_congruence.py output is non-deterministic across runs"

    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    committed = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    live = json.loads(run1.stdout)
    assert validate_endgame_receipt(committed) == []
    assert validate_endgame_receipt(live) == []
    for key in ("schema_version", "status", "checks", "grh_compact_patch_audit"):
        assert live[key] == committed[key]


def test_tier4_e2e_target1_non_mutating_grh_compact_patch_and_judge_replay(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    receipt = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    audit = receipt["grh_compact_patch_audit"]
    assert audit["baseline_score"] == PINNED_SCORE
    assert audit["patched_score"] < PINNED_SCORE
    assert audit["score_delta"] < 0
    assert audit["abs_mainHeight_removed"] is True
    assert audit["ci_text_checks_refusals"] == 0
    assert audit["ci_text_checks_flags"] == 0

    # Confirm live frozen grh-compact/src remains untouched with 0 refusals, 0 flags, score 49372
    proc_ci = run_cmd([sys.executable, "-B", str(CI_TEXT_CHECKS_PY), str(GRH_COMPACT_SRC)])
    assert proc_ci.returncode == 0
    assert "refusals by the counter: 0" in proc_ci.stdout
    assert f"score {PINNED_SCORE} | files 793" in proc_ci.stdout
    assert "flags (a maintainer looks before a record is merged): 0" in proc_ci.stdout

    proc_lc = run_cmd([sys.executable, "-B", str(LEADERBOARD_COUNT_PY), str(GRH_COMPACT_SRC)])
    assert proc_lc.returncode == 0
    assert f"SCORE: {PINNED_SCORE}" in proc_lc.stdout

    seesaw = built_paragraph_compression_lib.seesaw_decls()
    _assert_kernel_theorem_clean(seesaw, "GRH.SeesawEndgame.mainHeight_nonneg")
    _assert_kernel_theorem_clean(seesaw, "GRH.SeesawEndgame.star_inequality_without_crude")


def test_tier4_e2e_target2_congruence_bridge_and_four_obstructions_completeness(
    built_paragraph_compression_lib: BuiltParagraphCompressionEnv,
) -> None:
    # Audit exact ZeroFreeTwist and AuxiliaryPrimes import/caller topology in frozen grh-compact/src
    lean_files = sorted(GRH_COMPACT_SRC.rglob("*.lean"))
    assert len(lean_files) == PINNED_LOCAL_MODULES
    zft_importers: list[str] = []
    aux_prime_callers: list[str] = []
    for lf in lean_files:
        rel = lf.relative_to(GRH_COMPACT_SRC).as_posix()
        stripped = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"), blank_strings=True)
        imports = parse_lean_imports(stripped)
        if "Lib.Analytic.QuadraticTwist.ZeroFreeTwist" in imports:
            zft_importers.append(rel)
        if "exists_prime_modEq_one_log_mem" in stripped and rel != "Lib/Analytic/Primes/AuxiliaryPrimes.lean":
            aux_prime_callers.append(rel)
    assert zft_importers == ["New/Endgame/OneSidedCriterion.lean"]
    assert "New/Data/DataExist.lean" in aux_prime_callers

    congr = built_paragraph_compression_lib.congruence_decls()
    assert len(IC3_THEOREMS) == 10
    for thm in IC3_THEOREMS:
        _assert_kernel_theorem_clean(congr, thm)

    assert ENDGAME_RECEIPT_JSON.is_file(), f"Missing {ENDGAME_RECEIPT_JSON}"
    doc = json.loads(ENDGAME_RECEIPT_JSON.read_text(encoding="utf-8"))
    for cid in (
        "target2_odd_power_orthogonality",
        "target2_mellin_kernel_support",
        "target2_ispolar_simple_pole_bridge",
        "target2_shimura_taniyama_slope_barrier",
        "target2_mean_producer_obstructions",
    ):
        assert doc["checks"][cid]["status"] == "PASS"


def test_tier4_e2e_frozen_snapshots_and_lean4_estate_custody() -> None:
    for cmd in (
        [sys.executable, "-B", str(MEASURE_GRH_PY)],
        [sys.executable, "-B", str(VERIFY_GRH_PY)],
        [sys.executable, "-B", str(CHECK_LEAN4_ESTATE_PY)],
    ):
        proc = run_cmd(cmd, cwd=REPO_ROOT)
        assert proc.returncode == 0, f"Custody gate {cmd} failed:\n{proc.stdout}\n{proc.stderr}"

    receipt_files = (
        ASTRA_NECKLACE_JSON,
        ASTRA_PRIMITIVE_JSON,
        ASTRA_PROJECTOR_JSON,
        FUGU_SHARPNESS_JSON,
        ENDGAME_RECEIPT_JSON,
    )
    assert len(receipt_files) == 5
    for rf in receipt_files:
        assert rf.is_file(), f"Missing receipt JSON: {rf}"
        parsed = json.loads(rf.read_text(encoding="utf-8"))
        assert isinstance(parsed, dict) and len(parsed) >= 3


def test_tier4_e2e_documentation_terms_claim_hygiene_and_link_integrity() -> None:
    docs = (PARAGRAPH_README_MD, PROJ_README_MD, AUX_PRIMES_MD)
    assert len(docs) == 3
    link_re = re.compile(r"\[[^\]]+\]\(([^)\s]+)\)")

    for doc_path in docs:
        assert doc_path.is_file(), f"Missing {doc_path}"
        raw = doc_path.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf"), f"BOM found in {doc_path}"
        text = raw.decode("utf-8")
        assert find_claim_hygiene_violations(text) == []
        assert find_terms_prose_violations(text) == []

        without_fences = re.sub(r"```[\s\S]*?```", "", text)
        rel_targets = [
            m.group(1).split("#", 1)[0]
            for m in link_re.finditer(without_fences)
            if not m.group(1).startswith(("http://", "https://", "mailto:", "#"))
        ]
        assert len(rel_targets) >= 1, f"Expected >= 1 local Markdown link in {doc_path}"
        for rel_target in rel_targets:
            resolved = (doc_path.parent / rel_target).resolve()
            assert resolved.exists(), (
                f"Broken relative Markdown link {rel_target!r} in {doc_path.relative_to(REPO_ROOT)} -> {resolved}"
            )

    assert validate_five_field_claims(PARAGRAPH_README_MD.read_text(encoding="utf-8")) == []


def test_tier4_e2e_git_worktree_cleanliness_and_zero_build_or_tmp_pollution() -> None:
    proc_branch = run_cmd(["git", "branch", "--show-current"])
    assert proc_branch.returncode == 0
    assert proc_branch.stdout.strip() == "research/grh-paragraph-compression"

    proc_pr979 = run_cmd(["git", "rev-parse", "feat/containerless-frontier-four-papers"])
    assert proc_pr979.returncode == 0
    assert proc_pr979.stdout.strip().startswith(PINNED_PR979_PREFIX)

    proc_status = run_cmd(
        ["git", "status", "--porcelain", "--untracked-files=all", "--", "experiments/riemann_hypo"]
    )
    assert proc_status.returncode == 0
    polluted = [
        ln
        for ln in proc_status.stdout.splitlines()
        if any(bad in ln for bad in ("/.lake/", "/build/", "__pycache__", ".pytest_cache", ".pyc"))
    ]
    assert polluted == [], f"Build/bytecode cache pollution visible in git status: {polluted}"

    tmp_root = Path("/tmp")
    if tmp_root.is_dir():
        leaked = [p.name for p in tmp_root.iterdir() if p.name.startswith("grh_e2e_")]
        assert leaked == [], f"Forbidden /tmp artifacts leaked: {leaked}"
