#!/usr/bin/env python3
"""Read-only structural, epistemic, link, manifest, receipt, and AST gate for Computon.

Checks categories (a)-(f) across the computation monograph estate:
  (a) Frozen SHA-256 source manifests, pinned immutable files, and zero-float evidence JSONs.
  (b) Unconditional byte-for-byte parity of evidence/signed_tensor_reframing_receipt.json.
  (c) U0C-* claim ID bijection, section anchors, and non-empty verification pointers.
  (d) Relative Markdown links, #heading slugs, #L<start>-L<end> spans, root/symlink confinement,
      and PR #611 forbidden-path link refusal.
  (e) Five-field claim card headers and countermodel/obstructs witnesses.
  (f) Lower-bound (task, comparison class, cost) triples, pseudometric separation and boundary
      guards, terms vocabulary fence, 21+9 Claim Hygiene bans, PR #611 prose non-duplication,
      and zero-float/zero-Div/zero-assert Python AST scanning.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from contextlib import contextmanager
from dataclasses import dataclass
import hashlib
import importlib.machinery
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import time
from typing import Any, Iterator
from urllib.parse import unquote

sys.dont_write_bytecode = True

CODE_DIR = Path(__file__).resolve().parent
DEFAULT_REPO_ROOT = CODE_DIR.parents[4]

PINNED_SHA256_MANIFEST = "55b3c32a64a69922b4e1e68cc3982928c3c4e68e06d779126bfc3ae8116af0e9"
PINNED_ADDENDUM_MANIFEST = "dfa9f5f05f99b24d351012a0156dc35cf8270e49e4162f48b9ef52ab70f327a4"
PINNED_SIGNED_SUM_COUNT_LEAN = "46375fa26924783ac462d82e6df647130bf484239116d4d24ab5d4a0a7bb6c75"
PINNED_WDE_REVIEW_RECEIPT = "0f8a2ac06958cdde8e5ad6a0e2496159da7057e121214d908dbdba3ef127f438"

_SCRATCH_SEQ = 0
_REPLAY_BYTES_CACHE: dict[str, bytes] = {}

FORBIDDEN_IMPORT_ROOTS = frozenset(
    {
        "cmath",
        "decimal",
        "math",
        "mock",
        "numpy",
        "pandas",
        "pytest",
        "random",
        "scipy",
        "statistics",
        "tempfile",
    }
)

# Split-join tuples prevent self-scan matches when test_computation_road scans this file.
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

EPISTEMIC_TERM_REGEXES: tuple[str, ...] = (
    "".join((r"\bpresup", r"positions?\b")),
    "".join((r"\bknown\s+condi", r"tions?\b")),
    "".join((r"\bcertain", r"ty\b")),
    "".join((r"(?<!zero-)(?<!zero )\bknow", r"ledge\b")),
    "".join((r"\bfirst[- ]prin", r"ciples\b")),
    "".join((r"\btranscen", r"dental\b")),
    "".join(
        (
            r"\b(?:terms\s+(?:are|as)\s+ax",
            r"ioms?|(?:foundational|self[- ]evident|epistemic|unquestioned)\s+ax",
            r"ioms?|by\s+ax",
            r"iom\b)",
        )
    ),
)

RELOCATED_WORKERS = (
    "ca_shortcut_and_hierarchy.py",
    "dag_computation_census.py",
    "exact_qi_circuit_replay.py",
    "multiway_causal_check.py",
    "prefix_complexity_census.py",
    "toffoli_and_ski_check.py",
    "signed_tensor_reframing_replay.py",
    "check_computation_monograph.py",
    "tests/test_signed_tensor_reframing.py",
    "tests/__init__.py",
    "tests/test_computation_road.py",
    "tests/test_computation_road_suite.py",
    "review_bridges_check.py",
)
RELOCATED_PATHS = frozenset(f"atlas/papers/007_computation_and_information/000_aleph_to_computation/code/{name}" for name in (*RELOCATED_WORKERS, "erasure_census.py"))

PR611_EXACT_FORBIDDEN_PATHS = frozenset(
    {
        "computation_file_catalog.jsonl",
        "experiments/computation/.gitattributes",
        "experiments/computation/README.md",
        "experiments/computation/computation_dag.json",
        "experiments/computation/dag/computation_dag.json",
        "experiments/computation/import_ledger.jsonl",
        "experiments/computation/source_inventory.jsonl",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/.gitattributes",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/README.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/computation_dag.json",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/dag/computation_dag.json",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/import_ledger.jsonl",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/source_inventory.jsonl",
    }
)

PR611_FORBIDDEN_PREFIXES: tuple[str, ...] = (
    "experiments/computation/code/",
    "experiments/computation/derivations/",
    "experiments/computation/dag/derivations/",
    "experiments/computation/sources/",
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/code/",
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/derivations/",
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/dag/derivations/",
    "atlas/papers/007_computation_and_information/000_aleph_to_computation/sources/",
)

PR611_DUPLICATION_REGEXES: tuple[tuple[str, str], ...] = (
    ("".join(("Count", "KSat")), r"\b" + "".join(("Count", "KSat")) + r"\b"),
    ("".join(("Thm", "Count")), r"\b" + "".join(("Thm", "Count")) + r"\b"),
    (
        "".join(("Circuit", "LowerBound")),
        r"\b" + "".join(("Circuit", "LowerBound")) + r"\b",
    ),
    ("".join(("Query", "Machines")), r"\b" + "".join(("Query", "Machines")) + r"\b"),
    ("".join(("Paper.", "Grids")), r"\b" + "".join(("Paper", r"\.Grids")) + r"\b"),
    ("".join(("Tower.", "lean")), r"\b" + "".join(("Tower", r"\.lean")) + r"\b"),
    ("".join(("Grid", "Patterns")), r"\b" + "".join(("Grid", "Patterns")) + r"\b"),
    ("".join(("Crossing", "Reports")), r"\b" + "".join(("Crossing", "Reports")) + r"\b"),
    ("".join(("Tensor", "Placement")), r"\b" + "".join(("Tensor", "Placement")) + r"\b"),
    ("".join(("Counting", "Bridges")), r"\b" + "".join(("Counting", "Bridges")) + r"\b"),
    ("".join(("Clause", "Sum")), r"\b" + "".join(("Clause", "Sum")) + r"\b"),
    ("".join(("Phase", "Count")), r"\b" + "".join(("Phase", "Count")) + r"\b"),
    ("".join(("Circuit", "Lengths")), r"\b" + "".join(("Circuit", "Lengths")) + r"\b"),
    ("".join(("Table", "Sum")), r"\b" + "".join(("Table", "Sum")) + r"\b"),
    ("grid_patterns_rs", r"\b" + "".join(("grid_", "patterns", r"\.rs")) + r"\b"),
    ("crossing_reports_rs", r"\b" + "".join(("crossing_", "reports", r"\.rs")) + r"\b"),
    ("tensor_placement_rs", r"\b" + "".join(("tensor_", "placement", r"\.rs")) + r"\b"),
    ("counting_bridges_rs", r"\b" + "".join(("counting_", "bridges", r"\.rs")) + r"\b"),
    ("vp_clause_sum_rs", r"\b" + "".join(("vp_clause_", "sum", r"\.rs")) + r"\b"),
    (
        "det_neg_1920",
        r"(?:\\?det\b[^\n=]{0,24}=\s*-" + "".join(("19", "20")) + r"\b)",
    ),
    (
        "rect_126_bandwidth",
        r"\b" + "".join(("12", "6")) + r"\s*\+\s*4\s*\*?\s*(?:\\min|min)\b",
    ),
    (
        "ryser_19683",
        r"(?:Ryser|permanent)[^\n]{0,80}"
        + "".join(("19,?", "683"))
        + r"|"
        + "".join(("19,?", "683"))
        + r"[^\n]{0,80}(?:Ryser|permanent|\{-1,\s*0,\s*1\})",
    ),
)

_COMPILED_HYPE_RES: tuple[tuple[str, re.Pattern[str]], ...] = tuple(
    (phrase, re.compile(rf"\b{re.escape(phrase)}\b")) for phrase in FORBIDDEN_HYPE_PHRASES
)
_COMPILED_HANDWAVY_RES: tuple[re.Pattern[str], ...] = tuple(
    re.compile(pat) for pat in VAGUE_HANDWAVY_REGEXES
)
_COMPILED_LEGACY_TERM_RE = re.compile(LEGACY_TERM_REGEX, re.IGNORECASE)
_COMPILED_EPISTEMIC_RES: tuple[re.Pattern[str], ...] = tuple(
    re.compile(pat, re.IGNORECASE) for pat in EPISTEMIC_TERM_REGEXES
)
_COMPILED_PR611_DUP_RES: tuple[tuple[str, re.Pattern[str]], ...] = tuple(
    (lbl, re.compile(pat)) for lbl, pat in PR611_DUPLICATION_REGEXES
)
_FENCE_OPEN_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
_PLACEHOLDER_STRIP_RE = re.compile(r"^[`*_~\s]+|[`*_~\s]+$")
_U0C_ROW_ID_RE = re.compile(r"^U0C-(\d{2,})$")
_U0C_ANY_ID_RE = re.compile(r"\bU0C-\d+\b")
_SEC_HEADING_NUM_RE = re.compile(r"^#{2,4}\s+(\d+(?:\.\d+)*)\b")
_SEC_REF_RE = re.compile(r"§(\d+(?:\.\d+)*)")
_TABLE_SEP_CELL_RE = re.compile(r"^:?-{3,}:?$")
_TABLE_SEP_LINE_RE = re.compile(r"^\|?[\s:-]+\|[\s|:-]*$")
_BACKTICK_SPAN_TOKEN_RE = re.compile(r"`([^`\n]{3,})`")
_LINE_SPAN_FRAG_RE = re.compile(r"^L(\d+)(?:-L(\d+))?$")
_CARD_H1_TO_H3_RE = re.compile(r"^#{1,3}\s+(.+?)\s*$")
_CARD_H1_TO_H6_RE = re.compile(r"^#{1,6}\s+(.+?)\s*$")
_PAPER_U0C_CARD_HEAD_RE = re.compile(r"^U0C-\d+:\s+\S")
_SENTENCE_SPLIT_RE = re.compile(r"(?<=[.!?])\s+")

LEGACY_DER29_FILES = frozenset(
    {
        "der_11000_peel_one_form.md",
        "der_12900_check_against_blind_search.md",
        "der_12901_sign_reversing_involution.md",
        "der_12902_counted_np_verifier.md",
        "der_182_rewriting.md",
        "der_183_boole_from_difference.md",
        "der_184_binary_coding.md",
        "der_185_circuit_counting.md",
        "der_186_word_rewriting.md",
        "der_187_turing_rewriting.md",
        "der_188_diagonal_halting.md",
        "der_189_authorization_boundary.md",
        "der_190_authorization_machines.md",
        "der_191_poly_time_classes.md",
        "der_192_tag_colouring.md",
        "der_193_signed_sum_count.md",
        "der_194_fault_tolerance_recurrences.md",
        "der_363_fixed_basis_fit_fixture.md",
    }
)

CARD_FIELDS: tuple[str, ...] = (
    "Statement",
    "Holds On (Terms)",
    "Discharges / Extends",
    "Counterexamples / Excluded Scope",
    "Lean / Rust / Receipt Pointers",
)

EXPECTED_LEDGER_HEADERS = [
    "Claim ID",
    "Section",
    "Claim Summary",
    "Status",
    "DAG Node",
    "Formal / Executable Witness",
    "Axioms / Checks",
]

ALLOWED_LEDGER_STATUS_TOKENS = (
    "DERIVED",
    "COUNTERMODEL",
    "IMPORTED",
    "OPEN",
    "MISSING",
    "READING",
    "RECORDED",
    "REPORTED / UNCHECKED",
)

PLACEHOLDER_CELL_VALUES = frozenset(
    {"", "-", "—", "--", "n/a", "none", "tbd", "todo", "pending"}
)


@dataclass(frozen=True)
class CheckViolation:
    category: str
    path: str
    line: int
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "category": self.category,
            "detail": self.detail,
            "line": self.line,
            "path": self.path,
        }


# ---------------------------------------------------------------------------
# Helpers: Scratch Space, SHA-256, Strict JSON, Path Confinement, Markdown
# ---------------------------------------------------------------------------


@contextmanager
def managed_scratch_dir(
    prefix: str = "check_computation_monograph_selftest",
    base_override: Path | None = None,
) -> Iterator[Path]:
    global _SCRATCH_SEQ
    _SCRATCH_SEQ += 1
    base = base_override
    if base is None:
        override = os.environ.get("TMPDIR") or os.environ.get("TEMP") or os.environ.get("TMP")
        base = Path(override) if override else Path.home().joinpath(".cache", "omega_codex")
    run_dir = base.joinpath(f"{prefix}_{os.getpid()}_{time.time_ns()}_{_SCRATCH_SEQ}")
    run_dir.mkdir(parents=True, exist_ok=False)
    try:
        yield run_dir
    finally:
        if run_dir.exists():
            shutil.rmtree(run_dir)


def sha256_hex(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def rel_posix_of(target: Path, repo_root: Path) -> str:
    try:
        return target.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        return str(target)


def _normalize_placeholder_token(val: str) -> str:
    return _PLACEHOLDER_STRIP_RE.sub("", val.strip()).lower()


def _reject_duplicate_json_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise ValueError(f"Duplicate JSON key {key!r} forbidden in JSON")
        out[key] = val
    return out


def parse_json_strict_no_floats(raw_bytes: bytes) -> Any:
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise ValueError("UTF-8 BOM present in JSON")

    def reject_float(tok: str) -> Any:
        raise ValueError(f"Float token {tok!r} forbidden in JSON")

    return json.loads(
        raw_bytes.decode("utf-8"),
        parse_float=reject_float,
        parse_constant=reject_float,
        object_pairs_hook=_reject_duplicate_json_keys,
    )


def is_pr611_forbidden_rel(rel_posix: str) -> bool:
    if rel_posix in PR611_EXACT_FORBIDDEN_PATHS:
        return True
    return any(rel_posix.startswith(pref) for pref in PR611_FORBIDDEN_PREFIXES)


def _walk_confined_path(
    base_dir: Path, raw_rel: str, repo_root_resolved: Path, require_exists: bool = True
) -> tuple[bool, bool, Path | None, str]:
    """Walk raw_rel step-by-step from base_dir without pre-collapsing '..' via normpath."""
    if not raw_rel or "\x00" in raw_rel:
        return False, False, None, f"Empty or invalid relative path: {raw_rel!r}"
    if raw_rel.startswith(("/", "\\")) or Path(raw_rel).is_absolute():
        return False, False, None, f"Non-portable absolute path forbidden: {raw_rel}"

    cur = base_dir.resolve()
    if not cur.is_relative_to(repo_root_resolved):
        return False, False, None, f"Base directory escapes repository root: {base_dir}"

    # Only the direct, physical citation to a relocated worker may cross the shared code directory.
    target = cur.joinpath(raw_rel).resolve()
    if target.is_relative_to(repo_root_resolved) and target.is_file():
        logical = target.relative_to(repo_root_resolved).as_posix()
        direct = Path(os.path.relpath(target, cur)).as_posix()
        if logical in RELOCATED_PATHS and raw_rel == direct:
            return True, False, target, logical

    parts = raw_rel.replace("\\", "/").split("/")
    hit_pr611 = False
    last_idx = len(parts) - 1

    for idx, part in enumerate(parts):
        is_last = idx == last_idx
        if part in ("", "."):
            if not cur.exists() or not cur.is_dir():
                return False, hit_pr611, None, f"Directory does not exist in path: {raw_rel}"
            continue
        if part == "..":
            if not cur.exists() or not cur.is_dir():
                return False, hit_pr611, None, f"Parent traversal from missing dir: {raw_rel}"
            parent = cur.resolve().parent
            if not parent.is_relative_to(repo_root_resolved):
                return False, hit_pr611, None, f"Path escapes repository root: {raw_rel}"
            cur = parent
            if cur != repo_root_resolved:
                c_rel = cur.relative_to(repo_root_resolved).as_posix()
                if is_pr611_forbidden_rel(c_rel) or is_pr611_forbidden_rel(c_rel + "/"):
                    hit_pr611 = True
            continue

        nxt = cur.joinpath(part)
        if not nxt.is_relative_to(repo_root_resolved):
            return False, hit_pr611, None, f"Path escapes repository root: {raw_rel}"
        lex_rel = nxt.relative_to(repo_root_resolved).as_posix()
        if is_pr611_forbidden_rel(lex_rel) or (
            not is_last and is_pr611_forbidden_rel(lex_rel + "/")
        ):
            hit_pr611 = True

        if nxt.is_symlink():
            resolved_hop = nxt.resolve()
            if not resolved_hop.is_relative_to(repo_root_resolved):
                return False, hit_pr611, None, f"Symlink escapes repository root: {raw_rel}"
            hop_rel = resolved_hop.relative_to(repo_root_resolved).as_posix()
            if is_pr611_forbidden_rel(hop_rel) or (
                not is_last and is_pr611_forbidden_rel(hop_rel + "/")
            ):
                hit_pr611 = True

        if not is_last:
            if not nxt.exists():
                if hit_pr611:
                    return False, True, None, f"Forbidden link into PR #611 path: {raw_rel}"
                return (
                    False,
                    False,
                    None,
                    f"Intermediate directory does not exist in path: {raw_rel}",
                )
            resolved_dir = nxt.resolve()
            if not resolved_dir.is_relative_to(repo_root_resolved):
                return False, hit_pr611, None, f"Intermediate component escapes root: {raw_rel}"
            if not resolved_dir.is_dir():
                return (
                    False,
                    hit_pr611,
                    None,
                    f"Intermediate component is not a directory: {raw_rel}",
                )
            cur = resolved_dir
        else:
            if nxt.exists():
                resolved_final = nxt.resolve()
                if not resolved_final.is_relative_to(repo_root_resolved):
                    return (
                        False,
                        hit_pr611,
                        None,
                        f"Resolved target escapes repository root: {raw_rel}",
                    )
                final_rel = resolved_final.relative_to(repo_root_resolved).as_posix()
                if is_pr611_forbidden_rel(final_rel):
                    hit_pr611 = True
                if hit_pr611:
                    return (
                        False,
                        True,
                        resolved_final,
                        f"Forbidden link into PR #611 path: {raw_rel}",
                    )
                return True, False, resolved_final, final_rel

            if nxt.is_symlink():
                return False, hit_pr611, None, f"Dangling symlink target missing: {raw_rel}"
            if hit_pr611:
                return False, True, None, f"Forbidden link into PR #611 path: {raw_rel}"
            if require_exists:
                return (
                    False,
                    False,
                    None,
                    f"Broken relative link target does not exist: {raw_rel}",
                )
            return True, False, nxt, lex_rel

    final_cur = cur.resolve()
    if not final_cur.is_relative_to(repo_root_resolved):
        return False, hit_pr611, None, f"Resolved target escapes repository root: {raw_rel}"
    final_cur_rel = (
        ""
        if final_cur == repo_root_resolved
        else final_cur.relative_to(repo_root_resolved).as_posix()
    )
    if hit_pr611 or is_pr611_forbidden_rel(final_cur_rel):
        return False, True, final_cur, f"Forbidden link into PR #611 path: {raw_rel}"
    return True, False, final_cur, final_cur_rel


def check_confined_path(
    base_dir: Path, raw_rel: str, repo_root_resolved: Path
) -> tuple[bool, Path | None, str]:
    ok_c, _, resolved_target, info_or_rel = _walk_confined_path(
        base_dir, raw_rel, repo_root_resolved, require_exists=True
    )
    return ok_c, resolved_target, info_or_rel


def strip_yaml_frontmatter_keep_lines(lines: list[str]) -> list[str]:
    if not lines or lines[0].strip() != "---":
        return list(lines)
    for idx in range(1, len(lines)):
        if lines[idx].strip() == "---":
            return [""] * (idx + 1) + lines[idx + 1 :]
    return list(lines)


def blank_fenced_code_keep_lines(lines: list[str]) -> list[str]:
    out: list[str] = []
    in_fence = False
    fence_char = ""
    fence_len = 0
    for line in lines:
        if not in_fence:
            m = _FENCE_OPEN_RE.match(line)
            if m:
                marker = m.group(1)
                tail = m.group(2)
                if marker[0] != "`" or "`" not in tail:
                    in_fence = True
                    fence_char = marker[0]
                    fence_len = len(marker)
                    out.append("")
                    continue
            out.append(line)
        else:
            s_ln = line.lstrip(" ")
            if (
                len(line) - len(s_ln) <= 3
                and s_ln.startswith(fence_char * fence_len)
                and s_ln.rstrip() == fence_char * len(s_ln.rstrip())
            ):
                in_fence = False
                fence_char = ""
                fence_len = 0
            out.append("")
    return out


def mask_inline_code_spans(line: str) -> str:
    chars = list(line)
    n = len(chars)
    i = 0
    while i < n:
        if chars[i] == "`":
            run = 1
            while i + run < n and chars[i + run] == "`":
                run += 1
            j = i + run
            found = -1
            while j < n:
                if chars[j] == "`":
                    c_run = 1
                    while j + c_run < n and chars[j + c_run] == "`":
                        c_run += 1
                    if c_run == run:
                        found = j
                        break
                    j += c_run
                else:
                    j += 1
            if found >= 0:
                for k in range(i, found + run):
                    chars[k] = " "
                i = found + run
                continue
            i += run
        else:
            i += 1
    return "".join(chars)


# ---------------------------------------------------------------------------
# Check (a): Frozen SHA-256 Manifests, Pinned Artifacts, & Zero-Float JSONs
# ---------------------------------------------------------------------------


MOVED_MANIFEST_SOURCES = {
    "computation_proofs.md": "computation_proofs_frozen.md",
    "from_first_mark_to_quantum_computing.md": "from_first_mark_to_quantum_computing_frozen.md",
    "p_vs_np_and_eth_from_genesis.md": "p_vs_np_and_eth_from_genesis_frozen.md",
    "perplexity_p_np_2026_11_23_receipt.md": "perplexity_p_np_2026_11_23_receipt.md",
    "pequalnp_and_external_lean_2026_11_24_receipt.md": "pequalnp_and_external_lean_2026_11_24_receipt.md",
    "u0_to_a_bit.md": "u0_to_a_bit.md",
}


def current_manifest_path(recorded: str) -> str:
    """Translate the stored source prefix before applying normal path confinement."""
    prefix = "experiments/computation/from_u0_to_computation/sources/"
    if recorded.startswith(prefix):
        tail = recorded[len(prefix):]
        moved = MOVED_MANIFEST_SOURCES.get(tail)
        if moved is not None:
            return "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/" + moved
        return "atlas/papers/007_computation_and_information/000_aleph_to_computation/docs/" + tail
    return recorded


def check_manifests_and_pinned_artifacts(
    repo_root: Path, violations: list[CheckViolation], counts: dict[str, int], *, fixture: bool = False
) -> None:
    repo_resolved = repo_root.resolve()
    pkg_dir = repo_resolved.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers")
    sources_dir = pkg_dir.parent.joinpath("docs")

    is_real_monograph_checkout = (
        pkg_dir.joinpath("computation_proofs_frozen.md").is_file()
        or repo_resolved.joinpath(".git").exists()
        or repo_resolved.joinpath("lean4").is_dir()
        or pkg_dir.parent.joinpath("lean4", "FromU0ToComputation.lean").is_file()
        or pkg_dir.parent.joinpath("code", "test_computation_road.py").is_file()
    )

    manifest_specs = (
        (
            "SHA256_MANIFEST.json",
            PINNED_SHA256_MANIFEST,
            "from_u0_to_computation_sources_manifest_v1",
        ),
        (
            "ADDENDUM_SHA256_MANIFEST.json",
            PINNED_ADDENDUM_MANIFEST,
            "from_u0_to_computation_addendum_manifest_v1",
        ),
    )
    for manifest_name, pinned_digest, prod_schema in manifest_specs:
        mpath = sources_dir.joinpath(manifest_name)
        mrel = rel_posix_of(mpath, repo_resolved)
        if not mpath.is_file():
            violations.append(
                CheckViolation("manifest_sha256", mrel, 0, f"Missing manifest {manifest_name}")
            )
            continue
        raw_m = mpath.read_bytes()
        counts["manifests_checked"] += 1
        if b"\r" in raw_m:
            violations.append(
                CheckViolation("manifest_sha256", mrel, 1, "CR byte present in manifest JSON")
            )
        try:
            manifest = parse_json_strict_no_floats(raw_m)
        except (UnicodeDecodeError, ValueError) as exc:
            violations.append(CheckViolation("json_no_float", mrel, 1, str(exc)))
            continue

        if not isinstance(manifest, dict):
            violations.append(CheckViolation("manifest_sha256", mrel, 1, "Expected manifest object"))
            continue
        m_schema = manifest.get("schema")
        enforce_pinned = not fixture or is_real_monograph_checkout or m_schema != "self_test_minimal_manifest_v1"
        if enforce_pinned and (
            m_schema != prod_schema or sha256_hex(raw_m) != pinned_digest
        ):
            violations.append(
                CheckViolation(
                    "manifest_sha256",
                    mrel,
                    1,
                    f"Manifest digest or schema mismatch on {manifest_name}: got {sha256_hex(raw_m)}, expected {pinned_digest}",
                )
            )

        files_list = manifest.get("files")
        if not isinstance(files_list, list) or len(files_list) < 1:
            violations.append(
                CheckViolation("manifest_sha256", mrel, 1, "Manifest files list missing or empty")
            )
            continue

        for entry in files_list:
            if not isinstance(entry, dict) or not isinstance(entry.get("relative_path"), str):
                violations.append(CheckViolation("manifest_sha256", mrel, 1, "Invalid manifest file entry"))
                continue
            rel_entry = entry["relative_path"]
            ok_conf, resolved_f, norm_rel = check_confined_path(repo_resolved, current_manifest_path(rel_entry), repo_resolved)
            if not ok_conf or resolved_f is None or not resolved_f.is_file():
                violations.append(
                    CheckViolation(
                        "manifest_sha256",
                        mrel,
                        1,
                        f"Missing or unconfined manifest entry: {rel_entry}",
                    )
                )
                continue
            f_raw = resolved_f.read_bytes()
            counts["manifest_files_checked"] += 1
            if len(f_raw) != entry.get("bytes"):
                violations.append(
                    CheckViolation(
                        "manifest_sha256",
                        norm_rel,
                        1,
                        f"Byte count mismatch: got {len(f_raw)}, expected {entry.get('bytes')}",
                    )
                )
            if sha256_hex(f_raw) != entry.get("sha256"):
                violations.append(
                    CheckViolation(
                        "manifest_sha256",
                        norm_rel,
                        1,
                        f"SHA-256 mismatch on frozen source {norm_rel}",
                    )
                )
            if (entry.get("eol") == "LF" or entry.get("crlf_count") == 0) and b"\r" in f_raw:
                violations.append(
                    CheckViolation("manifest_sha256", norm_rel, 1, "CRLF found in LF-pinned source")
                )
            if entry.get("trailing_lf") and not f_raw.endswith(b"\n"):
                violations.append(
                    CheckViolation("manifest_sha256", norm_rel, 1, "Missing trailing LF in source")
                )

        records = manifest.get("verbatim_essays", [])
        if not isinstance(records, list) or any(not isinstance(row, dict) for row in records):
            violations.append(CheckViolation("manifest_sha256", mrel, 1, "Invalid verbatim_essays list"))
            records = []
        for ve in records:
            f_rel = ve.get("folded_rel")
            f_meta = ve.get("folded")
            if isinstance(f_rel, str) and isinstance(f_meta, dict):
                ok_c, res_v, n_rel = check_confined_path(repo_resolved, current_manifest_path(f_rel), repo_resolved)
                if not ok_c or res_v is None or not res_v.is_file():
                    violations.append(
                        CheckViolation("manifest_sha256", mrel, 1, f"Missing folded source {f_rel}")
                    )
                else:
                    v_raw = res_v.read_bytes()
                    if len(v_raw) != f_meta.get("bytes") or sha256_hex(v_raw) != f_meta.get("sha256"):
                        violations.append(
                            CheckViolation(
                                "manifest_sha256",
                                n_rel,
                                1,
                                f"Folded verbatim essay drift on {n_rel}",
                            )
                        )

        records = manifest.get("authored_sources", [])
        if not isinstance(records, list) or any(not isinstance(row, dict) for row in records):
            violations.append(CheckViolation("manifest_sha256", mrel, 1, "Invalid authored_sources list"))
            records = []
        for auth in records:
            a_rel = auth.get("rel")
            if isinstance(a_rel, str):
                ok_c, res_a, n_rel = check_confined_path(repo_resolved, current_manifest_path(a_rel), repo_resolved)
                if not ok_c or res_a is None or not res_a.is_file():
                    violations.append(
                        CheckViolation("manifest_sha256", mrel, 1, f"Missing authored source {a_rel}")
                    )
                else:
                    a_raw = res_a.read_bytes()
                    if len(a_raw) != auth.get("bytes") or sha256_hex(a_raw) != auth.get("sha256"):
                        violations.append(
                            CheckViolation(
                                "manifest_sha256",
                                n_rel,
                                1,
                                f"Authored source drift on {n_rel}",
                            )
                        )

    # Pinned core & WDE artifacts
    ssc_path = repo_resolved.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean")
    if (
        repo_resolved.joinpath("fm", "lean", "Math", "Computation").is_dir()
        or repo_resolved.joinpath(".git").exists()
        or ssc_path.exists()
    ):
        ssc_rel = "fm/lean/Math/Computation/SignedSumCount.lean"
        if not ssc_path.is_file():
            violations.append(
                CheckViolation("pinned_artifact", ssc_rel, 0, "Missing pinned SignedSumCount.lean")
            )
        else:
            counts["pinned_artifacts_checked"] += 1
            if sha256_hex(ssc_path.read_bytes()) != PINNED_SIGNED_SUM_COUNT_LEAN:
                violations.append(
                    CheckViolation(
                        "pinned_artifact",
                        ssc_rel,
                        1,
                        "SHA-256 drift on byte-pinned SignedSumCount.lean",
                    )
                )

    wde_dir = repo_resolved.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "witnessed_difference_erasure")
    wde_bundle_path = wde_dir.joinpath("evidence_packets_sources.md")
    if wde_dir.is_dir() or repo_resolved.joinpath(".git").exists() or wde_bundle_path.exists():
        wde_rel = "atlas/papers/007_computation_and_information/000_aleph_to_computation/witnessed_difference_erasure/evidence_packets_sources.md"
        w_raw = b""
        if not wde_bundle_path.is_file():
            violations.append(
                CheckViolation("pinned_artifact", wde_rel, 0, "Missing pinned review_bridges_receipt.json section")
            )
        else:
            import wde_bundle

            try:
                w_raw = wde_bundle.extract(wde_bundle_path.read_bytes(), wde_bundle.RECEIPT_REL)
            except (KeyError, ValueError) as exc:
                violations.append(
                    CheckViolation("pinned_artifact", wde_rel, 0, f"Missing pinned review_bridges_receipt.json section: {exc}")
                )
        if w_raw:
            counts["pinned_artifacts_checked"] += 1
            try:
                parse_json_strict_no_floats(w_raw)
            except (UnicodeDecodeError, ValueError) as exc:
                violations.append(CheckViolation("json_no_float", wde_rel, 1, str(exc)))
            if sha256_hex(w_raw) != PINNED_WDE_REVIEW_RECEIPT:
                violations.append(
                    CheckViolation(
                        "pinned_artifact",
                        wde_rel,
                        1,
                        "SHA-256 drift on byte-pinned review_bridges_receipt.json",
                    )
                )

    evidence_dir = pkg_dir.parent.joinpath("docs", "evidence")
    if evidence_dir.is_dir():
        for jpath in sorted(evidence_dir.glob("*.json")):
            jrel = rel_posix_of(jpath, repo_resolved)
            jraw = jpath.read_bytes()
            counts["evidence_jsons_checked"] += 1
            if jpath.name != "cleanup_ledger.json" and (
                b"\r" in jraw or not jraw.endswith(b"\n")
            ):
                violations.append(
                    CheckViolation("json_no_float", jrel, 1, "CR byte or missing trailing LF in JSON")
                )
            try:
                parse_json_strict_no_floats(jraw)
            except (UnicodeDecodeError, ValueError) as exc:
                violations.append(CheckViolation("json_no_float", jrel, 1, str(exc)))


# ---------------------------------------------------------------------------
# Check (b): Unconditional Live Receipt Parity & Receipt Lower-Bound Triples
# ---------------------------------------------------------------------------


def _compute_expected_replay_bytes(worker_path: Path) -> bytes:
    if worker_path.suffix != ".py" or worker_path.is_symlink() or not worker_path.is_file():
        raise ImportError(f"replay worker must be a .py file: {worker_path}")
    w_raw = worker_path.read_bytes()
    digest = sha256_hex(w_raw)
    cached = _REPLAY_BYTES_CACHE.get(digest)
    if cached is not None:
        return cached
    mod_name = f"_m4_replay_worker_{digest[:12]}"
    loader = importlib.machinery.SourceFileLoader(mod_name, str(worker_path))
    spec = importlib.util.spec_from_loader(mod_name, loader)
    if spec is None:
        raise ImportError(f"Unable to load replay worker {worker_path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = module
    try:
        exec(loader.source_to_code(w_raw, str(worker_path)), module.__dict__)
        if sha256_hex(worker_path.read_bytes()) != digest:
            raise ImportError(f"replay worker bytes changed during load: {worker_path}")
        rendered = module.render_json(module.build_receipt())
        out_bytes = rendered.encode("utf-8")
    finally:
        sys.modules.pop(mod_name, None)
    _REPLAY_BYTES_CACHE[digest] = out_bytes
    return out_bytes


def check_live_receipt_parity(
    repo_root: Path, violations: list[CheckViolation], counts: dict[str, int]
) -> None:
    repo_resolved = repo_root.resolve()
    pkg_dir = repo_resolved.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers")
    replay_py = pkg_dir.parent.joinpath("code", "signed_tensor_reframing_replay.py")
    receipt_json = pkg_dir.parent.joinpath("docs", "evidence", "signed_tensor_reframing_receipt.json")
    rrel = "atlas/papers/007_computation_and_information/000_aleph_to_computation/docs/evidence/signed_tensor_reframing_receipt.json"

    if not receipt_json.is_file():
        violations.append(
            CheckViolation(
                "receipt_parity",
                rrel,
                0,
                "Missing required evidence/signed_tensor_reframing_receipt.json",
            )
        )
        return

    if not replay_py.is_file():
        violations.append(
            CheckViolation(
                "receipt_parity",
                "atlas/papers/007_computation_and_information/000_aleph_to_computation/code/signed_tensor_reframing_replay.py",
                0,
                "Missing required signed_tensor_reframing_replay.py for receipt parity check",
            )
        )
        return
    worker_path = replay_py

    raw_r = receipt_json.read_bytes()
    counts["live_receipts_checked"] += 1
    if b"\r" in raw_r or not raw_r.endswith(b"\n"):
        violations.append(
            CheckViolation("receipt_parity", rrel, 1, "CR byte or missing trailing LF in receipt")
        )

    try:
        parsed_r = parse_json_strict_no_floats(raw_r)
        if not isinstance(parsed_r, dict):
            raise ValueError("Expected a receipt object")
    except (UnicodeDecodeError, ValueError) as exc:
        violations.append(CheckViolation("receipt_parity", rrel, 1, f"Malformed receipt JSON: {exc}"))
        return

    try:
        expected_bytes = _compute_expected_replay_bytes(worker_path)
    except Exception as exc:
        violations.append(
            CheckViolation("receipt_parity", rrel, 1, f"Replay worker execution failed: {exc}")
        )
        return

    if raw_r != expected_bytes:
        violations.append(
            CheckViolation(
                "receipt_parity",
                rrel,
                1,
                "Receipt bytes do not match live signed_tensor_reframing_replay recomputation",
            )
        )

    for label in (
        "nonneg_rank_obstruction",
        "nonneg_rank_obstruction.scope",
        "party_pseudometric_witnesses.hub_wire_lower_bound",
        "certificates.obstruction_cert",
        "certificates.single_tree_obstruction_cert",
    ):
        d_obj: Any = parsed_r
        for key in label.split("."):
            d_obj = d_obj.get(key) if isinstance(d_obj, dict) else None
        if not isinstance(d_obj, dict):
            violations.append(
                CheckViolation(
                    "lower_bound_triple",
                    rrel,
                    1,
                    f"Missing lower-bound block {label} in receipt",
                )
            )
            continue
        for req_k in ("task", "comparison_class", "cost_measure"):
            val = d_obj.get(req_k)
            if not isinstance(val, str) or not val.strip():
                violations.append(
                    CheckViolation(
                        "lower_bound_triple",
                        rrel,
                        1,
                        f"Missing non-empty {req_k!r} in receipt block {label}",
                    )
                )


# ---------------------------------------------------------------------------
# Check (c): paper.md <-> paper_claim_ledger.md U0C-* Bijection & Pointers
# ---------------------------------------------------------------------------


def split_md_table_row(line: str) -> list[str]:
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith(r"\|"):
        s = s[:-1]

    cells: list[str] = []
    cur: list[str] = []
    i = 0
    n = len(s)
    in_code = False
    code_ticks = 0
    in_math = False

    while i < n:
        ch = s[i]
        if ch == "\\" and i + 1 < n:
            cur.append(ch)
            cur.append(s[i + 1])
            i += 2
            continue
        if not in_math and ch == "`":
            run = 1
            while i + run < n and s[i + run] == "`":
                run += 1
            if not in_code:
                in_code = True
                code_ticks = run
            elif run == code_ticks:
                in_code = False
                code_ticks = 0
            cur.append("`" * run)
            i += run
            continue
        if not in_code and ch == "$":
            in_math = not in_math
            cur.append(ch)
            i += 1
            continue
        if ch == "|" and not in_code and not in_math:
            cells.append("".join(cur).strip())
            cur = []
            i += 1
            continue
        cur.append(ch)
        i += 1
    cells.append("".join(cur).strip())
    return cells


def check_claim_bijection(
    repo_root: Path, violations: list[CheckViolation], counts: dict[str, int], *, fixture: bool = False
) -> None:
    repo_resolved = repo_root.resolve()
    pkg_dir = repo_resolved.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers")
    paper_path = pkg_dir.joinpath("from_u0_to_computation_paper.md")
    ledger_path = pkg_dir.joinpath("from_u0_to_computation_paper_claim_ledger.md")
    prel = "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_u0_to_computation_paper.md"
    lrel = "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_u0_to_computation_paper_claim_ledger.md"

    if not paper_path.is_file():
        violations.append(CheckViolation("claim_bijection", prel, 0, "Missing from_u0_to_computation_paper.md"))
        return
    if not ledger_path.is_file():
        violations.append(
            CheckViolation("claim_bijection", lrel, 0, "Missing from_u0_to_computation_paper_claim_ledger.md")
        )
        return

    paper_lines = paper_path.read_text(encoding="utf-8").splitlines()
    paper_nf = blank_fenced_code_keep_lines(paper_lines)
    paper_nf_text = "\n".join(paper_nf)

    paper_sections: set[str] = set()
    section = ""
    reframing_in_section = False
    for pline in paper_nf:
        m = _SEC_HEADING_NUM_RE.match(pline)
        if m:
            section = m.group(1)
            paper_sections.add(section)
        if (section == "4.9" or section.startswith("4.9.")) and "U0C-41" in _U0C_ANY_ID_RE.findall(pline):
            reframing_in_section = True
    if not fixture and not reframing_in_section:
        violations.append(CheckViolation("claim_bijection", prel, 1, "Missing U0C-41 in section 4.9"))

    ledger_lines = ledger_path.read_text(encoding="utf-8").splitlines()
    ledger_nf = blank_fenced_code_keep_lines(ledger_lines)

    header_found = False
    rows: list[tuple[int, list[str]]] = []
    for lno, lline in enumerate(ledger_nf, start=1):
        stripped = lline.strip()
        if not stripped.startswith("|"):
            continue
        cells = split_md_table_row(stripped)
        if not header_found:
            if cells == EXPECTED_LEDGER_HEADERS:
                header_found = True
            continue
        if all(_TABLE_SEP_CELL_RE.match(c) for c in cells):
            continue
        rows.append((lno, cells))

    if not header_found or not rows:
        violations.append(
            CheckViolation(
                "claim_bijection",
                lrel,
                1,
                "Missing expected 7-column U0C-* claim table header or rows",
            )
        )
        return

    ledger_ids: list[str] = []
    seen_ids: set[str] = set()
    row_by_id: dict[str, tuple[int, list[str]]] = {}

    for lno, cells in rows:
        if len(cells) != 7:
            violations.append(
                CheckViolation(
                    "claim_bijection",
                    lrel,
                    lno,
                    f"Expected 7 table columns, got {len(cells)}",
                )
            )
            continue
        cid = cells[0].strip("`").strip()
        m_id = _U0C_ROW_ID_RE.match(cid)
        if not m_id:
            violations.append(
                CheckViolation("claim_bijection", lrel, lno, f"Invalid Claim ID cell: {cells[0]!r}")
            )
            continue
        if cid in seen_ids:
            violations.append(
                CheckViolation("claim_bijection", lrel, lno, f"Duplicate Claim ID {cid}")
            )
        seen_ids.add(cid)
        ledger_ids.append(cid)
        row_by_id[cid] = (lno, cells)
        counts["claims_checked"] += 1

        for col_idx, col_name in (
            (1, "Section"),
            (2, "Claim Summary"),
            (3, "Status"),
            (5, "Formal / Executable Witness"),
            (6, "Axioms / Checks"),
        ):
            cval = cells[col_idx].strip()
            if _normalize_placeholder_token(cval) in PLACEHOLDER_CELL_VALUES:
                violations.append(
                    CheckViolation(
                        "claim_bijection",
                        lrel,
                        lno,
                        f"Empty or placeholder {col_name} cell on {cid}: {cval!r}",
                    )
                )

        status_cell = cells[3]
        if not any(re.search(rf"(?<![\w-]){re.escape(tok)}(?![\w-])", status_cell) for tok in ALLOWED_LEDGER_STATUS_TOKENS):
            violations.append(
                CheckViolation(
                    "claim_bijection",
                    lrel,
                    lno,
                    f"Unrecognized epistemic status on {cid}: {status_cell!r}",
                )
            )

        sec_refs = _SEC_REF_RE.findall(cells[1])
        if not sec_refs:
            violations.append(
                CheckViolation(
                    "claim_bijection",
                    lrel,
                    lno,
                    f"Missing § section reference on {cid}: {cells[1]!r}",
                )
            )
        for sref in sec_refs:
            if sref not in paper_sections:
                violations.append(
                    CheckViolation(
                        "claim_bijection",
                        lrel,
                        lno,
                        f"Claim {cid} references §{sref} absent from paper.md headings",
                    )
                )

    if not fixture:
        row = row_by_id.get("U0C-41")
        if row is None or "4.9" not in _SEC_REF_RE.findall(row[1][1]):
            violations.append(CheckViolation("claim_bijection", lrel, 1, "Missing U0C-41 ledger row for section 4.9"))

    expected_seq = [f"U0C-{idx:02d}" for idx in range(1, len(ledger_ids) + 1)]
    if ledger_ids != expected_seq:
        violations.append(
            CheckViolation(
                "claim_bijection",
                lrel,
                1,
                f"Non-contiguous or out-of-order Claim IDs: got {ledger_ids[:5]}..{ledger_ids[-3:]}",
            )
        )

    ledger_set = set(ledger_ids)
    paper_ids = set(_U0C_ANY_ID_RE.findall(paper_nf_text))

    epath = pkg_dir.joinpath("from_u0_to_computation_paper_change_log.md")
    if epath.is_file():
        erel = rel_posix_of(epath, repo_resolved)
        enf = "\n".join(
            blank_fenced_code_keep_lines(epath.read_text(encoding="utf-8").splitlines())
        )
        for mentioned in sorted(set(_U0C_ANY_ID_RE.findall(enf))):
            if mentioned not in ledger_set:
                violations.append(
                    CheckViolation(
                        "claim_bijection",
                        erel,
                        1,
                        f"Dangling Claim ID {mentioned} absent from paper_claim_ledger.md",
                    )
                )

    for orphan in sorted(paper_ids - ledger_set):
        violations.append(
            CheckViolation(
                "claim_bijection",
                prel,
                1,
                f"Orphan Claim ID {orphan} in paper.md absent from paper_claim_ledger.md",
            )
        )

    early_ids = {f"U0C-{idx:02d}" for idx in range(1, 40)}
    strict_inline_mode = len(ledger_ids) < 40 or len(paper_ids & early_ids) >= 20
    if strict_inline_mode:
        for missing_id in sorted(ledger_set - paper_ids):
            lno = row_by_id[missing_id][0]
            violations.append(
                CheckViolation(
                    "claim_bijection",
                    lrel,
                    lno,
                    f"Claim ID {missing_id} in ledger is missing from paper.md",
                )
            )
    else:
        for cid in ledger_ids:
            num = int(cid.split("-")[1])
            lno, cells = row_by_id[cid]
            if cid in ("U0C-15", "U0C-40") or num >= 41:
                if cid not in paper_ids:
                    violations.append(
                        CheckViolation(
                            "claim_bijection",
                            lrel,
                            lno,
                            f"Required inline Claim ID {cid} is missing from paper.md",
                        )
                    )
            elif cid not in paper_ids:
                combined = f"{cells[2]} {cells[4]} {cells[5]}"
                backtick_tokens = [
                    tok for tok in _BACKTICK_SPAN_TOKEN_RE.findall(combined) if tok.strip()
                ]
                candidates: list[str] = []
                for tok in backtick_tokens:
                    candidates.append(tok)
                    base_part = tok.rsplit(".", 1)[-1].rsplit("/", 1)[-1]
                    if len(base_part) >= 3:
                        candidates.append(base_part)
                if not any(cand in paper_nf_text for cand in candidates):
                    violations.append(
                        CheckViolation(
                            "claim_bijection",
                            lrel,
                            lno,
                            f"Claim {cid} has neither inline ID nor witness anchor in paper.md",
                        )
                    )


# ---------------------------------------------------------------------------
# Check (d): Markdown Links, Heading Anchors, Line Spans, & PR #611 Refusal
# ---------------------------------------------------------------------------


_REF_LINK_LABEL_ONLY_RE = re.compile(r"^ {0,3}\[([^\[\]\n]+)\]:\s*(.*)$")
_HTML_ANCHOR_RE = re.compile(r"""<a\s+[^>]*(?:id|name)\s*=\s*["']([^"']+)["']""", re.IGNORECASE)
_ATX_HEADING_RE = re.compile(r"^#{1,6}\s+(.+?)(?:\s+#+)?\s*$")
_HEADING_INLINE_LINK_RE = re.compile(r"\[([^\]]*)\]\([^)]*\)")
_HEADING_HTML_TAG_RE = re.compile(r"<[^>]+>")
_HEADING_STRIP_RE = re.compile(r"[^\w -]")


def github_heading_slug(raw_heading: str) -> str:
    cleaned = _HEADING_INLINE_LINK_RE.sub(r"\1", raw_heading)
    cleaned = _HEADING_HTML_TAG_RE.sub("", cleaned)
    cleaned = cleaned.replace("`", "")
    lowered = cleaned.lower().strip()
    stripped = _HEADING_STRIP_RE.sub("", lowered)
    return stripped.replace(" ", "-")


def collect_markdown_anchors(
    md_path: Path, anchor_cache: dict[Path, tuple[set[str], list[tuple[int, str]]]]
) -> tuple[set[str], list[tuple[int, str]]]:
    resolved = md_path.resolve()
    cached = anchor_cache.get(resolved)
    if cached is not None:
        return cached

    lines = resolved.read_text(encoding="utf-8").splitlines()
    nf_lines = blank_fenced_code_keep_lines(strip_yaml_frontmatter_keep_lines(lines))

    anchors: set[str] = set()
    dup_errors: list[tuple[int, str]] = []
    explicit_seen: set[str] = set()
    slug_counts: Counter[str] = Counter()

    for lno, line in enumerate(nf_lines, start=1):
        masked = mask_inline_code_spans(line)
        for m_a in _HTML_ANCHOR_RE.finditer(masked):
            aid = m_a.group(1).strip()
            if aid in explicit_seen:
                dup_errors.append((lno, f"Duplicate explicit HTML anchor {aid!r}"))
            explicit_seen.add(aid)
            anchors.add(aid)

        m_h = _ATX_HEADING_RE.match(line)
        if m_h:
            base_slug = github_heading_slug(m_h.group(1))
            if base_slug:
                cnt = slug_counts[base_slug]
                slug_counts[base_slug] += 1
                slug = base_slug if cnt == 0 else f"{base_slug}-{cnt}"
                anchors.add(slug)

    res = (anchors, dup_errors)
    anchor_cache[resolved] = res
    return res


def _parse_ref_def_dest(rest: str) -> str | None:
    s = rest.strip()
    if not s:
        return None
    if s.startswith("<"):
        buf: list[str] = []
        idx = 1
        while idx < len(s):
            ch = s[idx]
            if ch == "\\" and idx + 1 < len(s):
                buf.append(s[idx + 1])
                idx += 2
                continue
            if ch == ">":
                return "".join(buf)
            if ch == "<":
                return None
            buf.append(ch)
            idx += 1
        return None
    end = 0
    while end < len(s) and s[end] not in (" ", "\t"):
        if s[end] == "\\" and end + 1 < len(s):
            end += 2
            continue
        end += 1
    return s[:end] if end > 0 else None


def _parse_inline_link_dest_after_open_paren(line: str, open_paren_idx: int) -> tuple[str, int] | None:
    """Parse (...) destination after '(' supporting <...> and balanced (...) plus optional title."""
    n = len(line)
    k = open_paren_idx + 1
    while k < n and line[k] in (" ", "\t"):
        k += 1
    if k >= n:
        return None
    if line[k] == ")":
        return "", k + 1

    dest: str
    m: int
    if line[k] == "<":
        dest_chars: list[str] = []
        m = k + 1
        closed_angle = False
        while m < n:
            ch = line[m]
            if ch == "\\" and m + 1 < n:
                dest_chars.append(line[m + 1])
                m += 2
                continue
            if ch == ">":
                closed_angle = True
                m += 1
                break
            if ch == "<":
                return None
            dest_chars.append(ch)
            m += 1
        if not closed_angle:
            return None
        dest = "".join(dest_chars)
    else:
        dest_start = k
        m = k
        paren_depth = 0
        while m < n:
            ch = line[m]
            if ch == "\\" and m + 1 < n:
                m += 2
                continue
            if ch in (" ", "\t"):
                break
            if ch == "(":
                paren_depth += 1
                m += 1
                continue
            if ch == ")":
                if paren_depth == 0:
                    break
                paren_depth -= 1
                m += 1
                continue
            m += 1
        if paren_depth != 0:
            return None
        dest = line[dest_start:m]

    had_ws = False
    while m < n and line[m] in (" ", "\t"):
        had_ws = True
        m += 1
    if m < n and line[m] == ")":
        return dest, m + 1
    if not had_ws or m >= n or line[m] not in ('"', "'", "("):
        return None

    close_q = ")" if line[m] == "(" else line[m]
    m += 1
    closed_title = False
    while m < n:
        ch = line[m]
        if ch == "\\" and m + 1 < n:
            m += 2
            continue
        if ch == close_q:
            closed_title = True
            m += 1
            break
        m += 1
    if not closed_title:
        return None
    while m < n and line[m] in (" ", "\t"):
        m += 1
    if m < n and line[m] == ")":
        return dest, m + 1
    return None


def _scan_inline_links_in_segment(lno: int, segment: str, out: list[tuple[int, str]]) -> None:
    i = 0
    n = len(segment)
    while i < n:
        ch = segment[i]
        if ch == "\\" and i + 1 < n:
            i += 2
            continue
        if ch == "`":
            run = 1
            while i + run < n and segment[i + run] == "`":
                run += 1
            j = i + run
            closed = -1
            while j < n:
                if segment[j] == "`":
                    c_run = 1
                    while j + c_run < n and segment[j + c_run] == "`":
                        c_run += 1
                    if c_run == run:
                        closed = j + c_run
                        break
                    j += c_run
                else:
                    j += 1
            i = closed if closed >= 0 else i + run
            continue

        if ch == "!" and i + 1 < n and segment[i + 1] == "[":
            i += 1
            ch = "["

        if ch == "[":
            j = i + 1
            b_depth = 1
            while j < n and b_depth > 0:
                cj = segment[j]
                if cj == "\\" and j + 1 < n:
                    j += 2
                    continue
                if cj == "`":
                    r_len = 1
                    while j + r_len < n and segment[j + r_len] == "`":
                        r_len += 1
                    k_bt = j + r_len
                    bt_end = -1
                    while k_bt < n:
                        if segment[k_bt] == "`":
                            c_len = 1
                            while k_bt + c_len < n and segment[k_bt + c_len] == "`":
                                c_len += 1
                            if c_len == r_len:
                                bt_end = k_bt + c_len
                                break
                            k_bt += c_len
                        else:
                            k_bt += 1
                    j = bt_end if bt_end >= 0 else j + r_len
                    continue
                if cj == "[":
                    b_depth += 1
                elif cj == "]":
                    b_depth -= 1
                j += 1

            if b_depth == 0 and j < n and segment[j] == "(":
                parsed_dest = _parse_inline_link_dest_after_open_paren(segment, j)
                if parsed_dest is not None:
                    dest_str, after_paren = parsed_dest
                    inner_label = segment[i + 1 : j - 1]
                    if "[" in inner_label:
                        _scan_inline_links_in_segment(lno, inner_label, out)
                    out.append((lno, dest_str))
                    i = after_paren
                    continue
        i += 1


def extract_markdown_links(lines: list[str]) -> list[tuple[int, str]]:
    nf_lines = blank_fenced_code_keep_lines(strip_yaml_frontmatter_keep_lines(lines))
    extracted: list[tuple[int, str]] = []
    idx = 0
    total = len(nf_lines)
    while idx < total:
        lno = idx + 1
        line = nf_lines[idx]
        m_ref = _REF_LINK_LABEL_ONLY_RE.match(line)
        if m_ref:
            tail = m_ref.group(2)
            if tail.strip():
                dest = _parse_ref_def_dest(tail)
                if dest is not None:
                    extracted.append((lno, dest))
                    idx += 1
                    continue
            elif idx + 1 < total:
                nxt_line = nf_lines[idx + 1]
                nxt_s = nxt_line.strip()
                if nxt_s and not nxt_s.startswith(("#", ">", "[", "-", "*")):
                    dest_next = _parse_ref_def_dest(nxt_s)
                    if dest_next is not None:
                        extracted.append((idx + 2, dest_next))
                        idx += 2
                        continue
        _scan_inline_links_in_segment(lno, line, extracted)
        idx += 1
    return extracted


def validate_markdown_file_links(
    md_path: Path,
    repo_root_resolved: Path,
    anchor_cache: dict[Path, tuple[set[str], list[tuple[int, str]]]],
    violations: list[CheckViolation],
    counts: dict[str, int],
    require_target_exists: bool = True,
) -> None:
    mrel = rel_posix_of(md_path, repo_root_resolved)
    _, self_dups = collect_markdown_anchors(md_path, anchor_cache)
    for dlno, dmsg in self_dups:
        violations.append(CheckViolation("markdown_link", mrel, dlno, dmsg))

    lines = md_path.read_text(encoding="utf-8").splitlines()
    for lno, raw_href in extract_markdown_links(lines):
        if raw_href.startswith(("https://", "http://", "mailto:")):
            continue
        counts["links_checked"] += 1
        if raw_href == "":
            violations.append(
                CheckViolation("markdown_link", mrel, lno, "Empty link destination ()")
            )
            continue
        decoded = unquote(raw_href)
        raw_path, sep, fragment = decoded.partition("#")

        if raw_path == "":
            resolved_target = md_path.resolve()
            target_rel = mrel
        else:
            ok_c, hit_pr611, maybe_target, info_or_rel = _walk_confined_path(
                md_path.parent, raw_path, repo_root_resolved, require_exists=require_target_exists
            )
            if hit_pr611:
                violations.append(
                    CheckViolation(
                        "pr611_link",
                        mrel,
                        lno,
                        f"Forbidden link into PR #611 path: {raw_href}",
                    )
                )
                continue
            if not ok_c or maybe_target is None:
                violations.append(CheckViolation("markdown_link", mrel, lno, info_or_rel))
                continue
            resolved_target = maybe_target
            target_rel = info_or_rel
            if target_rel not in RELOCATED_PATHS and is_pr611_forbidden_rel(target_rel):
                violations.append(
                    CheckViolation(
                        "pr611_link",
                        mrel,
                        lno,
                        f"Forbidden link into PR #611 path: {raw_href}",
                    )
                )
                continue
            if not resolved_target.exists():
                if require_target_exists:
                    violations.append(
                        CheckViolation(
                            "markdown_link",
                            mrel,
                            lno,
                            f"Broken relative link target does not exist: {raw_href}",
                        )
                    )
                continue

        if sep == "#":
            if fragment == "":
                violations.append(
                    CheckViolation("markdown_link", mrel, lno, f"Empty # fragment in {raw_href}")
                )
                continue
            if fragment.startswith("L") and len(fragment) >= 2 and fragment[1].isdigit():
                m_span = _LINE_SPAN_FRAG_RE.match(fragment)
                if not m_span or not resolved_target.is_file():
                    violations.append(
                        CheckViolation(
                            "markdown_link",
                            mrel,
                            lno,
                            f"Malformed line-span fragment #{fragment} in {raw_href}",
                        )
                    )
                    continue
                start_ln = int(m_span.group(1))
                end_ln = int(m_span.group(2)) if m_span.group(2) is not None else start_ln
                total_lns = len(resolved_target.read_bytes().splitlines())
                if not (1 <= start_ln <= end_ln <= total_lns):
                    violations.append(
                        CheckViolation(
                            "markdown_link",
                            mrel,
                            lno,
                            f"Line-span #{fragment} out of bounds (1..{total_lns}) on {target_rel}",
                        )
                    )
            else:
                if not resolved_target.is_file() or resolved_target.suffix.lower() != ".md":
                    violations.append(
                        CheckViolation(
                            "markdown_link",
                            mrel,
                            lno,
                            f"Heading anchor #{fragment} only valid on .md files: {raw_href}",
                        )
                    )
                    continue
                valid_anchors, _ = collect_markdown_anchors(resolved_target, anchor_cache)
                if fragment not in valid_anchors:
                    violations.append(
                        CheckViolation(
                            "markdown_link",
                            mrel,
                            lno,
                            f"Missing heading anchor #{fragment} in {target_rel}",
                        )
                    )


# ---------------------------------------------------------------------------
# Check (e): Five-Field Claim Card Headers & Countermodel / Obstructs
# ---------------------------------------------------------------------------


_CARD_HEADING_RE = re.compile(r"^(DER|OWE|IMG|TFQ)-(\d+):\s+\S", re.IGNORECASE)
_CARD_FIELD_RE = re.compile(r"^\s*(?:[-*]\s+)?\*\*([^*]+?)\*\*\s*:?\s+(.+)$")
_WITNESS_SPLIT_RE = re.compile(r"(?<=[.!?])\s+(?=\*{0,2}(?:countermodel|obstructs):?\*{0,2}:?\s)", re.IGNORECASE)
_WITNESS_HEAD_RE = re.compile(r"^\*{0,2}(countermodel|obstructs):?\*{0,2}:?\s+(.+)$", re.IGNORECASE)
_STRICT_CARD_WITNESS_SPLIT_RE = re.compile(
    r"(?<=[.!?])\s+(?=(?:countermodel|obstructs):)", re.IGNORECASE
)
_STRICT_CARD_WITNESS_HEAD_RE = re.compile(r"^(countermodel|obstructs):\s+(.+)$", re.IGNORECASE)


def _split_markdown_sections(lines: list[str], heading_re: re.Pattern[str]) -> list[tuple[int, str, list[tuple[int, str]]]]:
    nf_lines = blank_fenced_code_keep_lines(strip_yaml_frontmatter_keep_lines(lines))
    sections: list[tuple[int, str, list[tuple[int, str]]]] = []
    cur_head_line = 0
    cur_title = ""
    cur_body: list[tuple[int, str]] = []
    in_math_block = False

    for lno, (raw_ln, nf_ln) in enumerate(zip(lines, nf_lines), start=1):
        if nf_ln == "" and raw_ln.strip() != "":
            continue
        if nf_ln.strip().startswith("$$") and nf_ln.strip().count("$$") == 1:
            in_math_block = not in_math_block
            continue
        if in_math_block:
            continue
        m_h = heading_re.match(nf_ln)
        if m_h:
            if cur_head_line > 0:
                sections.append((cur_head_line, cur_title, cur_body))
            cur_head_line = lno
            cur_title = m_h.group(1).strip()
            cur_body = []
        elif cur_head_line > 0:
            cur_body.append((lno, nf_ln))

    if cur_head_line > 0:
        sections.append((cur_head_line, cur_title, cur_body))
    return sections


_STRICT_WITNESS_MARKER_RE = re.compile(
    r"(?:^|(?<=[.!?])\s+)(countermodel|obstructs):\s+", re.IGNORECASE
)
_FLEX_WITNESS_MARKER_RE = re.compile(
    r"(?:^|(?<=[.!?])\s+)\*{0,2}(countermodel|obstructs):?\*{0,2}:?\s+", re.IGNORECASE
)


def _validate_card_section_fields(
    rel_path: str,
    head_line: int,
    body_lines: list[tuple[int, str]],
    strict_unitalicized_witness: bool,
    violations: list[CheckViolation],
) -> None:
    fields: list[tuple[int, str, str]] = []
    started = False
    for lno, bline in body_lines:
        if not bline.strip():
            if started and len(fields) == len(CARD_FIELDS):
                break
            continue
        m_f = _CARD_FIELD_RE.match(bline)
        if m_f:
            started = True
            norm_fname = m_f.group(1).strip().rstrip(":").strip()
            fields.append((lno, norm_fname, m_f.group(2).strip()))
        elif started:
            break
        else:
            break

    field_names = tuple(f[1] for f in fields)
    if field_names != CARD_FIELDS:
        violations.append(
            CheckViolation(
                "five_field_card",
                rel_path,
                head_line,
                f"Expected exact 5 card fields {CARD_FIELDS}, got {field_names}",
            )
        )
        return

    for flno, fname, fbody in fields:
        if _normalize_placeholder_token(fbody) in PLACEHOLDER_CELL_VALUES:
            violations.append(
                CheckViolation(
                    "five_field_card",
                    rel_path,
                    flno,
                    f"Empty or placeholder five-field body on {fname!r}",
                )
            )

    ce_lno, _, ce_body = fields[3]
    ce_stripped = ce_body.strip()
    ce_masked = mask_inline_code_spans(ce_stripped)
    marker_re = (
        _STRICT_WITNESS_MARKER_RE if strict_unitalicized_witness else _FLEX_WITNESS_MARKER_RE
    )
    matches = list(marker_re.finditer(ce_masked))

    found_kinds: dict[str, str] = {}
    for idx, m_w in enumerate(matches):
        kind = m_w.group(1).lower()
        val_start = m_w.end()
        val_end = matches[idx + 1].start() if idx + 1 < len(matches) else len(ce_stripped)
        wtext = ce_stripped[val_start:val_end].strip()
        if wtext and _normalize_placeholder_token(wtext) not in PLACEHOLDER_CELL_VALUES:
            found_kinds[kind] = wtext

    for req_w in ("countermodel", "obstructs"):
        if req_w not in found_kinds:
            violations.append(
                CheckViolation(
                    "five_field_card",
                    rel_path,
                    ce_lno,
                    f"Missing required {req_w + ':'!r} witness in Counterexamples / Excluded Scope",
                )
            )


def check_five_field_cards(
    repo_root: Path, violations: list[CheckViolation], counts: dict[str, int], *, fixture: bool = False
) -> None:
    repo_resolved = repo_root.resolve()
    dag_nodes_set: set[str] = set()
    dag_json = repo_resolved.joinpath("dag", "derivation_dag.json")
    try:
        dag_obj = parse_json_strict_no_floats(dag_json.read_bytes())
        if not isinstance(dag_obj, dict) or not isinstance(dag_obj.get("nodes"), list):
            raise ValueError("Expected a nodes list")
        for node in dag_obj["nodes"]:
            if not isinstance(node, dict) or not isinstance(node.get("id"), str) or not node["id"]:
                raise ValueError("Invalid node identifier")
            dag_nodes_set.add(node["id"].upper())
    except (OSError, ValueError) as exc:
        violations.append(CheckViolation("five_field_card", "dag/derivation_dag.json", 1, str(exc)))

    der29_dir = repo_resolved.joinpath("dag", "derivations", "29_computation")
    tensor_card = der29_dir.joinpath("der_signed_tensor_crossing_note.md")
    if not fixture and not tensor_card.is_file():
        violations.append(CheckViolation(
            "five_field_card", rel_posix_of(tensor_card, repo_resolved), 1, "Missing DER-193 signed tensor companion card"
        ))
    if der29_dir.is_dir():
        for card_path in sorted(der29_dir.glob("der_*.md")):
            if card_path.name in LEGACY_DER29_FILES:
                continue
            crel = rel_posix_of(card_path, repo_resolved)
            lines = card_path.read_text(encoding="utf-8").splitlines()
            sections = _split_markdown_sections(lines, _CARD_H1_TO_H3_RE)
            matched_card_sections = 0
            for h_lno, h_title, body_lns in sections:
                m_ch = _CARD_HEADING_RE.match(h_title)
                if not m_ch:
                    continue
                matched_card_sections += 1
                counts["five_field_cards_checked"] += 1
                norm_id = (
                    f"{m_ch.group(1).upper()}-{int(m_ch.group(2)):02d}"
                    if len(m_ch.group(2)) < 2
                    else f"{m_ch.group(1).upper()}-{m_ch.group(2)}"
                )
                if card_path == tensor_card and norm_id != "DER-193":
                    violations.append(CheckViolation("five_field_card", crel, h_lno, "Expected DER-193 companion heading"))
                if norm_id not in dag_nodes_set:
                    violations.append(
                        CheckViolation(
                            "five_field_card",
                            crel,
                            h_lno,
                            f"Card heading ID {norm_id} not registered in dag/derivation_dag.json",
                        )
                    )
                _validate_card_section_fields(crel, h_lno, body_lns, True, violations)
            if matched_card_sections == 0:
                violations.append(
                    CheckViolation(
                        "five_field_card",
                        crel,
                        1,
                        "Active 29_computation card lacks a '# DER-NNN: Title' five-field section",
                    )
                )

    paper_path = repo_resolved.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md"
    )
    if paper_path.is_file():
        prel = "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_u0_to_computation_paper.md"
        plines = paper_path.read_text(encoding="utf-8").splitlines()
        for h_lno, h_title, body_lns in _split_markdown_sections(plines, _CARD_H1_TO_H6_RE):
            if _PAPER_U0C_CARD_HEAD_RE.match(h_title):
                counts["five_field_cards_checked"] += 1
                _validate_card_section_fields(prel, h_lno, body_lns, False, violations)


# ---------------------------------------------------------------------------
# Check (f): Lower-Bound Triples, Pseudometric, Terms, Hygiene, PR #611, AST
# ---------------------------------------------------------------------------


_PROVE_STEM = "".join(("pro", "v"))
_LB_TRIGGER_RE = re.compile(r"\blower[- ]bounds?\b|\bminimum\b", re.IGNORECASE)
_LB_SKIP_LINE_RE = re.compile(
    rf"\b(?:does|do)\s+\*{{0,2}}not\*{{0,2}}\s+(?:establish|claim|state|yield|give|imply|carry|provide|settle|certify|assert|asserts|derive|supply|{_PROVE_STEM}\w*)\b"
    r"|^\s*[-*]?\s*\*\*Open:?\*\*"
    r"|\bNext tests needed\b"
    r"|LowerBound\.lean"
    r"|CircuitLowerBounds?"
    r"|LowerBoundSpec"
    r"|LowerBoundScope",
    re.IGNORECASE,
)
_LB_TASK_RE = re.compile(
    r"\b(task|evaluat\w*|comput\w*|decid\w*|recogni[sz]\w*|refut\w*|factor\w*|"
    r"realiz\w*|cover\w*|simulat\w*|reconstruct\w*|eliminat\w*|contract\w*|"
    r"count\w*|separat\w*|project\w*|eras\w*|transition\w*|report\s+map|"
    r"assembl\w*|crossing\w*|sat\b|cnf\b|boolean\s+function\w*|identit\w*|optimiz\w*)\b",
    re.IGNORECASE,
)
_LB_CLASS_RE = re.compile(
    r"\b(comparison\s+class|class\w*|models?|circuits?|trees?|\w*deriv\w*|"
    r"dilations?|bijections?|machines?|dfa\b|automata|protocols?|programs?|"
    r"algorithms?|solvers?|matri(?:x|ces)|products?|decompositions?|"
    r"factorizations?|covers?|patches|compilers?|presentations?|networks?|"
    r"formulas?|schedules?|sectors?|encodings?|codes?|tables?|walks?|moves?|cones?|pairs?)\b",
    re.IGNORECASE,
)
_LB_COST_RE = re.compile(
    r"(?:\b(?:dfa|automaton|machine|control|mark|sink|internal|reachable|verifier|memory)\s+states?\b"
    r"|\bstate\s+(?:count|bound|complexity|size|space|number)s?\b"
    r"|\b\d+\s+states\b"
    r"|\b(?:cost\w*|measures?|scores?|sizes?|time|steps?|fuel|depth|width|ranks?|"
    r"sinks?|bits?|entr(?:y|ies)|arit(?:y|ies)|ports?|reads?|quer(?:y|ies)|"
    r"lengths?|weights?|ops\b|operations?|memor(?:y|ies)|branch(?:es)?|"
    r"cardinalit(?:y|ies)|columns?|defects?|cuts?|counts?|peak\w+|total\w+|sums?)\b)",
    re.IGNORECASE,
)


def check_prose_lower_bound_triples(
    md_path: Path, repo_root_resolved: Path, violations: list[CheckViolation]
) -> None:
    mrel = rel_posix_of(md_path, repo_root_resolved)
    lines = md_path.read_text(encoding="utf-8").splitlines()
    nf = blank_fenced_code_keep_lines(strip_yaml_frontmatter_keep_lines(lines))
    n = len(nf)

    for idx, line in enumerate(nf):
        s = line.strip()
        if not s or s.startswith("#") or _TABLE_SEP_LINE_RE.match(s):
            continue
        if not _LB_TRIGGER_RE.search(s):
            continue
        if _LB_SKIP_LINE_RE.search(s):
            continue

        ctx_parts = [s]
        if idx > 0 and nf[idx - 1].strip() and not nf[idx - 1].lstrip().startswith("#"):
            ctx_parts.insert(0, nf[idx - 1].strip())
        if idx + 1 < n and nf[idx + 1].strip() and not nf[idx + 1].lstrip().startswith("#"):
            ctx_parts.append(nf[idx + 1].strip())
        ctx = _LB_TRIGGER_RE.sub(" ", " ".join(ctx_parts))

        has_task = bool(_LB_TASK_RE.search(ctx))
        has_cls = bool(_LB_CLASS_RE.search(ctx))
        has_cost = bool(_LB_COST_RE.search(ctx))
        if not (has_task and has_cls and has_cost):
            missing = [
                lbl
                for lbl, ok in (
                    ("task", has_task),
                    ("comparison_class", has_cls),
                    ("cost_measure", has_cost),
                )
                if not ok
            ]
            violations.append(
                CheckViolation(
                    "lower_bound_triple",
                    mrel,
                    idx + 1,
                    f"Lower-bound/minimum claim missing {missing}: {s[:120]}",
                )
            )


_PM_ZERO_DIST_RE = re.compile(
    r"(?:\bd(?:_[{\w\\]+)?\s*\([^)\n]+\)\s*=\s*0(?:\s*/\s*1)?\b"
    r"|\bdist(?:_[{\w\\]+)?\s*\([^)\n]+\)\s*=\s*0(?:\s*/\s*1)?\b"
    r"|\b(?:zero|vanishing)\s+(?:party\s+|pseudometric\s+)?distance\b"
    r"|\bdistance\s+zero\b)",
    re.IGNORECASE,
)
_PM_INFER_EQ_RE = re.compile(
    r"(?:\b(?:implies|forces|yields|therefore|hence|entails|means|establishes|iff)\b"
    r"|\\implies|\\Rightarrow|\\Longrightarrow|\\iff|\\Longleftrightarrow|==>|->|<=>|⇒|⟺)"
    r"[^\n.;]{0,80}"
    r"(?:\b(?!0\b)([A-Za-z][A-Za-z0-9_']*)\b(?!\s*\()\s*=\s*(?!\1\b)(?!0\b)([A-Za-z][A-Za-z0-9_']*)\b(?!\s*\()"
    r"|\b(?:identical|equal|same)\s+(?:parties|points|states|wires|elements|vertices|nodes)\b)",
    re.IGNORECASE,
)
_PM_REV_BICOND_EQ_RE = re.compile(
    r"\b(?!0\b)([A-Za-z][A-Za-z0-9_']*)\b(?!\s*\()\s*=\s*(?!\1\b)(?!0\b)([A-Za-z][A-Za-z0-9_']*)\b(?!\s*\()"
    r"\s*(?:\biff\b|\\iff|\\Longleftrightarrow|<=>|⟺)\s*"
    r"(?:\bd(?:_[{\w\\]+)?\s*\([^)\n]+\)\s*=\s*0\b|\bdist(?:_[{\w\\]+)?\s*\([^)\n]+\)\s*=\s*0\b)",
    re.IGNORECASE,
)
_PM_QUALIFIER_RE = re.compile(
    r"\b(?:not|never|cannot|can't|need\s+not|fails?\s+to|without|unless|hypothes\w*|"
    r"metric[- ]separat\w*|partymetricseparat\w*|metricspace|quotient|modulo|setoid)\b"
    r"|!=|\\neq|≠|~_0|\\sim_0",
    re.IGNORECASE,
)
_PM_STRICT_METRIC_RE = re.compile(
    r"\b(?:party\s+distances?\s+form\s+a\s+metric|is\s+a\s+strict\s+metric\s+on\s+parties)\b",
    re.IGNORECASE,
)
_PM_LORENTZ_TERM_RE = re.compile(
    r"(?:\blorentzian\s+(?:geometry|spacetime|metric|manifold|signature)s?\b"
    r"|\bspacetime\s+(?:geometry|metric|manifold)s?\b"
    r"|\bmatter[-–—\s]+geometry\s+(?:backreaction|dynamics)\b"
    r"|\bbackreaction\b)",
    re.IGNORECASE,
)
_PM_COMP_TOPIC_RE = re.compile(
    r"\b(?:pseudometrics?|tensors?|spectral|part(?:y|ies)|reframing|crossing|computon|vp\b|vnp\b)\b",
    re.IGNORECASE,
)
_PM_LORENTZ_NEG_OR_SEP_RE = re.compile(
    r"\b(?:not|no|never|neither|nor|cannot|can't|do\s+not|does\s+not|without|"
    r"separate|distinct|outside|excluded?|rather\s+than|instead\s+of|independent\s+of)\b",
    re.IGNORECASE,
)
_PM_ORACLE_OVERCLAIM_RE = re.compile(
    r"\b(?:spectral|ultrafilter|asymptotic\s+spectrum)\s+(?:points?|monotones?|elements?|functionals?)\b"
    r"[^\n.;]{0,90}"
    r"\b(?:become|becomes|form|forms|provide|provides|supply|supplies|give|gives|"
    r"yield|yields|are|is|act\s+as|acts\s+as|serve\s+as|serves\s+as|constitute|constitutes)\b"
    r"[^\n.;]{0,60}"
    r"\b(?:an?\s+)?(?:executable\s+cost\s+oracles?|cost\s+oracles?|executable\s+oracles?|decision\s+oracles?)\b",
    re.IGNORECASE,
)
_PM_ORACLE_NEG_RE = re.compile(
    r"\b(?:not|no|never|neither|nor|cannot|can't|do\s+not|does\s+not|without|"
    r"fails?\s+to|refuse\w*|forbid\w*|prohibit\w*|exclude\w*)\b",
    re.IGNORECASE,
)


def check_pseudometric_and_boundary_fences(
    md_path: Path, repo_root_resolved: Path, violations: list[CheckViolation]
) -> None:
    mrel = rel_posix_of(md_path, repo_root_resolved)
    is_chalmers = mrel == "experiments/chalmers/paper.md"
    lines = md_path.read_text(encoding="utf-8").splitlines()
    nf = blank_fenced_code_keep_lines(strip_yaml_frontmatter_keep_lines(lines))

    for lno, line in enumerate(nf, start=1):
        unwrapped = line.replace("`", " ").replace("$", " ")
        if not unwrapped.strip():
            continue
        for sent in _SENTENCE_SPLIT_RE.split(unwrapped):
            if (
                (_PM_ZERO_DIST_RE.search(sent) and _PM_INFER_EQ_RE.search(sent))
                or _PM_REV_BICOND_EQ_RE.search(sent)
            ):
                if not _PM_QUALIFIER_RE.search(sent):
                    violations.append(
                        CheckViolation(
                            "pseudometric_overclaim",
                            mrel,
                            lno,
                            f"Unqualified point-equality inference from zero pseudometric distance: {sent[:120]}",
                        )
                    )
            if _PM_STRICT_METRIC_RE.search(sent) and not _PM_QUALIFIER_RE.search(sent):
                violations.append(
                    CheckViolation(
                        "pseudometric_overclaim",
                        mrel,
                        lno,
                        f"Party distance called strict metric without quotient/separation qualification: {sent[:120]}",
                    )
                )
            if _PM_LORENTZ_TERM_RE.search(sent):
                in_scope = (not is_chalmers) or bool(_PM_COMP_TOPIC_RE.search(sent))
                if in_scope and not _PM_LORENTZ_NEG_OR_SEP_RE.search(sent):
                    violations.append(
                        CheckViolation(
                            "pseudometric_overclaim",
                            mrel,
                            lno,
                            f"Forbidden Lorentzian/backreaction claim in computation scope: {sent[:120]}",
                        )
                    )
            if _PM_ORACLE_OVERCLAIM_RE.search(sent) and not _PM_ORACLE_NEG_RE.search(sent):
                violations.append(
                    CheckViolation(
                        "pseudometric_overclaim",
                        mrel,
                        lno,
                        f"Forbidden executable cost oracle claim from spectral points: {sent[:120]}",
                    )
                )


_PROSE_SCAN_CACHE: dict[tuple[str, str, bool, bool, bool, bool], tuple[CheckViolation, ...]] = {}
_PY_AST_SCAN_CACHE: dict[tuple[str, str], tuple[CheckViolation, ...]] = {}


def check_terms_hygiene_and_pr611_prose(
    file_path: Path,
    repo_root_resolved: Path,
    check_hygiene: bool,
    check_terms: bool,
    check_pr611: bool,
    is_markdown: bool,
    violations: list[CheckViolation],
) -> None:
    frel = rel_posix_of(file_path, repo_root_resolved)
    raw = file_path.read_bytes()
    cache_key = (
        sha256_hex(raw),
        frel,
        check_hygiene,
        check_terms,
        check_pr611,
        is_markdown,
    )
    cached = _PROSE_SCAN_CACHE.get(cache_key)
    if cached is not None:
        violations.extend(cached)
        return

    local_v: list[CheckViolation] = []
    if raw.startswith(b"\xef\xbb\xbf"):
        local_v.append(CheckViolation("claim_hygiene", frel, 1, "UTF-8 BOM present"))
    if file_path.name != "cleanup_ledger.md" and b"\r" in raw:
        local_v.append(CheckViolation("claim_hygiene", frel, 1, "CR byte present (expected LF)"))

    text = raw.decode("utf-8")
    raw_lines = text.splitlines()
    nf_lines = (
        blank_fenced_code_keep_lines(strip_yaml_frontmatter_keep_lines(raw_lines))
        if is_markdown
        else raw_lines
    )

    for lno, raw_ln in enumerate(raw_lines, start=1):
        if check_terms:
            for m_leg in _COMPILED_LEGACY_TERM_RE.finditer(raw_ln):
                local_v.append(
                    CheckViolation(
                        "terms_fence",
                        frel,
                        lno,
                        f"Legacy term {m_leg.group(0)!r} forbidden; use 'terms'",
                    )
                )

        if check_hygiene:
            low = raw_ln.lower()
            for phrase, h_re in _COMPILED_HYPE_RES:
                if h_re.search(low):
                    local_v.append(
                        CheckViolation(
                            "claim_hygiene",
                            frel,
                            lno,
                            f"Forbidden Claim Hygiene phrase {phrase!r}",
                        )
                    )
            for hw_re in _COMPILED_HANDWAVY_RES:
                m_hw = hw_re.search(low)
                if m_hw:
                    local_v.append(
                        CheckViolation(
                            "claim_hygiene",
                            frel,
                            lno,
                            f"Forbidden handwavy phrase {m_hw.group(0)!r}",
                        )
                    )

        if check_pr611:
            for label, dup_re in _COMPILED_PR611_DUP_RES:
                if dup_re.search(raw_ln):
                    local_v.append(
                        CheckViolation(
                            "pr611_duplication",
                            frel,
                            lno,
                            f"Duplicated PR #611 module/fixture token ({label})",
                        )
                    )

    if check_terms:
        for lno, nf_ln in enumerate(nf_lines, start=1):
            if not nf_ln.strip():
                continue
            masked_ln = mask_inline_code_spans(nf_ln) if is_markdown else nf_ln
            for ep_re in _COMPILED_EPISTEMIC_RES:
                m_ct = ep_re.search(masked_ln)
                if m_ct:
                    local_v.append(
                        CheckViolation(
                            "terms_fence",
                            frel,
                            lno,
                            f"Forbidden epistemic wording {m_ct.group(0)!r}",
                        )
                    )

    frozen_v = tuple(local_v)
    _PROSE_SCAN_CACHE[cache_key] = frozen_v
    violations.extend(frozen_v)


def _is_negative_int_const_expr(expr: ast.AST) -> bool:
    cur = expr
    while isinstance(cur, ast.UnaryOp) and isinstance(cur.op, ast.UAdd):
        cur = cur.operand
    if isinstance(cur, ast.UnaryOp) and isinstance(cur.op, ast.USub):
        inner = cur.operand
        while isinstance(inner, ast.UnaryOp) and isinstance(inner.op, ast.UAdd):
            inner = inner.operand
        if (
            isinstance(inner, ast.Constant)
            and isinstance(inner.value, int)
            and not isinstance(inner.value, bool)
            and inner.value > 0
        ):
            return True
    if (
        isinstance(cur, ast.Constant)
        and isinstance(cur.value, int)
        and not isinstance(cur.value, bool)
        and cur.value < 0
    ):
        return True
    return False


def _is_forbidden_module_spec(mod_spec: str) -> bool:
    s = mod_spec.strip()
    if not s:
        return False
    root = s.lstrip(".").split(".")[0]
    return (
        root in FORBIDDEN_IMPORT_ROOTS
        or s == "unittest.mock"
        or s.startswith("unittest.mock.")
    )


_FORBIDDEN_DIRECT_CALL_NAMES = frozenset(
    {"float", "complex", "Decimal", "truediv", "itruediv"}
)
_FORBIDDEN_ATTR_CALL_NAMES = frozenset(
    {
        "float",
        "complex",
        "fromhex",
        "Decimal",
        "truediv",
        "itruediv",
        "__truediv__",
        "__itruediv__",
    }
)
_FORBIDDEN_TIME_FLOAT_CALLS = frozenset(
    {"time", "perf_counter", "monotonic", "process_time", "thread_time"}
)


def scan_python_file_ast(
    py_path: Path, repo_root_resolved: Path, violations: list[CheckViolation]
) -> None:
    prel = rel_posix_of(py_path, repo_root_resolved)
    raw = py_path.read_bytes()
    cache_key = (sha256_hex(raw), prel)
    cached = _PY_AST_SCAN_CACHE.get(cache_key)
    if cached is not None:
        violations.extend(cached)
        return

    local_v: list[CheckViolation] = []
    if raw.startswith(b"\xef\xbb\xbf"):
        local_v.append(CheckViolation("python_ast", prel, 1, "UTF-8 BOM present"))
        _PY_AST_SCAN_CACHE[cache_key] = tuple(local_v)
        violations.extend(local_v)
        return
    if b"\r" in raw:
        local_v.append(CheckViolation("python_ast", prel, 1, "CR byte present in Python file"))

    source = raw.decode("utf-8")
    try:
        tree = ast.parse(source, filename=str(py_path))
    except SyntaxError as exc:
        local_v.append(CheckViolation("python_ast", prel, exc.lineno or 1, f"SyntaxError: {exc}"))
        _PY_AST_SCAN_CACHE[cache_key] = tuple(local_v)
        violations.extend(local_v)
        return

    start_len = len(violations)

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(
                CheckViolation(
                    "python_ast",
                    prel,
                    node.lineno,
                    f"Forbidden float/complex literal {node.value!r}",
                )
            )
        elif isinstance(node, ast.Assert):
            violations.append(
                CheckViolation("python_ast", prel, node.lineno, "Forbidden assert statement")
            )
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in _FORBIDDEN_DIRECT_CALL_NAMES:
                violations.append(
                    CheckViolation(
                        "python_ast",
                        prel,
                        node.lineno,
                        f"Forbidden call {node.func.id}(...)",
                    )
                )
            elif (
                isinstance(node.func, ast.Attribute)
                and node.func.attr in _FORBIDDEN_ATTR_CALL_NAMES
            ):
                violations.append(
                    CheckViolation(
                        "python_ast",
                        prel,
                        node.lineno,
                        f"Forbidden attribute call .{node.func.attr}(...)",
                    )
                )
            elif (
                isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id == "time"
                and node.func.attr in _FORBIDDEN_TIME_FLOAT_CALLS
            ):
                violations.append(
                    CheckViolation(
                        "python_ast",
                        prel,
                        node.lineno,
                        f"Forbidden float clock call time.{node.func.attr}()",
                    )
                )
            elif (
                (isinstance(node.func, ast.Name) and node.func.id == "pow")
                or (isinstance(node.func, ast.Attribute) and node.func.attr == "pow")
            ) and len(node.args) == 2 and not node.keywords and _is_negative_int_const_expr(
                node.args[1]
            ):
                violations.append(
                    CheckViolation(
                        "python_ast",
                        prel,
                        node.lineno,
                        "Forbidden 2-arg pow(a, -b) producing float",
                    )
                )
            elif (
                isinstance(node.func, ast.Name) and node.func.id in {"__import__", "import_module"}
            ) or (
                isinstance(node.func, ast.Attribute)
                and node.func.attr in {"__import__", "import_module"}
            ):
                dyn_arg: ast.AST | None = node.args[0] if node.args else None
                if dyn_arg is None:
                    for kw in node.keywords:
                        if kw.arg == "name":
                            dyn_arg = kw.value
                            break
                if (
                    isinstance(dyn_arg, ast.Constant)
                    and isinstance(dyn_arg.value, str)
                    and _is_forbidden_module_spec(dyn_arg.value)
                ):
                    violations.append(
                        CheckViolation(
                            "python_ast",
                            prel,
                            node.lineno,
                            f"Forbidden dynamic import {dyn_arg.value!r}",
                        )
                    )
            elif (
                isinstance(node.func, ast.Name)
                and node.func.id == "getattr"
                and len(node.args) >= 2
                and isinstance(node.args[1], ast.Constant)
                and node.args[1].value in (_FORBIDDEN_DIRECT_CALL_NAMES | _FORBIDDEN_ATTR_CALL_NAMES)
            ):
                violations.append(
                    CheckViolation(
                        "python_ast",
                        prel,
                        node.lineno,
                        f"Forbidden getattr lookup {node.args[1].value!r}",
                    )
                )
        elif (
            isinstance(node, ast.Subscript)
            and isinstance(node.value, ast.Name)
            and node.value.id == "__builtins__"
            and isinstance(node.slice, ast.Constant)
            and node.slice.value in _FORBIDDEN_DIRECT_CALL_NAMES
        ):
            violations.append(
                CheckViolation(
                    "python_ast",
                    prel,
                    node.lineno,
                    f"Forbidden __builtins__[{node.slice.value!r}]",
                )
            )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if _is_forbidden_module_spec(alias.name):
                    violations.append(
                        CheckViolation(
                            "python_ast",
                            prel,
                            node.lineno,
                            f"Forbidden import {alias.name}",
                        )
                    )
        elif isinstance(node, ast.ImportFrom):
            mod_str = node.module or ""
            if _is_forbidden_module_spec(mod_str):
                violations.append(
                    CheckViolation(
                        "python_ast",
                        prel,
                        node.lineno,
                        f"Forbidden from-import {mod_str}",
                    )
                )
            for alias in node.names:
                if mod_str == "unittest" and alias.name == "mock":
                    violations.append(
                        CheckViolation(
                            "python_ast",
                            prel,
                            node.lineno,
                            "Forbidden from unittest import mock",
                        )
                    )
                if mod_str in ("operator", "_operator") and alias.name in {
                    "truediv",
                    "itruediv",
                    "__truediv__",
                    "__itruediv__",
                }:
                    violations.append(
                        CheckViolation(
                            "python_ast",
                            prel,
                            node.lineno,
                            f"Forbidden from {mod_str} import {alias.name}",
                        )
                    )
                if mod_str == "time" and alias.name in _FORBIDDEN_TIME_FLOAT_CALLS:
                    violations.append(
                        CheckViolation(
                            "python_ast",
                            prel,
                            node.lineno,
                            f"Forbidden from time import {alias.name}",
                        )
                    )
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            violations.append(
                CheckViolation("python_ast", prel, node.lineno, "Forbidden true division /")
            )
        elif (
            isinstance(node, ast.BinOp)
            and isinstance(node.op, ast.Pow)
            and _is_negative_int_const_expr(node.right)
        ):
            violations.append(
                CheckViolation(
                    "python_ast",
                    prel,
                    node.lineno,
                    "Forbidden negative integer exponent a ** -b producing float",
                )
            )
        elif (
            isinstance(node, ast.AugAssign)
            and isinstance(node.op, ast.Pow)
            and _is_negative_int_const_expr(node.value)
        ):
            violations.append(
                CheckViolation(
                    "python_ast",
                    prel,
                    node.lineno,
                    "Forbidden negative integer exponent **= producing float",
                )
            )

    added_v = tuple(local_v) + tuple(violations[start_len:])
    del violations[start_len:]
    _PY_AST_SCAN_CACHE[cache_key] = added_v
    violations.extend(added_v)


# ---------------------------------------------------------------------------
# Full Monograph Tree Audit Orchestrator
# ---------------------------------------------------------------------------


def check_monograph_tree(repo_root: Path, *, fixture: bool = False) -> dict[str, Any]:
    repo_resolved = repo_root.resolve()
    violations: list[CheckViolation] = []
    counts: dict[str, int] = {
        "claims_checked": 0,
        "evidence_jsons_checked": 0,
        "five_field_cards_checked": 0,
        "links_checked": 0,
        "live_receipts_checked": 0,
        "manifest_files_checked": 0,
        "manifests_checked": 0,
        "markdown_files_checked": 0,
        "pinned_artifacts_checked": 0,
        "python_files_checked": 0,
    }

    pkg_dir = repo_resolved.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers")
    if not pkg_dir.is_dir():
        violations.append(
            CheckViolation(
                "manifest_sha256",
                "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers",
                0,
                "Missing computation monograph directory",
            )
        )
        return {
            "checked_counts": counts,
            "ok": False,
            "status": "FAIL",
            "violations": [v.to_dict() for v in violations],
        }

    # (a) Manifests, pinned files, zero-float JSONs
    check_manifests_and_pinned_artifacts(repo_resolved, violations, counts, fixture=fixture)

    # (b) Unconditional live receipt parity
    check_live_receipt_parity(repo_resolved, violations, counts)

    # (c) U0C-* claim ID bijection & verification pointers
    check_claim_bijection(repo_resolved, violations, counts, fixture=fixture)

    # Discover Tier A, Tier B, Companion, Tier C, and External Radar Markdown files
    anchor_cache: dict[Path, tuple[set[str], list[tuple[int, str]]]] = {}
    tier_a_files: list[Path] = []
    for tname in (
        "from_u0_to_computation_paper.md",
        "from_u0_to_computation_paper_claim_ledger.md",
        "from_u0_to_computation_paper_change_log.md",
    ):
        tp = pkg_dir.joinpath(tname)
        if tp.is_file():
            tier_a_files.append(tp)
    ev_dir = pkg_dir.parent.joinpath("docs", "evidence")
    if ev_dir.is_dir():
        tier_a_files.extend(sorted(ev_dir.glob("*.md")))

    tier_b_files: list[Path] = []
    der29_dir = repo_resolved.joinpath("dag", "derivations", "29_computation")
    if der29_dir.is_dir():
        for p in sorted(der29_dir.glob("der_*.md")):
            if p.name not in LEGACY_DER29_FILES:
                tier_b_files.append(p)

    companion_files: list[Path] = []
    wde_dir = repo_resolved.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "witnessed_difference_erasure")
    wde_readme = wde_dir.joinpath("README.md")
    if wde_readme.is_file():
        companion_files.append(wde_readme)
    for wname in (
        "witnessed_difference_erasure_paper.md",
        "witnessed_difference_erasure_paper_claim_ledger.md",
        "witnessed_difference_erasure_paper_change_log.md",
    ):
        wp = pkg_dir.joinpath(wname)
        if wp.is_file():
            companion_files.append(wp)
    chalmers_paper = repo_resolved.joinpath("experiments", "chalmers", "paper.md")
    if chalmers_paper.is_file():
        companion_files.append(chalmers_paper)

    tier_c_files: list[Path] = []
    comp_root = repo_resolved.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation")
    for cname in (
        "COMPUTATION_REVIEW.md",
        "COMPUTATION_EVIDENCE_INDEX.md",
    ):
        cp = comp_root.joinpath(cname)
        if cp.is_file():
            tier_c_files.append(cp)
    pvsnp_p = pkg_dir.joinpath("p_vs_np_and_eth_from_genesis.md")
    if pvsnp_p.is_file():
        tier_c_files.append(pvsnp_p)

    # (d) + (f) Markdown checks across tiers
    for md_p in tier_a_files + tier_b_files:
        counts["markdown_files_checked"] += 1
        validate_markdown_file_links(md_p, repo_resolved, anchor_cache, violations, counts)
        check_prose_lower_bound_triples(md_p, repo_resolved, violations)
        check_pseudometric_and_boundary_fences(md_p, repo_resolved, violations)
        check_terms_hygiene_and_pr611_prose(
            md_p,
            repo_resolved,
            check_hygiene=True,
            check_terms=True,
            check_pr611=True,
            is_markdown=True,
            violations=violations,
        )

    for md_p in companion_files:
        counts["markdown_files_checked"] += 1
        validate_markdown_file_links(md_p, repo_resolved, anchor_cache, violations, counts)
        check_pseudometric_and_boundary_fences(md_p, repo_resolved, violations)
        check_terms_hygiene_and_pr611_prose(
            md_p,
            repo_resolved,
            check_hygiene=True,
            check_terms=True,
            check_pr611=True,
            is_markdown=True,
            violations=violations,
        )

    for md_p in tier_c_files:
        counts["markdown_files_checked"] += 1
        validate_markdown_file_links(md_p, repo_resolved, anchor_cache, violations, counts)
        check_pseudometric_and_boundary_fences(md_p, repo_resolved, violations)
        check_terms_hygiene_and_pr611_prose(
            md_p,
            repo_resolved,
            check_hygiene=False,
            check_terms=False,
            check_pr611=True,
            is_markdown=True,
            violations=violations,
        )

    ext_lean_md = repo_resolved.joinpath("atlas", "external_lean_sources.md")
    if ext_lean_md.is_file():
        counts["markdown_files_checked"] += 1
        validate_markdown_file_links(
            ext_lean_md,
            repo_resolved,
            anchor_cache,
            violations,
            counts,
            require_target_exists=False,
        )
        check_pseudometric_and_boundary_fences(ext_lean_md, repo_resolved, violations)
        check_terms_hygiene_and_pr611_prose(
            ext_lean_md,
            repo_resolved,
            check_hygiene=False,
            check_terms=False,
            check_pr611=True,
            is_markdown=True,
            violations=violations,
        )

    # (e) Five-field claim cards
    check_five_field_cards(repo_resolved, violations, counts, fixture=fixture)

    # (f) Python AST + raw hygiene/terms scan
    py_targets: list[Path] = []
    for name in RELOCATED_WORKERS:
        worker = pkg_dir.parent.joinpath("code", name)
        if worker.is_file():
            py_targets.append(worker)
        else:
            violations.append(CheckViolation("missing_worker", worker.relative_to(repo_resolved).as_posix(), 0, "Missing relocated worker"))

    for py_p in py_targets:
        counts["python_files_checked"] += 1
        scan_python_file_ast(py_p, repo_resolved, violations)
        check_terms_hygiene_and_pr611_prose(
            py_p,
            repo_resolved,
            check_hygiene=True,
            check_terms=True,
            check_pr611=True,
            is_markdown=False,
            violations=violations,
        )

    ok = len(violations) == 0
    return {
        "checked_counts": counts,
        "ok": ok,
        "status": "PASS" if ok else "FAIL",
        "violations": [v.to_dict() for v in violations],
    }


# ---------------------------------------------------------------------------
# Hermetic Fail-Closed Self-Test Suite (--self-test)
# ---------------------------------------------------------------------------


def _write_lf(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8", newline="\n")


def build_minimal_valid_stage(stage_root: Path) -> None:
    pkg = stage_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers")
    _write_lf(stage_root.joinpath("dag", "derivation_dag.json"), '{"nodes":[{"id":"DER-193"}]}\n')
    src_dir = pkg.parent.joinpath("docs")
    ev_dir = pkg.parent.joinpath("docs", "evidence")
    code_dir = pkg.parent.joinpath("code")
    lean_dir = pkg.parent.joinpath("lean4")

    s1_bytes = b"# Frozen Source 1\nExact preserved bytes.\n"
    s2_bytes = b"# Frozen Addendum Source\nPreserved addendum.\n"
    src_dir.mkdir(parents=True, exist_ok=True)
    src_dir.joinpath("source_one.md").write_bytes(s1_bytes)
    src_dir.joinpath("addendum_one.md").write_bytes(s2_bytes)

    m1 = {
        "AuthorityEffect": "None",
        "files": [
            {
                "bytes": len(s1_bytes),
                "eol": "LF",
                "name": "source_one.md",
                "relative_path": "experiments/computation/from_u0_to_computation/sources/source_one.md",
                "sha256": sha256_hex(s1_bytes),
                "trailing_lf": True,
            }
        ],
        "schema": "self_test_minimal_manifest_v1",
    }
    m2 = {
        "AuthorityEffect": "None",
        "files": [
            {
                "bytes": len(s2_bytes),
                "eol": "LF",
                "name": "addendum_one.md",
                "relative_path": "experiments/computation/from_u0_to_computation/sources/addendum_one.md",
                "sha256": sha256_hex(s2_bytes),
                "trailing_lf": True,
            }
        ],
        "schema": "self_test_minimal_manifest_v1",
    }
    _write_lf(src_dir.joinpath("SHA256_MANIFEST.json"), json.dumps(m1, indent=2, sort_keys=True) + "\n")
    _write_lf(
        src_dir.joinpath("ADDENDUM_SHA256_MANIFEST.json"),
        json.dumps(m2, indent=2, sort_keys=True) + "\n",
    )

    _write_lf(lean_dir.joinpath("Mod.lean"), "-- line 1\n-- line 2\ndef xVal : Nat := 1\n")

    for name in RELOCATED_WORKERS:
        _write_lf(code_dir.joinpath(name), "# Fixture worker\n".rstrip() + chr(10))

    worker_src = CODE_DIR.joinpath("signed_tensor_reframing_replay.py")
    code_dir.mkdir(parents=True, exist_ok=True)
    code_dir.joinpath("signed_tensor_reframing_replay.py").write_bytes(worker_src.read_bytes())
    expected_receipt = _compute_expected_replay_bytes(worker_src)
    ev_dir.mkdir(parents=True, exist_ok=True)
    ev_dir.joinpath("signed_tensor_reframing_receipt.json").write_bytes(expected_receipt)
    _write_lf(ev_dir.joinpath("doc_(1).md"), "# Companion Note\n\nValid parens filename.\n")

    _write_lf(code_dir.joinpath("clean_helper.py"), "def add_ints(a: int, b: int) -> int:\n    return a + b\n")

    paper_md = (
        "# Synthetic Computation Monograph\n\n"
        "## 1. Core Crossing Slice\n\n"
        "Claim `U0C-01` checks [`Mod.lean`](../lean4/Mod.lean#L1-L3), "
        "[angle](<../docs/evidence/doc_(1).md>), [parens](../docs/evidence/doc_(1).md), and `#1-core-crossing-slice` "
        "via [self anchor](#1-core-crossing-slice), while ignoring `[fake](does_not_exist.md)` in code.\n\n"
        "For the task of decomposing 3-bit crossings over the comparison class of entrywise nonnegative "
        "Q-tensor pairs, the directional rank-sum cost measure satisfies a lower bound of 64.\n\n"
        "Party pseudometrics satisfy `d(0, 1) = 0` with `0 != 1`, so `d(u, v) = 0` does not imply `u = v` "
        "without metric separation.\n\n"
        "#### U0C-01: Synthetic Crossing Card\n\n"
        "**Statement** Signed pieces reconstruct `2X = R + C` across all 4,096 inputs.\n\n"
        "**Holds On (Terms)** `S0_lean_core_host` on finite integer arrays.\n\n"
        "**Discharges / Extends** Extends `DER-193` with signed tensor crossing decompositions.\n\n"
        "**Counterexamples / Excluded Scope** countermodel: Replacing `R` and `C` with `|R| + |C|` "
        "gives `2 != 0` at `(0, 0, 1, 1)`. obstructs: Dropping sign cancellation in directional "
        "rank-8 decompositions.\n\n"
        "**Lean / Rust / Receipt Pointers** [`Mod.lean`](../lean4/Mod.lean#L1-L3) and "
        "[`signed_tensor_reframing_receipt.json`](../docs/evidence/signed_tensor_reframing_receipt.json).\n\n"
        "## 2. Secondary Section\n\n"
        "Claim `U0C-02` records open target `OWE-51`.\n"
    )
    _write_lf(pkg.joinpath("from_u0_to_computation_paper.md"), paper_md)

    ledger_md = (
        "# Claim Ledger\n\n"
        "| Claim ID | Section | Claim Summary | Status | DAG Node | Formal / Executable Witness | Axioms / Checks |\n"
        "|---|---|---|---|---|---|---|\n"
        "| `U0C-01` | §1 | Crossing identity `2X = R + C` | `DERIVED` | `DER-193` | `lean4/Mod.lean` | `[propext, Quot.sound]` |\n"
        "| `U0C-02` | §2 | Open complexity question | `OPEN` | `OWE-51` | `from_u0_to_computation_paper.md` §2 | `OPEN_PROOF_OBLIGATION` |\n"
    )
    _write_lf(pkg.joinpath("from_u0_to_computation_paper_claim_ledger.md"), ledger_md)

    # Uses '**Field:**' colon-inside-bold style to verify omega_memory.py check-card parity (D02iv)
    der_card = (
        "# DER-193: Signed Tensor Crossing Note\n\n"
        "- **Statement:** Exact octonion pieces satisfy `2X = R + C` on all 4,096 3-bit inputs.\n"
        "- **Holds On (Terms):** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`).\n"
        "- **Discharges / Extends:** Extends `DER-193` with finite crossing rank certificates.\n"
        "- **Counterexamples / Excluded Scope:** countermodel: At `(0, 0, 1, 1)`, `|R| + |C| = 2 != 0 = 2X`. "
        "obstructs: Replacing signed pieces by nonnegative entrywise magnitudes.\n"
        "- **Lean / Rust / Receipt Pointers:** "
        "[`from_u0_to_computation_paper.md`](../../../atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_u0_to_computation_paper.md#1-core-crossing-slice).\n"
    )
    _write_lf(
        stage_root.joinpath("dag", "derivations", "29_computation", "der_signed_tensor_crossing_note.md"),
        der_card,
    )


def run_self_test(scratch_dir: Path | None = None) -> dict[str, Any]:
    cases_run: list[dict[str, Any]] = []
    with managed_scratch_dir(base_override=scratch_dir) as root_scratch:
        base_stage = root_scratch.joinpath("baseline")
        build_minimal_valid_stage(base_stage)
        base_res = check_monograph_tree(base_stage, fixture=True)
        if not base_res["ok"]:
            raise ValueError(f"Baseline stage failed unexpectedly: {base_res['violations']}")

        def run_tamper_case(
            case_id: str, expected_categories: set[str], mutator: Any
        ) -> None:
            case_stage = root_scratch.joinpath(case_id)
            shutil.copytree(base_stage, case_stage)
            mutator(case_stage)
            res = check_monograph_tree(case_stage, fixture=True)
            got_cats = {v["category"] for v in res["violations"]}
            if res["ok"] or not expected_categories.issubset(got_cats):
                raise ValueError(
                    f"Self-test {case_id} failed: ok={res['ok']}, expected {expected_categories}, got {got_cats}"
                )
            cases_run.append(
                {
                    "case_id": case_id,
                    "expected_categories": sorted(expected_categories),
                    "matched_categories": sorted(got_cats),
                    "passed": True,
                }
            )

        pkg_rel = Path("atlas").joinpath(
            "papers", "007_computation_and_information", "000_aleph_to_computation", "papers"
        )

        # 1. Tamper manifest source bytes
        run_tamper_case(
            "tamper_manifest_source_bytes",
            {"manifest_sha256"},
            lambda st: st.joinpath(pkg_rel.parent, "docs", "source_one.md").write_bytes(b"tampered\n"),
        )

        # 2. Tamper manifest reseal attack via .git OR production schema / subtree marker (C01 & C02)
        def _mut_reseal_subtree(st: Path) -> None:
            _write_lf(st.joinpath(pkg_rel.parent, "lean4", "FromU0ToComputation.lean"), "import Mod\n")
            s_path = st.joinpath(pkg_rel.parent, "docs", "source_one.md")
            new_b = b"# Resealed\n"
            s_path.write_bytes(new_b)
            m_path = st.joinpath(pkg_rel.parent, "docs", "SHA256_MANIFEST.json")
            m_obj = json.loads(m_path.read_text(encoding="utf-8"))
            m_obj["schema"] = "from_u0_to_computation_sources_manifest_v1"
            m_obj["files"][0]["bytes"] = len(new_b)
            m_obj["files"][0]["sha256"] = sha256_hex(new_b)
            _write_lf(m_path, json.dumps(m_obj, indent=2, sort_keys=True) + "\n")

        run_tamper_case("tamper_manifest_reseal_subtree", {"manifest_sha256"}, _mut_reseal_subtree)

        # 3. Tamper pinned SignedSumCount.lean
        run_tamper_case(
            "tamper_pinned_signed_sum_count",
            {"pinned_artifact"},
            lambda st: _write_lf(
                st.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean"), "-- altered\n"
            ),
        )

        # 4. Tamper pinned WDE review_bridges_receipt.json section
        def _mut_wde_receipt(st: Path) -> None:
            import wde_bundle

            path = st.joinpath(
                "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
                "witnessed_difference_erasure", "evidence_packets_sources.md",
            )
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(
                wde_bundle.render_document(
                    [(wde_bundle.RECEIPT_REL, b'{"tampered": true}\n')],
                    b"````````",
                )
            )

        run_tamper_case("tamper_pinned_wde_receipt", {"pinned_artifact"}, _mut_wde_receipt)

        # 5. Missing live receipt
        run_tamper_case(
            "tamper_missing_live_receipt",
            {"receipt_parity"},
            lambda st: st.joinpath(
                pkg_rel.parent, "docs", "evidence", "signed_tensor_reframing_receipt.json"
            ).unlink(),
        )

        # 6. Deleted signed_tensor_reframing_replay.py refusal (C04b)
        run_tamper_case(
            "tamper_deleted_replay_worker",
            {"receipt_parity"},
            lambda st: st.joinpath(
                pkg_rel.parent, "code", "signed_tensor_reframing_replay.py"
            ).unlink(),
        )

        # 7. Modified live receipt byte mismatch
        def _mut_receipt_mismatch(st: Path) -> None:
            rp = st.joinpath(pkg_rel.parent, "docs", "evidence", "signed_tensor_reframing_receipt.json")
            txt = rp.read_text(encoding="utf-8").replace("4096", "4095", 1)
            _write_lf(rp, txt)

        run_tamper_case("tamper_live_receipt_mismatch", {"receipt_parity"}, _mut_receipt_mismatch)

        # 8. Float literal & duplicate JSON key in evidence JSON
        run_tamper_case(
            "tamper_json_float_and_dup_key",
            {"json_no_float"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel.parent, "docs", "evidence", "extra_bad.json"),
                '{"a": 1, "a": 2}\n',
            ),
        )

        # 9. Orphan U0C-99 and single-digit U0C-9 in from_u0_to_computation_paper.md (D01f)
        run_tamper_case(
            "tamper_orphan_single_digit_u0c",
            {"claim_bijection"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8") + "\nOrphan `U0C-9`.\n",
            ),
        )

        # 10. Missing U0C-03 in from_u0_to_computation_paper.md
        run_tamper_case(
            "tamper_missing_u0c_in_paper",
            {"claim_bijection"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper_claim_ledger.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper_claim_ledger.md").read_text(encoding="utf-8")
                + "| `U0C-03` | §2 | Extra row | `DERIVED` | `DER-01` | `lean4/Mod.lean` | `[]` |\n",
            ),
        )

        # 11. Backticked placeholder witness pointer (`TBD`) in ledger (D01d_backtick_tbd)
        run_tamper_case(
            "tamper_backtick_tbd_ledger_pointer",
            {"claim_bijection"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper_claim_ledger.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper_claim_ledger.md")
                .read_text(encoding="utf-8")
                .replace("`lean4/Mod.lean`", "`TBD`"),
            ),
        )

        # 12. Broken relative link via multi-backtick label (B09d)
        run_tamper_case(
            "tamper_multibacktick_label_broken_link",
            {"markdown_link"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + "\nSee [``a`b``](does_not_exist.md).\n",
            ),
        )

        # 13. Missing heading anchor and out-of-bounds line span
        run_tamper_case(
            "tamper_missing_heading_anchor_and_line_span",
            {"markdown_link"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + "\nSee [bad](#missing-slug) and [`X[0]`](../lean4/Mod.lean#L99-L100).\n",
            ),
        )

        # 14. Symlink + '..' escape, nonexistentsubdir/.., and absolute path (B05, B06, B07)
        def _mut_symlink_dotdot_escape(st: Path) -> None:
            outside_sub = root_scratch.joinpath("outside_dir", "sub")
            outside_sub.mkdir(parents=True, exist_ok=True)
            _write_lf(root_scratch.joinpath("outside_dir", "from_u0_to_computation_paper.md"), "# Outside\n")
            sym = st.joinpath(pkg_rel, "escape_sub")
            sym.symlink_to(outside_sub)
            _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + "\n[sneaky](escape_sub/../from_u0_to_computation_paper.md)\n",
            )

        run_tamper_case("tamper_symlink_dotdot_escape", {"markdown_link"}, _mut_symlink_dotdot_escape)

        run_tamper_case(
            "tamper_nonexistent_parent_dotdot",
            {"markdown_link"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + "\n[broken](nonexistent_subdir_xyz/../from_u0_to_computation_paper.md)\n",
            ),
        )

        run_tamper_case(
            "tamper_absolute_filesystem_link",
            {"markdown_link"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + f"\n[abs]({st.joinpath(pkg_rel, 'from_u0_to_computation_paper.md').as_posix()})\n",
            ),
        )

        # 15. Forbidden PR #611 inline image & multi-line reference link (B09a, B09b)
        run_tamper_case(
            "tamper_image_and_multiline_ref_pr611_link",
            {"pr611_link"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + "\n![img](../derivations/other.md)\n\n[r]:\n  ../computation_dag.json\n",
            ),
        )

        # 16. atlas/external_lean_sources.md PR #611 link & token fence (B11)
        def _mut_atlas_external_pr611(st: Path) -> None:
            tok = "".join(("Count", "KSat"))
            _write_lf(
                st.joinpath("atlas", "external_lean_sources.md"),
                f"# External\n\nSee [bad](papers/007_computation_and_information/000_aleph_to_computation/derivations/x.md) and {tok}.\n",
            )

        run_tamper_case(
            "tamper_atlas_external_pr611",
            {"pr611_link", "pr611_duplication"},
            _mut_atlas_external_pr611,
        )

        # 17. Five-field card missing obstructs (or hidden inside backticks)
        run_tamper_case(
            "tamper_five_field_card_header",
            {"five_field_card"},
            lambda st: _write_lf(
                st.joinpath(
                    "dag", "derivations", "29_computation", "der_signed_tensor_crossing_note.md"
                ),
                st.joinpath(
                    "dag", "derivations", "29_computation", "der_signed_tensor_crossing_note.md"
                )
                .read_text(encoding="utf-8")
                .replace("obstructs: Replacing", "`obstructs: fake`"),
            ),
        )

        # 18. Lower bound with verb 'states' or unrelated 'does not' clause (D03b, D03c)
        run_tamper_case(
            "tamper_lower_bound_states_verb",
            {"lower_bound_triple"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + "\n\nComputation over circuits states a lower bound of 64.\n",
            ),
        )
        run_tamper_case(
            "tamper_lower_bound_unrelated_does_not",
            {"lower_bound_triple"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + "\n\nWhile R alone does not work, there is an exponential lower bound of 64.\n",
            ),
        )

        # 19. Backticked/math pseudometric equality, Lorentzian spacetime & spectral oracle (D03e..j)
        run_tamper_case(
            "tamper_backticked_pseudometric_eq",
            {"pseudometric_overclaim"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + "\n\nBecause `d(i, j) = 0` implies `i = j`, the parties merge.\n",
            ),
        )
        run_tamper_case(
            "tamper_lorentzian_and_spectral_oracle",
            {"pseudometric_overclaim"},
            lambda st: _write_lf(
                st.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "p_vs_np_and_eth_from_genesis.md"),
                "Party pseudometrics induce Lorentzian spacetime. "
                "The spectral points become an executable cost oracle.\n",
            ),
        )

        # 20. Legacy terms + Claim Hygiene hype words
        def _mut_terms_hygiene(st: Path) -> None:
            bad_term = "".join(("ad", "mission"))
            bad_hype = "".join(("pro", "ves"))
            _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + f"\n\nThis {bad_term} {bad_hype} the result.\n",
            )

        run_tamper_case(
            "tamper_terms_and_claim_hygiene", {"terms_fence", "claim_hygiene"}, _mut_terms_hygiene
        )

        # 21. Fenced PR #611 tokens + negative exponent / truediv / dynamic import AST (D04e, D05)
        def _mut_pr611_fenced_and_ast(st: Path) -> None:
            rs_tok = "".join(("grid_", "patterns.rs"))
            det_tok = "det(M) = -" + "".join(("19", "20"))
            _write_lf(
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md"),
                st.joinpath(pkg_rel, "from_u0_to_computation_paper.md").read_text(encoding="utf-8")
                + f"\n\n```text\n{rs_tok} and {det_tok}\n```\n",
            )
            bad_py = (
                "import importlib, operator\n"
                "a = 2 ** -1\n"
                "b = operator.truediv(1, 2)\n"
                "c = __import__('tempfile')\n"
                "d = importlib.import_module('math')\n"
            )
            _write_lf(st.joinpath(pkg_rel.parent, "code", "ca_shortcut_and_hierarchy.py"), bad_py)

        run_tamper_case(
            "tamper_pr611_fenced_and_python_ast",
            {"pr611_duplication", "python_ast"},
            _mut_pr611_fenced_and_ast,
        )

        for label, contents in (("list", "[]"), ("bad_row", '{"files":[7]}')):
            run_tamper_case(
                "tamper_manifest_shape_" + label,
                {"manifest_sha256"},
                lambda st, body=contents: _write_lf(st.joinpath(pkg_rel.parent, "docs", "SHA256_MANIFEST.json"), body + "\n"),
            )
        for label, contents in (("empty", "{}"), ("corrupt", "{"), ("unregistered", '{"nodes":[]}')):
            run_tamper_case(
                "tamper_claim_registry_" + label,
                {"five_field_card"},
                lambda st, body=contents: _write_lf(st.joinpath("dag", "derivation_dag.json"), body + "\n"),
            )
        run_tamper_case(
            "tamper_receipt_nested_shape",
            {"receipt_parity", "lower_bound_triple"},
            lambda st: _write_lf(
                st.joinpath(pkg_rel.parent, "docs", "evidence", "signed_tensor_reframing_receipt.json"),
                '{"certificates":"bad"}\n',
            ),
        )

    return {
        "all_passed": True,
        "baseline_ok": True,
        "cases": cases_run,
        "status": "PASS",
        "tamper_cases_checked": len(cases_run),
    }


def render_json(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Read-only structural, claim, link, manifest, receipt, and AST gate for Computon."
    )
    parser.add_argument(
        "--repo-root",
        "--root",
        dest="repo_root",
        type=Path,
        default=None,
        help="Repository or staged root to check (defaults to Omega Codex repo root).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Run monograph audit against --repo-root (also default when --self-test is omitted).",
    )
    parser.add_argument(
        "--json",
        "--stdout",
        dest="emit_json",
        action="store_true",
        help="Emit deterministic LF JSON summary to stdout.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run hermetic positive and negative-control tamper tests in scratch space.",
    )
    parser.add_argument(
        "--scratch-dir",
        type=Path,
        default=None,
        help="Optional scratch base directory override for --self-test.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    explicit_root = args.repo_root is not None
    repo_root = args.repo_root if explicit_root else DEFAULT_REPO_ROOT

    run_tree_check = bool(args.check or explicit_root or not args.self_test)
    exit_code = 0
    combined: dict[str, Any] = {}

    if args.self_test:
        try:
            st_res = run_self_test(scratch_dir=args.scratch_dir)
            combined["self_test"] = st_res
        except Exception as exc:
            exit_code = 1
            combined["self_test"] = {"all_passed": False, "error": str(exc), "status": "FAIL"}
            sys.stderr.write(f"Self-test failed: {exc}\n")

    if run_tree_check:
        tree_res = check_monograph_tree(repo_root)
        if not tree_res["ok"]:
            exit_code = 1
            for v in tree_res["violations"]:
                sys.stderr.write(
                    f"[{v['category']}] {v['path']}:{v['line']}: {v['detail']}\n"
                )
        if args.self_test:
            combined["monograph_check"] = tree_res
        else:
            combined = tree_res

    if args.self_test and not run_tree_check:
        combined = combined["self_test"]
    elif args.self_test and run_tree_check:
        combined["ok"] = exit_code == 0
        combined["status"] = "PASS" if exit_code == 0 else "FAIL"

    if args.emit_json:
        rendered = render_json(combined)
        sys.stdout.buffer.write(rendered.encode("utf-8"))
        sys.stdout.buffer.flush()

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
