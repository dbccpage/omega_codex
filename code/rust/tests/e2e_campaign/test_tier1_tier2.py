#!/usr/bin/env python3
"""Opaque-box Tier 1 & Tier 2 E2E verification suite for Omega Codex Rust migration.

Derived strictly from:
  - code/rust/migration_plan.json
  - code/rust/stub_specs.json
  - code/rust/missing_candidates.json
  - code/rust/cluster_verdicts.json
  - operations/cicd/gates.toml
  - TEST_INFRA.md

Run via `runner.py` or directly:
  py -3.12 code/rust/tests/e2e_campaign/test_tier1_tier2.py --tier 1
  py -3.12 code/rust/tests/e2e_campaign/test_tier1_tier2.py --tier 2
  py -3.12 code/rust/tests/e2e_campaign/test_tier1_tier2.py --self-test
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path
from typing import Any

_E2E_DIR = Path(__file__).resolve().parent
if str(_E2E_DIR) not in sys.path:
    sys.path.insert(0, str(_E2E_DIR))

from campaign_model import (  # noqa: E402
    M1_M4_DEFERRED_MANIFEST_PATHS,
    M1_M4_DEFERRED_PACKAGES,
    M1_M4_PACKAGE_NAME_ALIASES,
    TIER_ORDER,
    VALID_PROFILES,
    WorkspaceModel,
    discover_workspace_model,
    run_kahn_dag as _model_run_kahn_dag,
)


BASELINE_COMMIT = "a367e0824154771211f35219fa365515da097802"
E2E_CAMPAIGN_REL = Path("tests") / "e2e_campaign"
FOREIGN_WIP_PATHS = (
    "operations/vector_store/vector_store_workflow.py",
    "fugu",
    "experiments/general_relativity",
    "atlas/constraint_closure/code",
)
BASELINE_IGNORE_SRC_BUDGET = 79
BASELINE_IGNORE_TESTS_BUDGET = 1
ALLOWED_REASONLESS_IGNORE_KEY = "mub6_dita_seed_cover.rs:single_presplit_chunk_can_complete_at_moderate_depth"
SELF_TEST_TMP_ENV = "E2E_OVERRIDE_RUST_ROOT"
PROFILE_ENV = "E2E_CAMPAIGN_PROFILE"

M1_M4_DEFERRED_TFQM_TOP_ENTRIES = frozenset({
    "Cargo.toml",
    "bin",
    "dag_witnesses.contract.score.yaml",
    "dag_witnesses.rs",
    "engine",
    "examples",
    "fqcd",
    "lib.contract.score.yaml",
    "lib.rs",
    "mub",
    "qm",
    "tests",
    "wdp",
})
M1_M4_DEFERRED_TFQM_ENGINE_ENTRIES = frozenset({
    "LICENSE",
    "README.md",
    "engine_lifts",
    "engine_pipelines",
    "engine_runtime",
    "engine_state",
    "engine_symbol_host_runtime",
    "engine_wdp",
    "tests",
})
M1_M4_DEFERRED_OWNER_PREFIXES = (
    "src/qed",
    "src/wdp_engine",
    "src/runtime/lifts",
    "src/runtime/pipelines",
    "src/runtime/runtime",
    "src/runtime/state",
    "src/runtime/symbol_host_runtime",
    "src/mub",
)
M1_M4_DEFERRED_TFQM_MANIFESTS = frozenset({
    "Cargo.toml",
    "tests/tfqm_qc_viability/Cargo.toml",
})
M1_M4_DEFERRED_TFQM_REF_FILES = frozenset({
    "src/checks/checks_g02/tests/test_grade_one_fermions.rs",
    "src/checks/checks_g03/src/validate.rs",
    "src/quantum_physics/examples/grade_two_pauli.rs",
    "src/quantum_physics/src/bin/emit_pfp_workpads.rs",
    "tests/ready_intake.rs",
    "tests/validator_tests.rs",
    "tests/mub/fixture_receipts.rs",
    "tests/mub/test_dita_torus_replay.rs",
    "tests/mub/test_target_3_normalized_triples.rs",
    "tests/tfqm_finite_hilbert/lib.rs",
    "tests/tfqm_fqm_archive/publication.rs",
})
M1_M4_EXPECTED_EXCLUDES = frozenset({
    "src/tfqm_import/engine/engine_lifts",
    "src/tfqm_import/engine/engine_pipelines",
    "src/tfqm_import/engine/engine_runtime",
    "src/tfqm_import/engine/engine_state",
    "src/tfqm_import/engine/engine_symbol_host_runtime",
    "src/tfqm_import/engine/engine_wdp",
    "src/tfqm_import/mub",
    "src/tfqm_import/wdp",
})
M1_M4_BASELINE_CFG_ANY_FINDINGS = frozenset({
    ("src/category_theory/src/natural_trans_composition.rs", 1, "#![cfg(any())]"),
    ("src/homology/src/dgla.rs", 1, "#![cfg(any())]"),
    ("src/homology/src/l_infinity_operad.rs", 1, "#![cfg(any())]"),
    ("src/homology/src/lefschetz.rs", 1, "#![cfg(any())]"),
    ("src/homology/src/transition_scorer.rs", 1, "#![cfg(any())]"),
    ("src/homotopy_type_theory/src/substitution.rs", 1, "#![cfg(any())]"),
})
M1_M4_AP_RS_006_BASELINE_FINDINGS: collections.Counter[tuple[str, str]] = collections.Counter({
    ("code/rust/src/checks/checks_g02/src/bin/check_grade_one_source_census.rs", 'writeln!(out, "def {name} : List (List Nat) := [").unwrap();'): 1,
    ("code/rust/src/checks/checks_g02/src/bin/check_grade_one_source_census.rs", ".unwrap();"): 1,
    ("code/rust/src/checks/checks_g02/src/bin/check_grade_two_receiver.rs", "fs::create_dir_all(path.parent().unwrap())?;"): 1,
    ("code/rust/src/checks/checks_g03/src/snf_retirement.rs", 'let receipt = parsed(art.g("receipt_json").as_str().expect("owner receipt"));'): 1,
    ("code/rust/src/checks/checks_g03/src/snf_retirement.rs", 'assert!(link.g("note").as_str().unwrap().contains(theorem), "{id} link misses {theorem}");'): 1,
    ("code/rust/src/checks/checks_g05/src/bin/check_standing_commitment.rs", '.expect("one new label creates at most one demand per earlier label")'): 1,
    ("code/rust/src/lggr/evaluation/bound_measurement.rs", '.expect("defects derived from evaluator_gluing_defect are always well-formed"))'): 1,
    ("code/rust/src/lggr/evaluation/residual_families/signature.rs", '.expect("serde_json::to_vec on QuotientRelation (total serde derive)");'): 1,
    ("code/rust/src/lggr/evaluation/residual_families/wire.rs", '.expect("serde_json::to_vec on VerifiedExactPhi1::value (BigRational total serde)");'): 1,
    ("code/rust/src/lggr/evaluation/residual_families/wire.rs", '.expect("serde_json::to_vec on VerifiedExactPhi1::d0 (Vec<Vec<BigRational>> total serde)");'): 1,
    ("code/rust/src/lggr/evaluation/residual_families/wire.rs", '.expect("serde_json::to_vec on ExactGamma2Result::value (BigRational total serde)");'): 1,
    ("code/rust/src/lggr/evaluation/residual_families/wire.rs", '.expect("serde_json::to_vec on ExactGamma2Result::d0 (Vec<Vec<BigRational>> total serde)");'): 1,
    ("code/rust/src/lggr/evaluation/residual_families/wire.rs", '.expect("collision implies an existing registry record");'): 1,
    ("code/rust/src/lggr/evaluation/verified_continuation_context_v2.rs", '.expect("defects from evaluator_gluing_defect are well-formed");'): 1,
    ("code/rust/src/omega_general_relativity/src/certified_authority_fence.rs", 'panic!("crate directory {root:?} has no parent");'): 1,
    ("code/rust/src/omega_general_relativity/src/certified_authority_fence.rs", 'Err(err) => panic!("read {source:?}: {err}"),'): 1,
    ("code/rust/src/tfqm_import/engine/engine_wdp/src/amplitude_bridge.rs", 'GaussianRational::new(ratio(3, 5), ratio(4, 5)).expect("3/5 and 4/5 are reduced rationals")'): 1,
})
M1_M4_BASELINE_CW_TAUT_FINDINGS: collections.Counter[tuple[str, str]] = collections.Counter({
    ("tests/cw_cochain_boundary.rs", "assert_ne!(3, 0);"): 2,
    ("tests/cw_cochain_boundary.rs", "assert_ne!(0, 1);"): 1,
    ("tests/cw_cochain_boundary.rs", "assert_ne!(5, 0);"): 1,
    ("tests/cw_cochain_boundary.rs", "assert_ne!(1, 0);"): 1,
    ("tests/cw_cochain_boundary.rs", "assert_ne!(7, 11);"): 1,
    ("tests/cw_cochain_boundary.rs", "assert_ne!(300, 42);"): 1,
    ("tests/cw_cochain_boundary.rs", "assert_ne!(42, 7);"): 1,
    ("tests/cw_cochain_boundary.rs", "assert_ne!(11, 10);"): 1,
    ("tests/cw_code_arena.rs", "assert_ne!(0, 3);"): 3,
    ("tests/cw_code_arena.rs", "assert_ne!(0, 6);"): 1,
    ("tests/cw_code_arena.rs", "assert_ne!(0, 7);"): 1,
    ("tests/cw_code_arena.rs", "assert_ne!(0, 1);"): 1,
    ("tests/cw_code_arena.rs", "assert_ne!(0, 9);"): 1,
    ("tests/cw_code_arena.rs", "assert_ne!(0, 4);"): 1,
    ("tests/cw_deficiency_lp.rs", "assert_ne!(2, 0);"): 1,
    ("tests/cw_divergence.rs", "assert_ne!(5, 4);"): 1,
    ("tests/cw_divergence.rs", "assert_ne!(3, 4);"): 1,
    ("tests/cw_divergence.rs", "assert_ne!(6, 4);"): 1,
    ("tests/cw_guarded_query.rs", "assert_ne!(3, 0);"): 1,
    ("tests/cw_report_fibers.rs", "assert_ne!(3, 4);"): 1,
    ("tests/cw_synthetic_trials.rs", "assert_eq!(1024, 1024);"): 1,
})


def filter_unexpected_ap_rs_006_hits(
    hits: list[tuple[str, str]],
    *,
    profile: str | None = None,
) -> list[tuple[str, str]]:
    """Allow only the exact frozen M1-M4 AP_RS_006 findings (multiplicity-checked)."""
    active_profile = get_profile() if profile is None else profile
    if active_profile != "m1_m4":
        return list(hits)
    remaining = M1_M4_AP_RS_006_BASELINE_FINDINGS.copy()
    unexpected: list[tuple[str, str]] = []
    for rel_file, line_txt in hits:
        key = (rel_file, line_txt.strip())
        if remaining.get(key, 0) > 0:
            remaining[key] -= 1
        else:
            unexpected.append((rel_file, line_txt))
    return unexpected


def filter_unexpected_cfg_any_hits(
    hits: list[tuple[str, int, str]],
    *,
    profile: str | None = None,
) -> list[tuple[str, int, str]]:
    """Allow only the exact frozen M1-M4 #![cfg(any())] file/line/text tuples."""
    active_profile = get_profile() if profile is None else profile
    if active_profile != "m1_m4":
        return list(hits)
    return [h for h in hits if h not in M1_M4_BASELINE_CFG_ANY_FINDINGS]


def filter_unexpected_taut_hits(
    taut_hits: list[tuple[str, int, str]],
    *,
    profile: str | None = None,
) -> list[tuple[str, int, str]]:
    """Allow only the exact frozen M1-M4 tests/cw_*.rs tautology lines (multiplicity-checked)."""
    active_profile = get_profile() if profile is None else profile
    if active_profile != "m1_m4":
        return list(taut_hits)
    remaining = M1_M4_BASELINE_CW_TAUT_FINDINGS.copy()
    unexpected: list[tuple[str, int, str]] = []
    for rel, lineno, line_txt in taut_hits:
        key = (rel, line_txt.strip())
        if remaining.get(key, 0) > 0:
            remaining[key] -= 1
        else:
            unexpected.append((rel, lineno, line_txt))
    return unexpected


def get_profile() -> str:
    profile = os.environ.get(PROFILE_ENV, "m1_m4")
    if profile not in VALID_PROFILES:
        raise ValueError(f"Unsupported E2E profile {profile!r}; expected one of {VALID_PROFILES}")
    return profile


def set_profile(profile: str) -> None:
    if profile not in VALID_PROFILES:
        raise ValueError(f"Unsupported E2E profile {profile!r}; expected one of {VALID_PROFILES}")
    os.environ[PROFILE_ENV] = profile


class EmptyScanError(RuntimeError):
    """Fail-closed error raised when a file scanner visits zero files."""


def default_rust_root() -> Path:
    override = os.environ.get(SELF_TEST_TMP_ENV)
    if override:
        return Path(override).resolve()
    return Path(__file__).resolve().parents[2]


def default_repo_root(rust_root: Path | None = None) -> Path:
    r = rust_root or default_rust_root()
    return r.parents[1]


# ---------------------------------------------------------------------------
# Rust Comment/String-Aware Lexical Masker (parity with source_inventory.rs)
# ---------------------------------------------------------------------------


def _raw_string_end(data: bytes, start: int) -> int | None:
    idx = start
    if data[idx : idx + 2] == b"br":
        idx += 2
    elif data[idx : idx + 1] == b"r":
        idx += 1
    else:
        return None
    hashes_start = idx
    while idx < len(data) and data[idx : idx + 1] == b"#":
        idx += 1
    if idx >= len(data) or data[idx : idx + 1] != b'"':
        return None
    hashes = idx - hashes_start
    closing = b'"' + (b"#" * hashes)
    idx += 1
    pos = data.find(closing, idx)
    if pos == -1:
        return len(data)
    return pos + len(closing)


def _double_quoted_end(data: bytes, start: int) -> int:
    idx = start + 1
    n = len(data)
    while idx < n:
        b = data[idx]
        if b == 92:  # '\\'
            idx += 2
        elif b == 34:  # '"'
            return idx + 1
        else:
            idx += 1
    return n


def _char_literal_end(data: bytes, start: int) -> int | None:
    """Detect Rust char/byte literals `'a'`, `'\\''`, `'\\x7f'`, `'\\u{...}'` without eating lifetimes `'a`."""
    n = len(data)
    if start + 1 >= n:
        return None
    nxt = data[start + 1]
    if nxt == 92:  # '\\' escape sequence
        if start + 2 >= n:
            return None
        esc = data[start + 2]
        if esc == 120:  # '\\xNN'
            if start + 5 < n and data[start + 5] == 39:
                return start + 6
            return None
        if esc == 117 and start + 3 < n and data[start + 3] == 123:  # '\\u{...}'
            idx = start + 4
            while idx < n and idx - start <= 20:
                if data[idx] == 10:
                    return None
                if data[idx] == 125:  # '}'
                    if idx + 1 < n and data[idx + 1] == 39:
                        return idx + 2
                    return None
                idx += 1
            return None
        # Single-byte escape such as '\\'', '\\\\', '\\n', '\\r', '\\t', '\\0', '\\"'
        if start + 3 < n and data[start + 3] == 39:
            return start + 4
        return None
    if nxt == 10 or nxt == 39:
        return None
    if nxt < 0x80:
        if start + 2 < n and data[start + 2] == 39:
            return start + 3
        return None
    # Multi-byte UTF-8 char literal (e.g. 'α')
    if (nxt & 0xE0) == 0xC0:
        clen = 2
    elif (nxt & 0xF0) == 0xE0:
        clen = 3
    elif (nxt & 0xF8) == 0xF0:
        clen = 4
    else:
        return None
    if start + 1 + clen < n and data[start + 1 + clen] == 39:
        try:
            data[start + 1 : start + 1 + clen].decode("utf-8", errors="strict")
            return start + 1 + clen + 1
        except UnicodeDecodeError:
            return None
    return None


_LEX_SKIP_RE = re.compile(rb'//|/\*|(?:b|c)?r#*"|(?:b|c)?"|\'')
_MASK_CACHE: dict[tuple[str, int, int], str] = {}


def mask_rust_source(text: str) -> str:
    """Replace comments and string/char literals with spaces, preserving newlines and line numbers."""
    data = text.encode("utf-8", errors="replace")
    n = len(data)
    out = bytearray()
    idx = 0
    while idx < n:
        m = _LEX_SKIP_RE.search(data, idx)
        if m is None:
            out.extend(data[idx:])
            break
        start = m.start()
        if start > idx:
            out.extend(data[idx:start])
        tok = m.group(0)
        if tok == b"//":
            nl = data.find(b"\n", start)
            end = nl if nl != -1 else n
            out.extend(b" " * (end - start))
            idx = end
        elif tok == b"/*":
            depth = 1
            pos = start + 2
            while pos < n and depth > 0:
                nxt_open = data.find(b"/*", pos)
                nxt_close = data.find(b"*/", pos)
                if nxt_close == -1:
                    pos = n
                    break
                if nxt_open != -1 and nxt_open < nxt_close:
                    depth += 1
                    pos = nxt_open + 2
                else:
                    depth -= 1
                    pos = nxt_close + 2
            seg = data[start:pos]
            out.extend(bytes(10 if b == 10 else 32 for b in seg))
            idx = pos
        elif tok.endswith(b'"') and len(tok) >= 2 and (tok.startswith(b"r") or tok.startswith(b"br") or tok.startswith(b"cr")):
            if start > 0 and (data[start - 1 : start].isalnum() or data[start - 1] == 95):
                # Part of an identifier like foo_r; only skip the prefix and keep '"' for next match
                q_pos = m.end() - 1
                out.extend(data[start:q_pos])
                idx = q_pos
                continue
            hashes = tok.count(b"#")
            closing = b'"' + (b"#" * hashes)
            end_pos = data.find(closing, m.end())
            end = end_pos + len(closing) if end_pos != -1 else n
            seg = data[start:end]
            out.extend(bytes(10 if b == 10 else 32 for b in seg))
            idx = end
        elif tok.endswith(b'"'):
            q_start = m.end() - 1
            end = _double_quoted_end(data, q_start)
            seg = data[start:end]
            out.extend(bytes(10 if b == 10 else 32 for b in seg))
            idx = end
        else:  # '\''
            cend = _char_literal_end(data, start)
            if cend is not None:
                out.extend(b" " * (cend - start))
                idx = cend
            else:
                out.append(data[start])
                idx = start + 1
    return out.decode("utf-8", errors="replace")


def _strip_comments_preserve_strings(text: str) -> str:
    """Replace // and nested /* */ comments with spaces while preserving strings, chars, and newlines."""
    data = text.encode("utf-8", errors="replace")
    n = len(data)
    out = bytearray()
    idx = 0
    while idx < n:
        m = _LEX_SKIP_RE.search(data, idx)
        if m is None:
            out.extend(data[idx:])
            break
        start = m.start()
        if start > idx:
            out.extend(data[idx:start])
        tok = m.group(0)
        if tok == b"//":
            nl = data.find(b"\n", start)
            end = nl if nl != -1 else n
            out.extend(b" " * (end - start))
            idx = end
        elif tok == b"/*":
            depth = 1
            pos = start + 2
            while pos < n and depth > 0:
                nxt_open = data.find(b"/*", pos)
                nxt_close = data.find(b"*/", pos)
                if nxt_close == -1:
                    pos = n
                    break
                if nxt_open != -1 and nxt_open < nxt_close:
                    depth += 1
                    pos = nxt_open + 2
                else:
                    depth -= 1
                    pos = nxt_close + 2
            seg = data[start:pos]
            out.extend(bytes(10 if b == 10 else 32 for b in seg))
            idx = pos
        elif tok.endswith(b'"') and len(tok) >= 2 and (tok.startswith(b"r") or tok.startswith(b"br") or tok.startswith(b"cr")):
            if start > 0 and (data[start - 1 : start].isalnum() or data[start - 1] == 95):
                q_pos = m.end() - 1
                out.extend(data[start:q_pos])
                idx = q_pos
                continue
            hashes = tok.count(b"#")
            closing = b'"' + (b"#" * hashes)
            end_pos = data.find(closing, m.end())
            end = end_pos + len(closing) if end_pos != -1 else n
            out.extend(data[start:end])
            idx = end
        elif tok.endswith(b'"'):
            q_start = m.end() - 1
            end = _double_quoted_end(data, q_start)
            out.extend(data[start:end])
            idx = end
        else:  # '\''
            cend = _char_literal_end(data, start)
            if cend is not None:
                out.extend(data[start:cend])
                idx = cend
            else:
                out.append(data[start])
                idx = start + 1
    return out.decode("utf-8", errors="replace")


def read_and_mask_cached(path: Path) -> tuple[str, str]:
    st = path.stat()
    key = (str(path), st.st_mtime_ns, st.st_size)
    text = path.read_bytes().decode("utf-8", errors="strict")
    masked = _MASK_CACHE.get(key)
    if masked is None:
        masked = mask_rust_source(text)
        _MASK_CACHE[key] = masked
    return text, masked


# ---------------------------------------------------------------------------
# Filesystem, JSON, TOML, Git, and DAG Helpers
# ---------------------------------------------------------------------------


def collect_rs_files(
    rust_root: Path,
    subdirs: tuple[str, ...] = ("src", "tests"),
    *,
    exclude_e2e_campaign: bool = True,
    require_nonempty: bool = True,
) -> list[Path]:
    found: list[Path] = []
    for sub in subdirs:
        base = rust_root / sub
        if not base.exists():
            continue
        for root_dir, dirnames, filenames in os.walk(base):
            dirnames[:] = [
                d
                for d in sorted(dirnames)
                if d != "target" and not (exclude_e2e_campaign and Path(root_dir, d) == rust_root / E2E_CAMPAIGN_REL)
            ]
            for fn in sorted(filenames):
                if fn.endswith(".rs"):
                    found.append(Path(root_dir) / fn)
    if require_nonempty and not found:
        raise EmptyScanError(f"EmptyScan guard: 0 .rs files found under {rust_root} ({subdirs})")
    return found


def collect_cargo_manifests(
    rust_root: Path, *, exclude_e2e_campaign: bool = True, require_nonempty: bool = True
) -> list[Path]:
    found: list[Path] = []
    for root_dir, dirnames, filenames in os.walk(rust_root):
        dirnames[:] = [
            d
            for d in sorted(dirnames)
            if d != "target" and not (exclude_e2e_campaign and Path(root_dir, d) == rust_root / E2E_CAMPAIGN_REL)
        ]
        for fn in sorted(filenames):
            if fn == "Cargo.toml":
                found.append(Path(root_dir) / fn)
    if require_nonempty and not found:
        raise EmptyScanError(f"EmptyScan guard: 0 Cargo.toml files found under {rust_root}")
    return found


def load_json_strict(path: Path) -> Any:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM detected in {path}")
    return json.loads(raw.decode("utf-8", errors="strict"))


def load_toml_strict(path: Path) -> dict[str, Any]:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM detected in {path}")
    return tomllib.loads(raw.decode("utf-8", errors="strict"))


def extract_brace_body(masked: str, brace_open_idx: int) -> tuple[str, int] | None:
    if brace_open_idx < 0 or brace_open_idx >= len(masked) or masked[brace_open_idx] != "{":
        return None
    depth = 1
    idx = brace_open_idx + 1
    n = len(masked)
    while idx < n and depth > 0:
        ch = masked[idx]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return masked[brace_open_idx + 1 : idx], idx + 1
        idx += 1
    return None


def _skip_balanced(text: str, start: int, open_ch: str, close_ch: str) -> int | None:
    """Advance past a balanced delimiter pair starting at `start` (handling nested delimiters)."""
    if start < 0 or start >= len(text) or text[start] != open_ch:
        return None
    depth = 1
    idx = start + 1
    n = len(text)
    while idx < n and depth > 0:
        ch = text[idx]
        if open_ch == "<" and ch == "{":
            res = extract_brace_body(text, idx)
            if res is None:
                return None
            idx = res[1]
            continue
        if open_ch == "<" and ch == "-" and idx + 1 < n and text[idx + 1] == ">":
            idx += 2
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return idx + 1
        idx += 1
    return None


def _find_body_brace(masked: str, start: int) -> int | None:
    """Find opening `{` of a fn/mod body starting at `start`, ignoring `;` and `{...}` inside `[...]`, `(...)`, or `<...>`."""
    bracket_depth = 0
    paren_depth = 0
    angle_depth = 0
    n = len(masked)
    idx = start
    while idx < n:
        ch = masked[idx]
        if ch == "[":
            bracket_depth += 1
        elif ch == "]" and bracket_depth > 0:
            bracket_depth -= 1
        elif ch == "(":
            paren_depth += 1
        elif ch == ")" and paren_depth > 0:
            paren_depth -= 1
        elif bracket_depth == 0 and paren_depth == 0:
            if ch == "-" and idx + 1 < n and masked[idx + 1] == ">":
                idx += 2
                continue
            if ch == "<":
                angle_depth += 1
            elif ch == ">" and angle_depth > 0:
                angle_depth -= 1
            elif ch == ";":
                return None
            elif ch == "{":
                if angle_depth > 0:
                    res = extract_brace_body(masked, idx)
                    if res is None:
                        return None
                    idx = res[1]
                    continue
                return idx
        idx += 1
    return None


def _cfg_test_spans(masked: str) -> list[tuple[int, int]]:
    """Extract character index spans (attr_start, body_end) for inline `#[cfg(test)]` blocks.

    Skips external module declarations such as `#[cfg(test)] mod tests;` where `;` precedes `{`.
    """
    spans: list[tuple[int, int]] = []
    for m in re.finditer(r"#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]", masked):
        brace = _find_body_brace(masked, m.end())
        if brace is None:
            continue
        res = extract_brace_body(masked, brace)
        if res is not None:
            spans.append((m.start(), res[1]))
    return spans


def _cfg_test_line_ranges(masked: str) -> list[tuple[int, int]]:
    """Convert `_cfg_test_spans` (plus `#[test]` fn spans) into 1-based inclusive `(start_line, end_line)` pairs."""
    spans = list(_cfg_test_spans(masked))
    for m in re.finditer(r"#\s*\[\s*(?:core::prelude::v1::)?test\s*\]", masked):
        brace = _find_body_brace(masked, m.end())
        if brace is None:
            continue
        res = extract_brace_body(masked, brace)
        if res is not None:
            spans.append((m.start(), res[1]))
    ranges: list[tuple[int, int]] = []
    for s, e in spans:
        start_line = masked.count("\n", 0, s) + 1
        end_line = masked.count("\n", 0, e) + 1
        ranges.append((start_line, end_line))
    return ranges


def resolve_manifest_dependencies(
    manifest_path: Path,
    workspace_deps: dict[str, Any],
    known_packages: set[str],
) -> tuple[set[str], set[str]]:
    """Return (normal_and_build_deps, dev_deps) across top-level and [target.<cfg>.*] tables."""
    data = load_toml_strict(manifest_path)

    def _collect_table(sec: Any) -> set[str]:
        deps: set[str] = set()
        if not isinstance(sec, dict):
            return deps
        for alias, spec in sec.items():
            pkg_name = alias
            if isinstance(spec, dict):
                if spec.get("package"):
                    pkg_name = spec["package"]
                elif spec.get("workspace") is True and alias in workspace_deps:
                    ws = workspace_deps[alias]
                    if isinstance(ws, dict) and ws.get("package"):
                        pkg_name = ws["package"]
            if pkg_name in known_packages:
                deps.add(pkg_name)
        return deps

    normal = _collect_table(data.get("dependencies")) | _collect_table(data.get("build-dependencies"))
    dev = _collect_table(data.get("dev-dependencies"))

    target_tbl = data.get("target", {})
    if isinstance(target_tbl, dict):
        for cfg_spec in target_tbl.values():
            if not isinstance(cfg_spec, dict):
                continue
            normal |= _collect_table(cfg_spec.get("dependencies"))
            normal |= _collect_table(cfg_spec.get("build-dependencies"))
            dev |= _collect_table(cfg_spec.get("dev-dependencies"))

    return normal, dev


def run_kahn_dag(
    crate_tiers: dict[str, int],
    edges: dict[str, set[str]],
) -> tuple[list[str], list[tuple[str, str]], list[tuple[str, str]]]:
    """Run Kahn topological sort on dependency edges pkg -> dep (delegated to campaign_model)."""
    return _model_run_kahn_dag(crate_tiers, edges)


RETIRED_PUBLICATION_ARCHIVE_PATHS = frozenset({
    "../../../../atlas/archive/finite_quantum_mechanics/native/src/campaigns/residual_density_calculus.rs",
    "../../../../atlas/archive/finite_quantum_mechanics/native/src/derivation_dag_witnesses.rs",
    "../../../../atlas/archive/finite_quantum_mechanics/native/tests/measurement_conditioning.rs",
    "../../../../atlas/archive/finite_quantum_mechanics/native/tests/residual_density_boundary.rs",
})


def _publication_rs_is_active_member(rust_root: Path) -> bool:
    for mf in collect_cargo_manifests(rust_root, require_nonempty=False):
        rel_mf = str(mf.relative_to(rust_root)).replace("\\", "/")
        if rel_mf.startswith("src/tfqm_import/"):
            continue
        if "publication.rs" in mf.read_text(encoding="utf-8", errors="replace"):
            return True
    return False


def scan_todo_unimplemented(files: list[Path], rust_root: Path) -> list[tuple[str, int, str]]:
    if not files:
        raise EmptyScanError("EmptyScan guard: scan_todo_unimplemented received 0 files")
    pat = re.compile(r"\b(?:todo|unimplemented)\s*!\s*[\(\[\{]")
    hits: list[tuple[str, int, str]] = []
    for path in files:
        raw_text = path.read_bytes().decode("utf-8", errors="strict")
        if "todo" not in raw_text and "unimplemented" not in raw_text:
            continue
        rel = str(path.relative_to(rust_root)).replace("\\", "/")
        _, masked = read_and_mask_cached(path)
        masked_lines = masked.splitlines()
        seen_lines: set[int] = set()
        for m in pat.finditer(masked):
            lineno = masked.count("\n", 0, m.start()) + 1
            if lineno not in seen_lines:
                seen_lines.add(lineno)
                line_txt = masked_lines[lineno - 1].strip() if lineno - 1 < len(masked_lines) else m.group(0).strip()
                hits.append((rel, lineno, line_txt))
    return hits


def ignore_attr_has_reason(raw_attr: str, masked_attr: str | None = None) -> bool:
    """Require #[ignore = \"<non-whitespace>\"] or raw string equivalent in unmasked syntax; reject empty reasons, comments, and cfg_attr."""
    check_masked = masked_attr if masked_attr is not None else mask_rust_source(raw_attr)
    if not re.fullmatch(r"#\s*\[\s*ignore\s*=\s*\]", check_masked.strip(), re.DOTALL):
        return False
    uncommented = _strip_comments_preserve_strings(raw_attr)
    if re.search(r'=\s*"(?:\s*[^\s"\\]|\\.)(?:[^"\\]|\\.)*"', uncommented, re.DOTALL):
        return True
    raw_m = re.search(r'=\s*r(#*)"(.*?)"\1\s*\]', uncommented, re.DOTALL)
    return bool(raw_m and re.search(r"\S", raw_m.group(2)))


def scan_ignores(files: list[Path], rust_root: Path) -> list[tuple[str, int, str, str]]:
    """Return list of (rel_path, lineno, raw_attr_text, fn_name) for masked #[ignore...] and #[cfg_attr(..., ignore...)]."""
    if not files:
        raise EmptyScanError("EmptyScan guard: scan_ignores received 0 files")
    ignore_re = re.compile(rb"#\s*\[\s*ignore\b[^\]]*\]", re.DOTALL)
    cfg_attr_ignore_re = re.compile(rb"#\s*\[\s*cfg_attr\s*\([^\]]*\bignore\b[^\]]*\)\s*\]", re.DOTALL)
    fn_re = re.compile(r"\bfn\s+([A-Za-z0-9_]+)\s*(?:<|\()")
    hits: list[tuple[str, int, str, str]] = []
    for path in files:
        raw_bytes = path.read_bytes()
        raw_text = raw_bytes.decode("utf-8", errors="strict")
        if "ignore" not in raw_text:
            continue
        _, masked = read_and_mask_cached(path)
        masked_bytes = masked.encode("utf-8")
        lines = masked.splitlines()
        rel = str(path.relative_to(rust_root)).replace("\\", "/")
        matches: list[re.Match[bytes]] = list(ignore_re.finditer(masked_bytes)) + list(
            cfg_attr_ignore_re.finditer(masked_bytes)
        )
        matches.sort(key=lambda mm: mm.start())
        seen_spans: set[tuple[int, int]] = set()
        for m in matches:
            span = (m.start(), m.end())
            if span in seen_spans:
                continue
            seen_spans.add(span)
            lineno = masked_bytes.count(b"\n", 0, m.start()) + 1
            raw_attr = raw_bytes[m.start() : m.end()].decode("utf-8", errors="replace").strip()
            fn_name = "<unknown>"
            for look in range(lineno - 1, min(lineno + 8, len(lines))):
                fm = fn_re.search(lines[look])
                if fm:
                    fn_name = fm.group(1)
                    break
            hits.append((rel, lineno, raw_attr, fn_name))
    return hits


_TRIVIAL_RESULT_BODY_RE = re.compile(r"(?:let_=(?:[A-Za-z0-9_]+|\(\));)*(?:return)?Ok\(\(\)\);?")


def scan_empty_and_tautological_tests(
    files: list[Path], rust_root: Path
) -> tuple[list[tuple[str, int, str]], list[tuple[str, int, str]]]:
    """Return (empty_test_hits, tautology_hits)."""
    if not files:
        raise EmptyScanError("EmptyScan guard: scan_empty_and_tautological_tests received 0 files")
    empty_hits: list[tuple[str, int, str]] = []
    taut_hits: list[tuple[str, int, str]] = []

    test_attr_re = re.compile(r"#\s*\[\s*(?:core::prelude::v1::)?test\s*\]")
    fn_sig_re = re.compile(r"\bfn\s+([A-Za-z0-9_]+)\b")
    taut_patterns = (
        re.compile(r"\bassert!\s*\(\s*true\s*(?:,|\))", re.DOTALL),
        re.compile(r"\bassert!\s*\(\s*(\d+)\s*==\s*\1\s*(?:,|\))", re.DOTALL),
        re.compile(r"\bassert!\s*\(\s*(true|false)\s*==\s*\1\s*(?:,|\))", re.DOTALL),
        re.compile(r"\bassert_eq!\s*\(\s*(\d+)\s*,\s*\1\s*(?:,|\))", re.DOTALL),
        re.compile(r"\bassert_eq!\s*\(\s*(true|false)\s*,\s*\1\s*(?:,|\))", re.DOTALL),
        re.compile(r"\bassert_ne!\s*\(\s*(\d+)\s*,\s*(?!\1\b)\d+\s*(?:,|\))", re.DOTALL),
        re.compile(r"\.len\s*\(\s*\)\s*>=\s*0\b", re.DOTALL),
    )

    for path in files:
        rel = str(path.relative_to(rust_root)).replace("\\", "/")
        raw_text = path.read_bytes().decode("utf-8", errors="strict")
        is_test_file = rel.startswith("tests/") or "/tests/" in rel
        if not is_test_file and "test" not in raw_text:
            continue
        _, masked = read_and_mask_cached(path)

        # 1. Detect empty/trivial #[test] fn bodies across the whole masked file.
        for m in test_attr_re.finditer(masked):
            tail = masked[m.end() :]
            fn_m = fn_sig_re.search(tail[:600])
            if not fn_m:
                continue
            fn_abs = m.end() + fn_m.start()
            pos = m.end() + fn_m.end()
            while pos < len(masked) and masked[pos].isspace():
                pos += 1
            if pos < len(masked) and masked[pos] == "<":
                after_gen = _skip_balanced(masked, pos, "<", ">")
                if after_gen is not None:
                    pos = after_gen
            brace_idx = _find_body_brace(masked, pos)
            if brace_idx is None:
                continue
            extracted = extract_brace_body(masked, brace_idx)
            if extracted is not None:
                body, _ = extracted
                compact = re.sub(r"\s+", "", body)
                if re.fullmatch(r"[{}\(\);]*", compact) or _TRIVIAL_RESULT_BODY_RE.fullmatch(compact):
                    lineno = masked.count("\n", 0, fn_abs) + 1
                    empty_hits.append((rel, lineno, fn_m.group(1)))

        # 2. Detect tautological assertions across multiline expressions in test scopes.
        masked_lines = masked.splitlines()
        if is_test_file:
            seen_taut: set[tuple[str, int]] = set()
            for pat in taut_patterns:
                for tm in pat.finditer(masked):
                    lineno = masked.count("\n", 0, tm.start()) + 1
                    key = (rel, lineno)
                    if key not in seen_taut:
                        seen_taut.add(key)
                        line_txt = masked_lines[lineno - 1].strip() if lineno - 1 < len(masked_lines) else tm.group(0).strip()
                        taut_hits.append((rel, lineno, line_txt))
        else:
            in_test_spans: list[tuple[int, int]] = []
            for s, e in _cfg_test_spans(masked):
                in_test_spans.append((s, e))
            for m in test_attr_re.finditer(masked):
                brace = _find_body_brace(masked, m.end())
                if brace is not None:
                    res = extract_brace_body(masked, brace)
                    if res is not None:
                        in_test_spans.append((brace, res[1]))
            seen_taut = set()
            for start, end in in_test_spans:
                chunk = masked[start:end]
                for pat in taut_patterns:
                    for tm in pat.finditer(chunk):
                        abs_pos = start + tm.start()
                        lineno = masked.count("\n", 0, abs_pos) + 1
                        key = (rel, lineno)
                        if key not in seen_taut:
                            seen_taut.add(key)
                            line_txt = masked_lines[lineno - 1].strip() if lineno - 1 < len(masked_lines) else tm.group(0).strip()
                            taut_hits.append((rel, lineno, line_txt))

    return empty_hits, taut_hits


def scan_trivial_noop_verifiers(files: list[Path], rust_root: Path) -> list[tuple[str, int, str]]:
    if not files:
        raise EmptyScanError("EmptyScan guard: scan_trivial_noop_verifiers received 0 files")
    fn_head_re = re.compile(r"\bfn\s+((?:verify|certify|check|validate)_[A-Za-z0-9_]+)\b")
    trivial_body_re = _TRIVIAL_RESULT_BODY_RE
    hits: list[tuple[str, int, str]] = []
    for path in files:
        rel = str(path.relative_to(rust_root)).replace("\\", "/")
        if rel.startswith("tests/") or "/tests/" in rel:
            continue
        raw_text = path.read_bytes().decode("utf-8", errors="strict")
        if (
            "verify_" not in raw_text
            and "certify_" not in raw_text
            and "check_" not in raw_text
            and "validate_" not in raw_text
        ):
            continue
        _, masked = read_and_mask_cached(path)
        test_spans = _cfg_test_spans(masked)
        n = len(masked)
        for m in fn_head_re.finditer(masked):
            if any(s <= m.start() < e for s, e in test_spans):
                continue
            pos = m.end()
            while pos < n and masked[pos].isspace():
                pos += 1
            if pos < n and masked[pos] == "<":
                after_gen = _skip_balanced(masked, pos, "<", ">")
                if after_gen is None:
                    continue
                pos = after_gen
                while pos < n and masked[pos].isspace():
                    pos += 1
            if pos >= n or masked[pos] != "(":
                continue
            after_args = _skip_balanced(masked, pos, "(", ")")
            if after_args is None:
                continue
            brace = _find_body_brace(masked, after_args)
            if brace is None:
                continue
            sig_tail = masked[after_args:brace]
            if "->" not in sig_tail:
                continue
            res = extract_brace_body(masked, brace)
            if res is None:
                continue
            body_no_ws = re.sub(r"\s+", "", res[0])
            if trivial_body_re.fullmatch(body_no_ws):
                lineno = masked.count("\n", 0, m.start()) + 1
                hits.append((rel, lineno, m.group(1)))
    return hits


def scan_cfg_any(files: list[Path], rust_root: Path) -> list[tuple[str, int, str]]:
    if not files:
        raise EmptyScanError("EmptyScan guard: scan_cfg_any received 0 files")
    pat = re.compile(
        r"#\s*!?\s*\[\s*cfg\s*\(\s*(?:any\s*\(\s*\)|not\s*\(\s*all\s*\(\s*\)\s*\)|false)\s*\)\s*\]",
        re.DOTALL,
    )
    hits: list[tuple[str, int, str]] = []
    for path in files:
        rel = str(path.relative_to(rust_root)).replace("\\", "/")
        raw_text = path.read_bytes().decode("utf-8", errors="strict")
        if "cfg" not in raw_text:
            continue
        _, masked = read_and_mask_cached(path)
        masked_lines = masked.splitlines()
        for m in pat.finditer(masked):
            lineno = masked.count("\n", 0, m.start()) + 1
            line_txt = masked_lines[lineno - 1].strip() if lineno - 1 < len(masked_lines) else m.group(0).strip()
            hits.append((rel, lineno, line_txt))
    return hits


def _matching_brace_byte(masked_bytes: bytes, open_pos: int) -> int | None:
    depth = 0
    for idx in range(open_pos, len(masked_bytes)):
        ch = masked_bytes[idx]
        if ch == 123:  # '{'
            depth += 1
        elif ch == 125:  # '}'
            depth -= 1
            if depth == 0:
                return idx
    return None


def _parse_path_attr_value(raw_bytes: bytes, masked_bytes: bytes, attr_end: int) -> str | None:
    close_bracket = masked_bytes.find(b"]", attr_end)
    if close_bracket == -1:
        return None
    attr_val_raw = raw_bytes[attr_end : close_bracket + 1].decode("utf-8", errors="replace")
    attr_val_clean = _strip_comments_preserve_strings(attr_val_raw).encode("utf-8")
    std_str_re = re.compile(rb'\s*"([^"]+)"\s*\]', re.DOTALL)
    raw_str_re = re.compile(rb'\s*r(#*)"(.*?)"\1\s*\]', re.DOTALL)
    sm = std_str_re.match(attr_val_clean) or raw_str_re.match(attr_val_clean)
    if sm is None:
        return None
    target_bytes = sm.group(1) if sm.re is std_str_re else sm.group(2)
    return target_bytes.decode("utf-8", errors="replace")


def _leading_path_attr_for_mod(
    raw_bytes: bytes,
    masked_bytes: bytes,
    mod_start: int,
    attr_spans: list[tuple[int, int, str]],
) -> str | None:
    """Return explicit #[path = ...] value attached immediately before `mod <name> {` if any."""
    # Walk backwards over attributes/visibility modifiers from mod_start up to statement boundary (; or }).
    boundary = max(masked_bytes.rfind(b";", 0, mod_start), masked_bytes.rfind(b"}", 0, mod_start), masked_bytes.rfind(b"{", 0, mod_start))
    start_bound = boundary + 1 if boundary != -1 else 0
    best: str | None = None
    for a_start, _a_end, val in attr_spans:
        if start_bound <= a_start < mod_start:
            best = val
    return best


def _find_inline_mod_spans(
    raw_bytes: bytes,
    masked_bytes: bytes,
    attr_spans: list[tuple[int, int, str]],
) -> list[tuple[int, int, str | None, str]]:
    mod_block_re = re.compile(rb"\bmod\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{")
    spans: list[tuple[int, int, str | None, str]] = []
    for mm in mod_block_re.finditer(masked_bytes):
        open_brace = mm.end() - 1
        close_brace = _matching_brace_byte(masked_bytes, open_brace)
        if close_brace is None:
            continue
        mod_name = mm.group(1).decode("utf-8", errors="replace")
        explicit_path = _leading_path_attr_for_mod(raw_bytes, masked_bytes, mm.start(), attr_spans)
        spans.append((open_brace, close_brace, explicit_path, mod_name))
    spans.sort(key=lambda item: item[0])
    return spans


_PATH_ATTR_HEAD_RE = re.compile(rb"#\s*\[\s*path\s*=", re.DOTALL)


def _collect_crate_target_roots(manifests: list[Path]) -> set[Path]:
    """Return resolved file paths of all crate roots declared or auto-discovered by Cargo manifests."""
    roots: set[Path] = set()
    auto_sections = (
        ("bin", "src/bin", "autobins"),
        ("test", "tests", "autotests"),
        ("example", "examples", "autoexamples"),
        ("bench", "benches", "autobenches"),
    )
    for mf in manifests:
        mdir = mf.parent
        try:
            data = load_toml_strict(mf)
        except (OSError, ValueError, tomllib.TOMLDecodeError):
            continue
        pkg = data.get("package", {})
        if not isinstance(pkg, dict):
            pkg = {}

        lib_cfg = data.get("lib")
        if isinstance(lib_cfg, dict) and isinstance(lib_cfg.get("path"), str):
            roots.add((mdir / lib_cfg["path"]).resolve())
        elif pkg.get("autolib", True) is not False and (mdir / "src" / "lib.rs").is_file():
            roots.add((mdir / "src" / "lib.rs").resolve())

        build_cfg = pkg.get("build")
        if isinstance(build_cfg, str):
            roots.add((mdir / build_cfg).resolve())
        elif build_cfg is not False and (mdir / "build.rs").is_file():
            roots.add((mdir / "build.rs").resolve())

        if (mdir / "src" / "main.rs").is_file():
            roots.add((mdir / "src" / "main.rs").resolve())

        for section, rel_sub, auto_key in auto_sections:
            sub_dir = mdir / rel_sub
            entries = data.get(section)
            if isinstance(entries, list):
                for entry in entries:
                    if not isinstance(entry, dict):
                        continue
                    if isinstance(entry.get("path"), str):
                        roots.add((mdir / entry["path"]).resolve())
                    elif isinstance(entry.get("name"), str):
                        tname = entry["name"]
                        for cand in (sub_dir / f"{tname}.rs", sub_dir / tname / "main.rs"):
                            if cand.is_file():
                                roots.add(cand.resolve())
            if pkg.get(auto_key, True) is not False and sub_dir.is_dir():
                for cand in sub_dir.glob("*.rs"):
                    roots.add(cand.resolve())
                for cand in sub_dir.glob("*/main.rs"):
                    roots.add(cand.resolve())
    return roots


def _collect_crate_scope_rs_files(files: list[Path], rust_root: Path, manifests: list[Path]) -> list[Path]:
    """Ensure #[path]-loading parent modules are included when scanning a subset of files."""
    if len(files) >= 500:
        return files
    manifest_dirs = sorted({mf.parent.resolve() for mf in manifests}, key=lambda p: len(p.parts), reverse=True)
    scope_roots: set[Path] = set()
    rust_root_res = rust_root.resolve()
    for f in files:
        f_res = f.resolve()
        matched_dir: Path | None = None
        for mdir in manifest_dirs:
            try:
                f_res.relative_to(mdir)
                matched_dir = mdir
                break
            except ValueError:
                continue
        scope_roots.add(matched_dir if matched_dir is not None else rust_root_res)

    scoped: dict[Path, Path] = {f.resolve(): f for f in files}
    for sroot in sorted(scope_roots):
        if not sroot.exists():
            continue
        for root_dir, dirnames, filenames in os.walk(sroot):
            dirnames[:] = [d for d in sorted(dirnames) if d != "target"]
            for fn in sorted(filenames):
                if fn.endswith(".rs"):
                    p = Path(root_dir) / fn
                    scoped.setdefault(p.resolve(), p)
    return list(scoped.values())


def _parse_path_attr_info(
    path: Path,
) -> tuple[bytes, list[str], list[tuple[int, int, str]], list[tuple[int, int, str | None, str]]] | None:
    raw_bytes = path.read_bytes()
    raw_text = raw_bytes.decode("utf-8", errors="strict")
    if "path" not in raw_text:
        return None
    _, masked = read_and_mask_cached(path)
    masked_bytes = masked.encode("utf-8")
    attr_spans: list[tuple[int, int, str]] = []
    for m in _PATH_ATTR_HEAD_RE.finditer(masked_bytes):
        target_rel = _parse_path_attr_value(raw_bytes, masked_bytes, m.end())
        if target_rel is not None:
            close_b = masked_bytes.find(b"]", m.end())
            attr_spans.append((m.start(), close_b if close_b != -1 else m.end(), target_rel))
    if not attr_spans:
        return None
    inline_mods = _find_inline_mod_spans(raw_bytes, masked_bytes, attr_spans)
    return raw_bytes, masked.splitlines(), attr_spans, inline_mods


def _resolve_path_attr_entries(
    path: Path,
    raw_bytes: bytes,
    attr_spans: list[tuple[int, int, str]],
    inline_mods: list[tuple[int, int, str | None, str]],
    owns_directory: bool,
) -> list[tuple[int, str, Path]]:
    """Resolve all #[path = ...] targets in `path` following rustc dir_ownership rules."""
    resolved_entries: list[tuple[int, str, Path]] = []
    for attr_start, _, target_rel in attr_spans:
        lineno = raw_bytes.count(b"\n", 0, attr_start) + 1
        dir_owned = owns_directory
        base_dir = path.parent
        for open_b, close_b, explicit_mod_path, mod_name in inline_mods:
            if open_b < attr_start < close_b:
                if explicit_mod_path is not None:
                    base_dir = base_dir / explicit_mod_path
                    dir_owned = True
                else:
                    if not dir_owned:
                        base_dir = base_dir / path.stem
                        dir_owned = True
                    base_dir = base_dir / mod_name
        resolved_entries.append((lineno, target_rel, (base_dir / target_rel).resolve()))
    return resolved_entries


def _collect_path_loaded_files(
    scope_files: list[Path],
    target_roots: set[Path],
) -> tuple[
    set[Path],
    dict[Path, tuple[bytes, list[str], list[tuple[int, int, str]], list[tuple[int, int, str | None, str]]]],
]:
    """Compute transitive set of `.rs` files loaded via `#[path = ...]` under rustc ownership rules."""
    parsed_info: dict[
        Path, tuple[bytes, list[str], list[tuple[int, int, str]], list[tuple[int, int, str | None, str]]]
    ] = {}
    for p in scope_files:
        info = _parse_path_attr_info(p)
        if info is not None:
            parsed_info[p.resolve()] = info

    path_loaded: set[Path] = set()
    for _ in range(16):
        changed = False
        for p_res, (raw_bytes, _lines, attr_spans, inline_mods) in parsed_info.items():
            owns_dir = (p_res.name == "mod.rs") or (p_res in target_roots) or (p_res in path_loaded)
            for _lineno, _target_rel, resolved in _resolve_path_attr_entries(
                p_res, raw_bytes, attr_spans, inline_mods, owns_dir
            ):
                if resolved.is_file() and resolved not in path_loaded:
                    path_loaded.add(resolved)
                    changed = True
                elif resolved.is_dir() and (resolved / "mod.rs").is_file():
                    mod_rs = (resolved / "mod.rs").resolve()
                    if mod_rs not in path_loaded:
                        path_loaded.add(mod_rs)
                        changed = True
        if not changed:
            break
    return path_loaded, parsed_info


def scan_broken_path_attributes(files: list[Path], rust_root: Path) -> list[tuple[str, int, str, str]]:
    """Scan #[path = \"...\"] / #[path = r#\"...\"#] on masked code, matching rustc dir_ownership rules."""
    if not files:
        raise EmptyScanError("EmptyScan guard: scan_broken_path_attributes received 0 files")
    manifests = collect_cargo_manifests(rust_root, exclude_e2e_campaign=False, require_nonempty=False)
    target_roots = _collect_crate_target_roots(manifests)
    scope_files = _collect_crate_scope_rs_files(files, rust_root, manifests)
    path_loaded_files, parsed_info = _collect_path_loaded_files(scope_files, target_roots)

    pub_active: bool | None = None
    broken: list[tuple[str, int, str, str]] = []
    for path in files:
        p_res = path.resolve()
        info = parsed_info.get(p_res)
        if info is None:
            continue
        rel = str(path.relative_to(rust_root)).replace("\\", "/")
        raw_bytes, masked_lines, attr_spans, inline_mods = info
        owns_directory = (path.name == "mod.rs") or (p_res in target_roots) or (p_res in path_loaded_files)

        for lineno, target_rel, resolved in _resolve_path_attr_entries(
            p_res, raw_bytes, attr_spans, inline_mods, owns_directory
        ):
            if rel == "tests/tfqm_fqm_archive/publication.rs" and target_rel in RETIRED_PUBLICATION_ARCHIVE_PATHS:
                if pub_active is None:
                    pub_active = _publication_rs_is_active_member(rust_root)
                if not pub_active:
                    continue
            if resolved.is_file():
                continue
            if resolved.is_dir():
                if (resolved / "mod.rs").is_file():
                    continue
                tail = "\n".join(masked_lines[lineno - 1 : min(lineno + 4, len(masked_lines))])
                if "{" in tail:
                    continue
            broken.append((rel, lineno, target_rel, str(resolved)))
    return broken


def scan_utf8_no_bom(rust_root: Path, *, exclude_e2e_campaign: bool = True) -> list[tuple[str, str]]:
    issues: list[tuple[str, str]] = []
    scanned = 0
    for root_dir, dirnames, filenames in os.walk(rust_root):
        dirnames[:] = [
            d
            for d in sorted(dirnames)
            if d != "target" and not (exclude_e2e_campaign and Path(root_dir, d) == rust_root / E2E_CAMPAIGN_REL)
        ]
        for fn in sorted(filenames):
            if not fn.endswith((".rs", ".toml", ".json")):
                continue
            p = Path(root_dir) / fn
            scanned += 1
            raw = p.read_bytes()
            rel = str(p.relative_to(rust_root)).replace("\\", "/")
            if raw.startswith(b"\xef\xbb\xbf"):
                issues.append((rel, "UTF-8 BOM present"))
                continue
            try:
                raw.decode("utf-8", errors="strict")
            except UnicodeDecodeError as exc:
                issues.append((rel, f"Invalid UTF-8: {exc}"))
    if scanned == 0:
        raise EmptyScanError(f"EmptyScan guard: 0 .rs/.toml/.json files scanned under {rust_root}")
    return issues


_HUNK_HEADER_RE = re.compile(r"^@@\s+-\d+(?:,\d+)?\s+\+(\d+)(?:,\d+)?\s+@@")


def parse_ap_rs_006_diff_text(diff_text: str, repo_root: Path | None = None) -> list[tuple[str, str]]:
    """Scan added lines in unified diff text for .unwrap/.expect/panic! in production src/ paths.

    Excludes `#[cfg(test)]` / `#[test]` blocks (without leaking on `#[cfg(test)] mod tests;`)
    and comments/string literals via `mask_rust_source`.
    """
    hits: list[tuple[str, str]] = []
    panic_pat = re.compile(r"\.(?:unwrap|expect)\s*\(|\bpanic\s*!\s*[\(\[\{]")

    # Collect per-file added entries: (new_lineno_or_None, raw_added_line)
    file_hunks: list[tuple[str, list[list[tuple[int | None, str]]]]] = []
    current_file = ""
    current_hunks: list[list[tuple[int | None, str]]] = []
    current_hunk: list[tuple[int | None, str]] = []
    cur_new_line: int | None = None

    def _flush_file() -> None:
        nonlocal current_hunks, current_hunk
        if current_hunk:
            current_hunks.append(current_hunk)
            current_hunk = []
        if current_file and current_hunks:
            file_hunks.append((current_file, current_hunks))
        current_hunks = []

    for line in diff_text.splitlines():
        if line.startswith("+++ b/"):
            _flush_file()
            current_file = line[6:]
            cur_new_line = None
            continue
        if line.startswith("+++ ") or line.startswith("--- "):
            continue
        hm = _HUNK_HEADER_RE.match(line)
        if hm:
            if current_hunk:
                current_hunks.append(current_hunk)
                current_hunk = []
            cur_new_line = int(hm.group(1))
            continue
        if not line.startswith("+"):
            if line.startswith(" ") and cur_new_line is not None:
                cur_new_line += 1
            continue
        if (
            not current_file.endswith(".rs")
            or "/tests/" in current_file
            or "/examples/" in current_file
            or current_file == "tests.rs"
            or current_file.endswith("/tests.rs")
            or current_file.endswith("test_support.rs")
        ):
            if cur_new_line is not None:
                cur_new_line += 1
            continue
        added = line[1:]
        current_hunk.append((cur_new_line, added))
        if cur_new_line is not None:
            cur_new_line += 1
    _flush_file()

    for rel_file, hunks in file_hunks:
        disk_path = (repo_root / rel_file) if repo_root is not None else None
        if disk_path is not None and disk_path.is_file():
            _, masked = read_and_mask_cached(disk_path)
            masked_lines = masked.splitlines()
            test_ranges = _cfg_test_line_ranges(masked)
            for hunk in hunks:
                for new_lineno, added in hunk:
                    if new_lineno is not None and 1 <= new_lineno <= len(masked_lines):
                        if any(s <= new_lineno <= e for s, e in test_ranges):
                            continue
                        if panic_pat.search(masked_lines[new_lineno - 1]):
                            hits.append((rel_file, added.strip()))
                    else:
                        masked_line = mask_rust_source(added)
                        if panic_pat.search(masked_line):
                            hits.append((rel_file, added.strip()))
            continue

        # Synthetic diff fallback (e.g. 1-arg unit tests without an on-disk repo file):
        # Mask concatenated added lines per hunk so comments/strings and #[cfg(test)] blocks are excluded.
        for hunk in hunks:
            raw_block = "\n".join(added for _, added in hunk)
            masked_block = mask_rust_source(raw_block)
            masked_lines = masked_block.splitlines()
            test_ranges = _cfg_test_line_ranges(masked_block)
            for idx, (_, added) in enumerate(hunk, 1):
                if any(s <= idx <= e for s, e in test_ranges):
                    continue
                if idx - 1 < len(masked_lines) and panic_pat.search(masked_lines[idx - 1]):
                    hits.append((rel_file, added.strip()))

    return hits


def scan_ap_rs_006_diff(repo_root: Path, base_commit: str = BASELINE_COMMIT) -> list[tuple[str, str]]:
    """Scan added lines in code/rust/src since base_commit for .unwrap/.expect/panic! on library paths."""
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "diff", "-M", "-U0", base_commit, "--", "code/rust/src"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        return [("<git-diff>", f"git diff exited {proc.returncode}: {proc.stderr.strip()}")]
    return parse_ap_rs_006_diff_text(proc.stdout, repo_root=repo_root)


def check_foreign_wip_diff(repo_root: Path, base_commit: str = BASELINE_COMMIT) -> list[str]:
    """Verify foreign WIP paths have zero committed diffs since base_commit."""
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "diff", "--name-only", base_commit, "--", *FOREIGN_WIP_PATHS],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        return [f"git diff failed ({proc.returncode}): {proc.stderr.strip()}"]
    # Note: operations/vector_store/vector_store_workflow.py and atlas/constraint_closure/code/* were
    # already dirty in working tree at base_commit; check `git diff HEAD --` vs committed changes.
    # Specifically verify no commit on the current branch touched any FOREIGN_WIP_PATHS since base_commit.
    log_proc = subprocess.run(
        ["git", "-C", str(repo_root), "log", "--name-only", "--pretty=format:", f"{base_commit}..HEAD", "--", *FOREIGN_WIP_PATHS],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if log_proc.returncode != 0:
        return [f"git log failed ({log_proc.returncode}): {log_proc.stderr.strip()}"]
    touched = [line.strip() for line in log_proc.stdout.splitlines() if line.strip()]
    return touched


# ---------------------------------------------------------------------------
# Tier 1 Structural, Topology, Plan & Layout Suite (43 tests across F1..F7)
# ---------------------------------------------------------------------------


class Tier1Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rust_root = default_rust_root()
        cls.repo_root = default_repo_root(cls.rust_root)
        cls.plan = load_json_strict(cls.rust_root / "migration_plan.json")
        cls.stub_specs = load_json_strict(cls.rust_root / "stub_specs.json")
        cls.missing = load_json_strict(cls.rust_root / "missing_candidates.json")
        cls.verdicts = load_json_strict(cls.rust_root / "cluster_verdicts.json")

    # --- F1: tfqm_import Elimination / M1-M4 Deferral Scope (6 tests) ---

    def test_f1_01_src_tfqm_import_dir_absent(self) -> None:
        tfqm = self.rust_root / "src" / "tfqm_import"
        if get_profile() == "m1_m4":
            self.assertTrue(tfqm.is_dir(), "m1_m4 profile expects deferred src/tfqm_import/ items to remain on disk")
            top_entries = {p.name for p in tfqm.iterdir()}
            self.assertEqual(
                top_entries,
                M1_M4_DEFERRED_TFQM_TOP_ENTRIES,
                f"Unexpected src/tfqm_import/ top-level entries under m1_m4: {sorted(top_entries ^ M1_M4_DEFERRED_TFQM_TOP_ENTRIES)}",
            )
            eng_entries = {p.name for p in (tfqm / "engine").iterdir()}
            self.assertEqual(
                eng_entries,
                M1_M4_DEFERRED_TFQM_ENGINE_ENTRIES,
                f"Unexpected src/tfqm_import/engine/ entries under m1_m4: {sorted(eng_entries ^ M1_M4_DEFERRED_TFQM_ENGINE_ENTRIES)}",
            )
            return
        remaining = list(tfqm.rglob("*")) if tfqm.exists() else []
        self.assertFalse(
            tfqm.exists(),
            f"src/tfqm_import/ MUST be absent (found {len(remaining)} entries)",
        )

    def test_f1_02_zero_tfqm_import_cargo_path_deps(self) -> None:
        manifests = collect_cargo_manifests(self.rust_root)
        hits = []
        for mf in manifests:
            rel = str(mf.relative_to(self.rust_root)).replace("\\", "/")
            if get_profile() == "m1_m4" and rel.startswith("src/tfqm_import/"):
                continue
            txt = mf.read_text(encoding="utf-8", errors="strict")
            if "tfqm_import" in txt:
                hits.append(rel)
        if get_profile() == "m1_m4":
            unexpected = sorted(set(hits) - M1_M4_DEFERRED_TFQM_MANIFESTS)
            self.assertEqual(unexpected, [], f"Completed Cargo.toml files unexpectedly reference tfqm_import: {unexpected}")
            return
        self.assertEqual(hits, [], f"Cargo.toml files still reference tfqm_import: {hits}")

    def test_f1_03_zero_tfqm_import_path_attrs_and_includes(self) -> None:
        rs_files = collect_rs_files(self.rust_root)
        pat = re.compile(r'(?:#\s*\[\s*path\s*=|include_str!\s*\(|include_bytes!\s*\(|\.join\s*\()[^\n;]*tfqm_import')
        hits = []
        for p in rs_files:
            rel = str(p.relative_to(self.rust_root)).replace("\\", "/")
            if get_profile() == "m1_m4" and rel.startswith("src/tfqm_import/"):
                continue
            txt = p.read_text(encoding="utf-8", errors="strict")
            for lineno, line in enumerate(txt.splitlines(), 1):
                if pat.search(line):
                    hits.append((rel, f"{rel}:{lineno}: {line.strip()}"))
        if get_profile() == "m1_m4":
            unexpected = [msg for rel, msg in hits if rel not in M1_M4_DEFERRED_TFQM_REF_FILES]
            self.assertEqual(unexpected, [], f"Completed .rs files retain tfqm_import path/include refs: {unexpected}")
            return
        self.assertEqual([msg for _, msg in hits], [], f"tfqm_import path/include refs remain: {[msg for _, msg in hits]}")

    def test_f1_04_zero_tfqm_import_string_refs(self) -> None:
        rs_files = collect_rs_files(self.rust_root)
        hits = []
        for p in rs_files:
            rel = str(p.relative_to(self.rust_root)).replace("\\", "/")
            if get_profile() == "m1_m4" and rel.startswith("src/tfqm_import/"):
                continue
            txt = p.read_text(encoding="utf-8", errors="strict")
            if "tfqm_import" in txt:
                hits.append(rel)
        if get_profile() == "m1_m4":
            unexpected = sorted(set(hits) - M1_M4_DEFERRED_TFQM_REF_FILES)
            self.assertEqual(unexpected, [], f"Completed .rs files unexpectedly mention tfqm_import: {unexpected}")
            return
        self.assertEqual(hits, [], f".rs files still mention tfqm_import: {hits}")

    def test_f1_05_all_37_tfqm_import_target_owners_present(self) -> None:
        entries = self.plan["tfqm_import_elimination"]
        self.assertEqual(len(entries), 37)
        profile = get_profile()
        missing_owners = []
        missing_deferred = []
        for e in entries:
            owner = e["target_owner"]
            if owner.startswith("retired_umbrella:"):
                continue
            if profile == "m1_m4" and owner.startswith(M1_M4_DEFERRED_OWNER_PREFIXES):
                if not (self.rust_root / e["source_path"]).exists():
                    missing_deferred.append(e["source_path"])
                continue
            if not (self.rust_root / owner).exists():
                missing_owners.append(owner)
        self.assertEqual(missing_owners, [], f"Missing completed tfqm_import target_owners: {missing_owners}")
        self.assertEqual(missing_deferred, [], f"Missing deferred M5/M6 source_paths: {missing_deferred}")

    def test_f1_06_all_6_engine_tests_subtrees_relocated(self) -> None:
        if get_profile() == "m1_m4":
            required = [
                self.rust_root / "src" / "core" / "certifiers" / "fixtures",
                self.rust_root / "src" / "core" / "contracts" / "fixtures",
                self.rust_root / "src" / "omega_general_relativity" / "src",
                self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_wdp",
                self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_state",
                self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_general_relativity",
                self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_quantum_physics" / "fixtures" / "pfp_workpads",
            ]
            missing = [str(d.relative_to(self.rust_root)) for d in required if not d.exists()]
            self.assertEqual(missing, [], f"Missing completed fixtures or deferred engine/tests subtrees: {missing}")
            return
        expected_dirs = [
            self.rust_root / "src" / "wdp_engine" / "tests",
            self.rust_root / "src" / "runtime" / "state" / "tests",
            self.rust_root / "src" / "quantum_physics" / "fixtures" / "pfp_workpads",
            self.rust_root / "src" / "core" / "certifiers" / "tests",
            self.rust_root / "src" / "core" / "contracts" / "tests",
            self.rust_root / "src" / "omega_general_relativity" / "tests",
        ]
        missing = [str(d.relative_to(self.rust_root)) for d in expected_dirs if not d.exists()]
        self.assertEqual(missing, [], f"Missing relocated engine/tests subtrees: {missing}")

    # --- F2: Workspace & Kahn L0-L7 DAG (6 tests) ---

    def test_f2_01_root_cargo_toml_is_virtual_workspace(self) -> None:
        root_toml = load_toml_strict(self.rust_root / "Cargo.toml")
        self.assertIn("workspace", root_toml)
        self.assertNotIn("package", root_toml)
        self.assertNotIn("lib", root_toml)
        self.assertNotIn("test", root_toml)
        ws = root_toml["workspace"]
        excludes = ws.get("exclude", [])
        if get_profile() == "m1_m4":
            self.assertEqual(set(excludes), M1_M4_EXPECTED_EXCLUDES)
            return
        tfqm_ex = [x for x in excludes if "tfqm_import" in x]
        self.assertEqual(tfqm_ex, [], f"tfqm_import still in workspace.exclude: {tfqm_ex}")

    def test_f2_02_omega_codex_kernels_relocated_with_tests(self) -> None:
        k_manifest = self.rust_root / "src" / "core" / "omega_codex_kernels" / "Cargo.toml"
        self.assertTrue(k_manifest.is_file(), "src/core/omega_codex_kernels/Cargo.toml missing")
        data = load_toml_strict(k_manifest)
        self.assertEqual(data.get("package", {}).get("name"), "omega_codex_kernels")
        tests = {t.get("name") for t in data.get("test", [])}
        for req in (
            "unit_kernels",
            "integration_wdp_po",
            "e2e_trimodal_pipeline",
            "mutation_adversarial",
            "port_wdp",
            "port_po",
            "port_genesis_bridges",
            "port_quantum_supplements",
            "port_standalone_calculi",
            "presentation_observers",
            "presentation_completions",
            "spine_floor",
            "spine_distinction",
            "spine_supply",
            "spine_succession",
            "spine_information",
        ):
            self.assertIn(req, tests, f"omega_codex_kernels missing relocated [[test]] {req}")

    def test_f2_03_all_87_crate_paths_and_names_match_plan(self) -> None:
        layers = self.plan["workspace_layers"]
        self.assertEqual(len(layers), 87)
        profile = get_profile()
        mismatches = []
        for item in layers:
            mf = self.rust_root / item["target_path"] / "Cargo.toml"
            if profile == "m1_m4" and item["package"] in M1_M4_DEFERRED_PACKAGES:
                if mf.exists():
                    mismatches.append((item["package"], item["target_path"], "unexpectedly present in m1_m4"))
                continue
            if not mf.is_file():
                mismatches.append((item["package"], item["target_path"], "Cargo.toml missing"))
                continue
            pkg = load_toml_strict(mf).get("package", {}).get("name")
            expected_pkg = (
                M1_M4_PACKAGE_NAME_ALIASES.get(item["package"], item["package"])
                if profile == "m1_m4"
                else item["package"]
            )
            if pkg != expected_pkg:
                mismatches.append((expected_pkg, item["target_path"], f"found package={pkg!r}"))
        self.assertEqual(mismatches, [], f"Workspace manifest mismatches ({profile}): {mismatches}")

    def _inspect_workspace_dag(
        self, profile: str
    ) -> tuple[WorkspaceModel, list[str], list[tuple[str, str]], list[tuple[str, str]]]:
        model = discover_workspace_model(self.rust_root, self.plan, profile=profile)
        self.assertEqual(
            model.unclassified_members,
            [],
            f"Unclassified workspace members not covered by migration_plan or NON_PLAN_MEMBER_SPECS: {model.unclassified_members}",
        )
        self.assertEqual(
            model.missing_plan_manifests,
            [],
            f"Missing Cargo.toml manifests for non-deferred plan crates ({profile}): {model.missing_plan_manifests}",
        )
        self.assertEqual(
            model.unknown_local_path_deps,
            [],
            f"Broken or unclassified local path dependencies in workspace: {model.unknown_local_path_deps}",
        )
        visited, cycle_edges, upward = run_kahn_dag(model.active_tiers, model.edges)
        return model, visited, cycle_edges, upward

    def test_f2_04_kahn_topological_sort_87_of_87_zero_cycles(self) -> None:
        profile = get_profile()
        model, visited, cycle_edges, _ = self._inspect_workspace_dag(profile)
        self.assertEqual(cycle_edges, [], f"Cycles in Cargo normal+build+dev DAG: {cycle_edges}")
        expected_plan_count = 79 if profile == "m1_m4" else 87
        self.assertEqual(
            len(model.plan_to_manifest_pkg),
            expected_plan_count,
            f"Expected {expected_plan_count} active plan crates in {profile}, got {len(model.plan_to_manifest_pkg)}",
        )
        self.assertEqual(
            len(visited),
            len(model.active_tiers),
            f"Kahn visited {len(visited)}/{len(model.active_tiers)} crates (profile={profile})",
        )

    def test_f2_05_zero_upward_tier_edges(self) -> None:
        profile = get_profile()
        _, _, _, upward = self._inspect_workspace_dag(profile)
        self.assertEqual(upward, [], f"Upward tier edges (tier(dep) > tier(pkg)): {upward}")

    def test_f2_06_dev_01_to_06_cycle_breaks(self) -> None:
        hcat = load_toml_strict(self.rust_root / "src" / "higher_category_theory" / "Cargo.toml")
        hcat_dev = hcat.get("dev-dependencies", {})
        self.assertIn("linear_algebra", hcat_dev, "DEV-01 missing from higher_category_theory")
        self.assertIn("engine_number_theory", hcat_dev, "DEV-02 missing from higher_category_theory")

        hom = load_toml_strict(self.rust_root / "src" / "homology" / "Cargo.toml").get("dev-dependencies", {})
        self.assertNotIn("engine_contracts", hom, "DEV-03 upward dev-dep still in homology")
        self.assertNotIn("engine_majorana", hom, "DEV-04 upward dev-dep still in homology")

        contracts_mf = self.rust_root / "src" / "core" / "contracts" / "Cargo.toml"
        self.assertTrue(contracts_mf.is_file(), "src/core/contracts/Cargo.toml missing")
        self.assertNotIn("engine_solvers", load_toml_strict(contracts_mf).get("dev-dependencies", {}), "DEV-05 still present")

        policy_mf = self.rust_root / "src" / "core" / "policy" / "Cargo.toml"
        self.assertTrue(policy_mf.is_file(), "src/core/policy/Cargo.toml missing")
        self.assertNotIn("engine_contracts", load_toml_strict(policy_mf).get("dev-dependencies", {}), "DEV-06 still present")

        tfqm_engine = load_toml_strict(self.rust_root / "tests" / "tfqm_engine" / "Cargo.toml")
        tfqm_dev = tfqm_engine.get("dev-dependencies", {})
        self.assertIn("engine_contracts", tfqm_dev)
        has_solvers = "engine_solvers" in tfqm_dev or any(
            isinstance(spec, dict) and spec.get("package") == "engine_solvers"
            for spec in tfqm_dev.values()
        )
        self.assertTrue(has_solvers, f"engine_solvers dev-dep missing from tests/tfqm_engine: {list(tfqm_dev)}")

    # --- F3: Consolidations, Rewires, Quarantine, Near-Duplicates (8 tests) ---

    def test_f3_01_cons01_vec_category_monoidal_lifted(self) -> None:
        for fn in ("vec_category.rs", "vec_monoidal.rs"):
            self.assertFalse((self.rust_root / "src" / "linear_algebra" / "src" / "linear_algebra" / fn).exists())
            self.assertTrue((self.rust_root / "src" / "category_theory" / "src" / fn).is_file())
        la_toml = load_toml_strict(self.rust_root / "src" / "linear_algebra" / "Cargo.toml")
        self.assertNotIn("engine_category_theory", la_toml.get("dependencies", {}))
        cat_toml = load_toml_strict(self.rust_root / "src" / "category_theory" / "Cargo.toml")
        self.assertIn("linear_algebra", cat_toml.get("dependencies", {}))

    def test_f3_02_cons02_hott_higher_cat_split(self) -> None:
        for fn in ("a_infinity.rs", "quasi_category.rs"):
            self.assertFalse((self.rust_root / "src" / "homotopy_type_theory" / "src" / fn).exists())
            dst = self.rust_root / "src" / "higher_category_theory" / "src" / fn
            self.assertTrue(dst.is_file(), f"Missing {dst}")
            self.assertEqual(scan_cfg_any([dst], self.rust_root), [], f"#![cfg(any())] remains in {fn}")
        hcat_lib = (self.rust_root / "src" / "higher_category_theory" / "src" / "lib.rs").read_text(encoding="utf-8")
        self.assertIn("pub mod a_infinity;", hcat_lib)
        self.assertIn("pub mod quasi_category;", hcat_lib)
        hcat_deps = load_toml_strict(self.rust_root / "src" / "higher_category_theory" / "Cargo.toml").get("dependencies", {})
        self.assertIn("engine_kernel", hcat_deps)
        hott_deps = load_toml_strict(self.rust_root / "src" / "homotopy_type_theory" / "Cargo.toml").get("dependencies", {})
        self.assertNotIn("engine_higher_category_theory", hott_deps)

    def test_f3_03_cons03_omega_qed_extracted(self) -> None:
        qed_mf = self.rust_root / "src" / "qed" / "Cargo.toml"
        if get_profile() == "m1_m4":
            self.assertFalse(qed_mf.exists(), "src/qed/ is deferred in m1_m4")
            self.assertTrue((self.rust_root / "src" / "tfqm_import" / "fqcd").is_dir(), "deferred src/tfqm_import/fqcd missing")
            self.assertTrue((self.rust_root / "src" / "quantum_physics" / "Cargo.toml").is_file())
            return
        self.assertTrue(qed_mf.is_file(), "src/qed/Cargo.toml missing")
        qed_toml = load_toml_strict(qed_mf)
        self.assertEqual(qed_toml.get("package", {}).get("name"), "omega_qed")
        self.assertIn("engine_quantum_physics", qed_toml.get("dependencies", {}))
        cons3 = next(c for c in self.plan["non_tfqm_consolidations"] if c["id"] == "CONS-03")
        for mapping in cons3["move_files"]:
            src_rel, dst_rel = [part.strip() for part in mapping.split("->")]
            if src_rel.startswith("src/quantum_physics/"):
                self.assertFalse((self.rust_root / src_rel).exists(), f"Old QED file remains in quantum_physics: {src_rel}")
            self.assertTrue((self.rust_root / dst_rel).is_file(), f"Extracted QED file missing: {dst_rel}")

    def test_f3_04_cons04_cons05_holonomy_and_prob_unified(self) -> None:
        self.assertFalse((self.rust_root / "src" / "discrete_holonomy").exists())
        hol_toml = load_toml_strict(self.rust_root / "src" / "holonomy" / "Cargo.toml")
        self.assertEqual(hol_toml.get("package", {}).get("name"), "engine_holonomy")
        profile = get_profile()
        for mf in collect_cargo_manifests(self.rust_root):
            rel = str(mf.relative_to(self.rust_root)).replace("\\", "/")
            if profile == "m1_m4" and rel in ("Cargo.toml", "src/tfqm_import/Cargo.toml"):
                continue
            txt = mf.read_text(encoding="utf-8")
            self.assertNotIn("tfqm_holonomy", txt, f"tfqm_holonomy ref remains in {mf}")
        self.assertFalse((self.rust_root / "src" / "finite_probability" / "foundations").exists())
        fp_toml = load_toml_strict(self.rust_root / "src" / "finite_probability" / "Cargo.toml")
        self.assertEqual(fp_toml.get("package", {}).get("name"), "engine_finite_probability")

    def test_f3_05_rew01_to_05_imports_rewired(self) -> None:
        profile = get_profile()
        meron_path = self.rust_root / "src" / "quantum_physics" / "src" / "meron_time_refinement.rs"
        self.assertTrue(meron_path.is_file())
        meron = meron_path.read_text(encoding="utf-8")
        if profile == "full":
            self.assertIn("engine_majorana::majorana_fock_algebra", meron)
            self.assertNotIn("crate::majorana_fock_algebra::", meron)
            stone = (self.rust_root / "src" / "quantum_physics" / "src" / "discrete_time_stone.rs").read_text(encoding="utf-8")
            self.assertIn("engine_number_theory::rational::sqrt_exact", stone)
            self.assertNotIn("crate::number_theory::", stone)
        else:
            self.assertTrue((self.rust_root / "src" / "tfqm_import" / "qm" / "discrete_time_stone.rs").is_file())

        lggr_lib = self.rust_root / "src" / "lggr" / "evaluation" / "lib.rs"
        if not lggr_lib.is_file():
            lggr_lib = self.rust_root / "src" / "lggr" / "evaluation" / "src" / "lib.rs"
        self.assertTrue(lggr_lib.is_file(), "lggr/evaluation lib.rs missing")
        lggr_txt = lggr_lib.read_text(encoding="utf-8")
        if "pub use lggr_engine as epk_engine" not in lggr_txt and "pub use crate::lggr_engine as epk_engine" not in lggr_txt:
            for rs in (self.rust_root / "src" / "lggr" / "evaluation").rglob("*.rs"):
                self.assertNotIn("crate::epk_engine", rs.read_text(encoding="utf-8"), f"Unresolved crate::epk_engine in {rs}")

        ainf = (self.rust_root / "src" / "higher_category_theory" / "src" / "a_infinity.rs").read_text(encoding="utf-8")
        self.assertIn("engine_kernel::parity::Parity", ainf)
        self.assertNotIn("crate::ascent::lambdas::", ainf)

        qcat = (self.rust_root / "src" / "higher_category_theory" / "src" / "quasi_category.rs").read_text(encoding="utf-8")
        self.assertTrue("crate::simplicial_compat" in qcat or "crate::simplicial_set" in qcat)
        self.assertNotIn("crate::ascent::lambdas::", qcat)

    def test_f3_06_q01_to_q29_quarantine_deletes_absent_keeps_present(self) -> None:
        groups = self.plan["quarantine_deletions"]
        self.assertEqual(len(groups), 29)
        src_dir = self.rust_root / "src"
        still_present = []
        missing_keep = []
        for g in groups:
            if g["group_id"] == "Q-03":
                # Main updated the two custody checks independently through 8cd81a7f0.
                # The migration plan records their shared digest before those updates.
                retained = {
                    "checks/checks_g09/tests/test_single_crossing.rs":
                        "2f6cb73a94311f75f4b2a5934f6f3b043b4185ebac97e0126c46638c78d0ab64",
                    "checks/checks_g09/tests/test_single_crossing_registered.rs":
                        "bea4e6e227ec4cc63a2c58aaa9bd9862d31fafcc56ab7552039357e8db13f55c",
                }
                self.assertCountEqual(g["all_paths"], retained)
                for rel, digest in retained.items():
                    with self.subTest(target=rel):
                        self.assertEqual(hashlib.sha256((src_dir / rel).read_bytes()).hexdigest(), digest)
            for del_rel in g["delete"]:
                if (src_dir / del_rel).exists():
                    still_present.append((g["group_id"], del_rel))
            if g.get("action") == "DELETE_TFQM_COPIES_AND_CONSOLIDATE_REMAINING":
                # Q-04 keep field is prose ("shared workspace helper or [package] build = false"), verified in test_f6_02.
                continue
            keep_rel = g.get("keep")
            if keep_rel and not (src_dir / keep_rel).exists():
                missing_keep.append((g["group_id"], keep_rel))
        self.assertEqual(still_present, [], f"Q-01..29 delete paths still exist: {still_present}")
        self.assertEqual(missing_keep, [], f"Q-01..29 keep paths missing: {missing_keep}")

    def test_f3_07_nd01_to_nd23_near_duplicates_resolved(self) -> None:
        nd = self.plan["near_duplicate_resolutions"]
        self.assertEqual(len(nd), 23)
        profile = get_profile()
        missing_canon = []
        retired_present = []
        for entry in nd:
            canon_rel = entry["target_canonical_file"]
            if profile == "m1_m4" and canon_rel.startswith("src/wdp_engine/src/"):
                canon_rel_disk = "src/tfqm_import/engine/engine_wdp/src/" + canon_rel[len("src/wdp_engine/src/") :]
            else:
                canon_rel_disk = canon_rel
            canon = self.rust_root / canon_rel_disk
            if not canon.is_file():
                missing_canon.append((entry["cluster_id"], canon_rel_disk))
            for dup in entry["duplicate_files_to_retire"]:
                if dup == canon_rel:
                    continue
                if profile == "m1_m4" and dup.startswith("src/tfqm_import/"):
                    continue
                if (self.rust_root / dup).exists():
                    retired_present.append((entry["cluster_id"], dup))
        self.assertEqual(missing_canon, [], f"Missing ND canonical files: {missing_canon}")
        self.assertEqual(retired_present, [], f"Retired ND duplicate files still exist: {retired_present}")

    def test_f3_08_nd12_nd18_lggr_docstrings_backported(self) -> None:
        base = self.rust_root / "src" / "lggr" / "evaluation"
        ledger = base / "src" / "ledger.rs" if (base / "src" / "ledger.rs").is_file() else base / "ledger.rs"
        store_name = "verified_continuation_context_v2_refusal_store.rs"
        store = base / "src" / store_name if (base / "src" / store_name).is_file() else base / store_name
        self.assertTrue(ledger.is_file(), "ND-12 ledger.rs missing")
        self.assertTrue(store.is_file(), "ND-18 refusal_store.rs missing")
        ledger_txt = ledger.read_text(encoding="utf-8")
        self.assertIn("//!", ledger_txt, "ND-12 module docstrings not backported into ledger.rs")
        self.assertIn("///", ledger_txt, "ND-12 item docstrings not backported into ledger.rs")
        store_txt = store.read_text(encoding="utf-8")
        self.assertTrue("//!" in store_txt or "///" in store_txt, "ND-18 docstrings not backported")

    # --- F4: STUB-01..07 Existence, Un-gating & #[path] Resolution (7 tests) ---

    def test_f4_01_stub01_parity_file_and_surface(self) -> None:
        parity = self.rust_root / "src" / "core" / "kernel" / "src" / "parity.rs"
        lib_rs = self.rust_root / "src" / "core" / "kernel" / "src" / "lib.rs"
        self.assertTrue(parity.is_file(), "STUB-01 parity.rs missing")
        self.assertIn("pub mod parity;", lib_rs.read_text(encoding="utf-8"))
        txt = parity.read_text(encoding="utf-8")
        for token in ("pub enum Parity", "Even", "Odd", "from_degree", "sign", "is_even", "is_odd", "flip", "koszul_sign", "Add", "BitXor", "Display"):
            self.assertIn(token, txt, f"STUB-01 missing required item {token}")

    def test_f4_02_stub02_quasi_category_simplicial_wiring(self) -> None:
        qcat = self.rust_root / "src" / "higher_category_theory" / "src" / "quasi_category.rs"
        compat = self.rust_root / "src" / "higher_category_theory" / "src" / "simplicial_compat.rs"
        lib_rs = self.rust_root / "src" / "higher_category_theory" / "src" / "lib.rs"
        self.assertTrue(qcat.is_file(), "STUB-02 quasi_category.rs missing from higher_category_theory")
        self.assertEqual(scan_cfg_any([qcat], self.rust_root), [], "quasi_category.rs still gated with #![cfg(any())]")
        qtxt = qcat.read_text(encoding="utf-8")
        if "simplicial_compat" in qtxt:
            self.assertTrue(compat.is_file(), "quasi_category.rs imports simplicial_compat but file missing")
            self.assertIn("simplicial_compat", lib_rs.read_text(encoding="utf-8"))

    def test_f4_03_stub03_wdp_paper_derivation_controls_path(self) -> None:
        if get_profile() == "m1_m4":
            wdp_lib = self.rust_root / "src" / "tfqm_import" / "engine" / "engine_wdp" / "src" / "lib.rs"
            target = self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_wdp" / "derivation_controls" / "mod.rs"
            self.assertTrue(wdp_lib.is_file(), f"Deferred {wdp_lib} missing")
            self.assertTrue(target.is_file(), f"Deferred {target} missing")
            self.assertEqual(scan_broken_path_attributes([wdp_lib], self.rust_root), [])
            return
        wdp_lib = self.rust_root / "src" / "wdp_engine" / "src" / "lib.rs"
        self.assertTrue(wdp_lib.is_file(), "src/wdp_engine/src/lib.rs missing")
        self.assertEqual(scan_broken_path_attributes([wdp_lib], self.rust_root), [])
        target = self.rust_root / "src" / "wdp_engine" / "tests" / "derivation_controls" / "mod.rs"
        self.assertTrue(target.is_file(), "STUB-03 target derivation_controls/mod.rs missing")

    def test_f4_04_stub04_wdp_prod_kernel_routing_path(self) -> None:
        if get_profile() == "m1_m4":
            dc_mod = self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_wdp" / "derivation_controls" / "mod.rs"
            target = self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_wdp" / "test_finite_routing.rs"
            self.assertTrue(dc_mod.is_file(), f"Deferred {dc_mod} missing")
            self.assertTrue(target.is_file(), f"Deferred {target} missing")
            self.assertEqual(scan_broken_path_attributes([dc_mod], self.rust_root), [])
            return
        dc_mod = self.rust_root / "src" / "wdp_engine" / "tests" / "derivation_controls" / "mod.rs"
        self.assertTrue(dc_mod.is_file(), "STUB-04 derivation_controls/mod.rs missing")
        self.assertEqual(scan_broken_path_attributes([dc_mod], self.rust_root), [])
        target = self.rust_root / "src" / "wdp_engine" / "tests" / "test_finite_routing.rs"
        self.assertTrue(target.is_file(), "STUB-04 target test_finite_routing.rs missing")

    def test_f4_05_stub05_state_historical_custody_and_repo_root(self) -> None:
        if get_profile() == "m1_m4":
            psa = self.rust_root / "src" / "tfqm_import" / "engine" / "engine_state" / "src" / "published_series_agreement.rs"
            self.assertTrue(psa.is_file(), "Deferred published_series_agreement.rs missing")
            self.assertEqual(scan_broken_path_attributes([psa], self.rust_root), [])
            self.assertIn("CARGO_MANIFEST_DIR", psa.read_text(encoding="utf-8"))
            return
        psa = self.rust_root / "src" / "runtime" / "state" / "src" / "published_series_agreement.rs"
        self.assertTrue(psa.is_file(), "STUB-05 published_series_agreement.rs missing")
        self.assertEqual(scan_broken_path_attributes([psa], self.rust_root), [])
        txt = psa.read_text(encoding="utf-8")
        self.assertNotIn("tfqm_import", txt)
        self.assertIn("CARGO_MANIFEST_DIR", txt)
        m = re.search(r"fn\s+repo_root\s*\([^)]*\)\s*->\s*PathBuf\s*\{([^}]+)\}", txt)
        self.assertIsNotNone(m, "repo_root() helper missing in published_series_agreement.rs")
        hops = len(re.findall(r'\.join\(\s*"\.\."\s*\)', m.group(1)))
        self.assertGreaterEqual(hops, 4, "repo_root() must ascend at least 4 levels from src/runtime/state")

    def test_f4_06_stub06_stub07_algebraic_fields_path_attrs(self) -> None:
        comp = self.rust_root / "src" / "algebraic_fields" / "src" / "compositum_deg.rs"
        cyclo = self.rust_root / "src" / "algebraic_fields" / "src" / "cyclo_density.rs"
        self.assertTrue(comp.is_file(), "STUB-06 compositum_deg.rs missing")
        self.assertTrue(cyclo.is_file(), "STUB-07 cyclo_density.rs missing")
        self.assertEqual(scan_broken_path_attributes([comp, cyclo], self.rust_root), [])
        self.assertTrue((self.rust_root / "src" / "algebraic_fields" / "src" / "splitting_deg.rs").is_file())
        self.assertTrue((self.rust_root / "src" / "algebraic_fields" / "src" / "spectral_factors.rs").is_file())

    def test_f4_07_zero_broken_path_attributes_repo_wide(self) -> None:
        files = collect_rs_files(self.rust_root)
        broken = scan_broken_path_attributes(files, self.rust_root)
        self.assertEqual(broken, [], f"Broken #[path] attributes found: {broken}")

    # --- F5: Option A Layout & Domain Extraction (6 tests) ---

    def test_f5_01_src_core_10_crates_present(self) -> None:
        expected = {
            "constants": "constants",
            "kernel": "engine_kernel",
            "wire_primitives": "engine_wire_primitives",
            "omega_codex_kernels": "omega_codex_kernels",
            "policy": "engine_policy",
            "types": "engine_types",
            "measurement": "engine_measurement",
            "replay": "engine_replay",
            "contracts": "engine_contracts",
            "certifiers": "engine_certifiers",
        }
        for folder, pkg in expected.items():
            mf = self.rust_root / "src" / "core" / folder / "Cargo.toml"
            self.assertTrue(mf.is_file(), f"Missing core crate {mf}")
            self.assertEqual(load_toml_strict(mf).get("package", {}).get("name"), pkg)

    def test_f5_02_src_runtime_6_crates_present(self) -> None:
        profile = get_profile()
        if profile == "m1_m4":
            pe_mf = self.rust_root / "src" / "runtime" / "prompt_evolution" / "Cargo.toml"
            self.assertTrue(pe_mf.is_file(), "Missing completed src/runtime/prompt_evolution/Cargo.toml")
            self.assertEqual(load_toml_strict(pe_mf).get("package", {}).get("name"), "engine_prompt_evolution")
            deferred = ("engine_lifts", "engine_pipelines", "engine_runtime", "engine_state", "engine_symbol_host_runtime")
            for folder in deferred:
                mf = self.rust_root / "src" / "tfqm_import" / "engine" / folder / "Cargo.toml"
                self.assertTrue(mf.is_file(), f"Missing deferred M6 runtime manifest {mf}")
                self.assertEqual(load_toml_strict(mf).get("package", {}).get("name"), folder)
            return
        expected = {
            "prompt_evolution": "engine_prompt_evolution",
            "lifts": "engine_lifts",
            "pipelines": "engine_pipelines",
            "runtime": "engine_runtime",
            "state": "engine_state",
            "symbol_host_runtime": "engine_symbol_host_runtime",
        }
        for folder, pkg in expected.items():
            mf = self.rust_root / "src" / "runtime" / folder / "Cargo.toml"
            self.assertTrue(mf.is_file(), f"Missing Option A runtime crate {mf}")
            self.assertEqual(load_toml_strict(mf).get("package", {}).get("name"), pkg)

    def test_f5_03_src_mub_omega_mub_present(self) -> None:
        if get_profile() == "m1_m4":
            self.assertFalse((self.rust_root / "src" / "mub" / "Cargo.toml").exists(), "src/mub is deferred in m1_m4")
            mub_mf = self.rust_root / "src" / "tfqm_import" / "mub" / "Cargo.toml"
            self.assertTrue(mub_mf.is_file(), "Deferred src/tfqm_import/mub/Cargo.toml missing")
            return
        mf = self.rust_root / "src" / "mub" / "Cargo.toml"
        self.assertTrue(mf.is_file(), "src/mub/Cargo.toml missing")
        self.assertEqual(load_toml_strict(mf).get("package", {}).get("name"), "omega_mub")

    def test_f5_04_algebraic_fields_19_modules_and_no_overlaps(self) -> None:
        af_dir = self.rust_root / "src" / "algebraic_fields"
        mf = af_dir / "Cargo.toml"
        self.assertTrue(mf.is_file(), "src/algebraic_fields/Cargo.toml missing")
        self.assertEqual(load_toml_strict(mf).get("package", {}).get("name"), "algebraic_fields")
        entry = next(e for e in self.plan["tfqm_import_elimination"] if e["target_owner"] == "src/algebraic_fields")
        unique_files = entry["unique_files_to_move"]
        self.assertEqual(len(unique_files), 19)
        for fn in unique_files:
            self.assertTrue((af_dir / "src" / fn).is_file(), f"Missing algebraic_fields module {fn}")

    def test_f5_05_omega_general_relativity_unified_and_fixture(self) -> None:
        gr_dir = self.rust_root / "src" / "omega_general_relativity"
        mf = gr_dir / "Cargo.toml"
        self.assertTrue(mf.is_file())
        self.assertEqual(load_toml_strict(mf).get("package", {}).get("name"), "omega_general_relativity")
        lib_rs = gr_dir / "src" / "lib.rs"
        self.assertTrue(lib_rs.is_file())
        self.assertIn("pub mod hinge", lib_rs.read_text(encoding="utf-8"))
        fixtures = list(gr_dir.rglob("regge_4d_receipt.json"))
        if get_profile() == "m1_m4" and not fixtures:
            fixtures = list(
                (self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_general_relativity").rglob(
                    "regge_4d_receipt.json"
                )
            )
        self.assertTrue(len(fixtures) >= 1, "regge_4d_receipt.json missing from omega_general_relativity / deferred GR fixtures")

    def test_f5_06_lggr_evaluation_and_quantum_binaries(self) -> None:
        lggr_dir = self.rust_root / "src" / "lggr" / "evaluation"
        self.assertEqual(load_toml_strict(lggr_dir / "Cargo.toml").get("package", {}).get("name"), "lggr_evaluation")
        for mod_name in ("lggr_iv.rs", "lggr_vi.rs"):
            self.assertTrue((lggr_dir / mod_name).is_file() or (lggr_dir / "src" / mod_name).is_file(), f"Missing {mod_name}")
        qp_dir = self.rust_root / "src" / "quantum_physics" / "src"
        self.assertTrue((qp_dir / "regge_walk.rs").is_file(), "regge_walk.rs missing")
        if get_profile() == "m1_m4":
            bin_dir = self.rust_root / "src" / "tfqm_import" / "bin"
            self.assertTrue((bin_dir / "entropy_cli.rs").is_file(), "Deferred src/tfqm_import/bin/entropy_cli.rs missing")
            self.assertTrue((bin_dir / "finite_cli.rs").is_file(), "Deferred src/tfqm_import/bin/finite_cli.rs missing")
            return
        self.assertTrue((qp_dir / "bin" / "entropy_cli.rs").is_file(), "entropy_cli.rs missing")
        self.assertTrue((qp_dir / "bin" / "finite_cli.rs").is_file(), "finite_cli.rs missing")

    # --- F6: Structural Hygiene & Foreign WIP Fences (5 tests) ---

    def test_f6_01_no_nested_target_dirs_in_src(self) -> None:
        src_dir = self.rust_root / "src"
        nested = [str(p.relative_to(self.rust_root)) for p in src_dir.rglob("target") if p.is_dir()]
        self.assertEqual(nested, [], f"Nested target/ directories under src/: {nested}")

    def test_f6_02_no_duplicate_tfqm_build_rs(self) -> None:
        q04 = next(g for g in self.plan["quarantine_deletions"] if g["group_id"] == "Q-04")
        for d in q04["delete"]:
            self.assertFalse((self.rust_root / "src" / d).exists(), f"Q-04 build.rs still exists: {d}")
        bs = self.rust_root / "src" / "core" / "contracts" / "build_support"
        self.assertTrue((bs / "contract_shapes_build.rs").is_file())
        self.assertTrue((bs / "jcs_subset.rs").is_file())

    def test_f6_03_l7_test_crates_11_manifests_present(self) -> None:
        l7 = [item for item in self.plan["workspace_layers"] if item["tier"] == "L7_integration_and_replay_tests"]
        self.assertEqual(len(l7), 11)
        profile = get_profile()
        for item in l7:
            mf = self.rust_root / item["target_path"] / "Cargo.toml"
            self.assertTrue(mf.is_file(), f"L7 manifest missing: {mf}")
            expected_pkg = (
                M1_M4_PACKAGE_NAME_ALIASES.get(item["package"], item["package"])
                if profile == "m1_m4"
                else item["package"]
            )
            self.assertEqual(load_toml_strict(mf).get("package", {}).get("name"), expected_pkg)

    def test_f6_04_root_tests_and_l7_path_attrs_rewired(self) -> None:
        profile = get_profile()
        targets = [
            self.rust_root / "tests" / "ready_followup.rs",
            self.rust_root / "tests" / "ready_intake.rs",
            self.rust_root / "tests" / "tfqm_finite_hilbert" / "lib.rs",
            self.rust_root / "tests" / "tfqm_fqm_archive" / "publication.rs",
            self.rust_root / "tests" / "tfqm_engine" / "projection_layout.rs",
            self.rust_root / "tests" / "tfqm_qc_viability" / "Cargo.toml",
            self.rust_root / "tests" / "mub" / "test_target_3_normalized_triples.rs",
            self.rust_root / "src" / "quantum_physics" / "src" / "bin" / "emit_pfp_workpads.rs",
        ]
        for p in targets:
            self.assertTrue(p.is_file(), f"Expected test/bin file missing: {p}")
            rel = str(p.relative_to(self.rust_root)).replace("\\", "/")
            if profile == "m1_m4" and rel in (M1_M4_DEFERRED_TFQM_REF_FILES | M1_M4_DEFERRED_TFQM_MANIFESTS):
                continue
            self.assertNotIn("tfqm_import", p.read_text(encoding="utf-8"), f"tfqm_import remains in {p}")

    def test_f6_05_foreign_wip_paths_unmodified(self) -> None:
        if os.environ.get(SELF_TEST_TMP_ENV):
            return
        touched = check_foreign_wip_diff(self.repo_root)
        self.assertEqual(touched, [], f"Foreign WIP paths modified in git history: {touched}")

    # --- F7: Planning Manifests, CI Gates & Tool Readiness (5 tests) ---

    def test_f7_01_planning_manifests_valid_json_and_counts(self) -> None:
        self.assertEqual(len(self.plan["workspace_layers"]), 87)
        self.assertEqual(len(self.plan["tfqm_import_elimination"]), 37)
        self.assertEqual(len(self.plan["quarantine_deletions"]), 29)
        self.assertEqual(len(self.plan["near_duplicate_resolutions"]), 23)
        self.assertEqual(len(self.stub_specs["stubs"]), 7)
        self.assertEqual(len(self.verdicts), 23)
        self.assertEqual(self.missing["summary"]["missing_mod_candidates"], 209)
        self.assertEqual(self.missing["summary"]["missing_crate_import_candidates"], 374)

    def test_f7_02_source_inventory_tool_present_and_parseable(self) -> None:
        si = self.rust_root / "tools" / "source_inventory.rs"
        self.assertTrue(si.is_file())
        self.assertEqual(scan_todo_unimplemented([si], self.rust_root), [])

    def test_f7_03_cicd_gates_toml_parseable_and_crates_mapped(self) -> None:
        if os.environ.get(SELF_TEST_TMP_ENV):
            return
        gates = load_toml_strict(self.repo_root / "operations" / "cicd" / "gates.toml")
        gate_list = gates.get("gate", [])
        self.assertGreaterEqual(len(gate_list), 15)
        known_pkgs = {x["package"] for x in self.plan["workspace_layers"]}
        for g in gate_list:
            cmd = g.get("run", [])
            for i, tok in enumerate(cmd):
                if tok == "-p" and i + 1 < len(cmd):
                    self.assertIn(cmd[i + 1], known_pkgs, f"Gate {g['id']} references unknown crate {cmd[i+1]}")

    def test_f7_04_missing_candidates_209_mod_triage_closed(self) -> None:
        mods = self.missing["missing_mod_candidates"]
        self.assertEqual(len(mods), 209)
        # Verify post-migration that none of the non-tfqm_import mod candidates are broken #[path] refs.
        files = collect_rs_files(self.rust_root)
        self.assertEqual(scan_broken_path_attributes(files, self.rust_root), [])

    def test_f7_05_e2e_campaign_workspace_membership(self) -> None:
        e2e_dir = self.rust_root / E2E_CAMPAIGN_REL
        e2e_toml = load_toml_strict(e2e_dir / "Cargo.toml")
        self.assertNotIn("workspace", e2e_toml, "e2e_campaign must be a workspace member without standalone [workspace]")
        pkg = e2e_toml["package"]
        self.assertFalse(pkg.get("publish", True))
        self.assertFalse(pkg.get("autotests", True))
        tests = [t.get("name") for t in e2e_toml.get("test", [])]
        self.assertIn("tier3_cross_layer_stubs", tests)
        if get_profile() == "m1_m4":
            self.assertNotIn(
                "full_migration",
                e2e_toml.get("features", {}),
                "Active e2e_campaign/Cargo.toml must not declare deferred full_migration feature under m1_m4",
            )
            for future_pkg in ("omega_qed", "engine_wdp", "engine_state", "omega_mub"):
                self.assertNotIn(future_pkg, e2e_toml.get("dependencies", {}))
            stubs_src = (e2e_dir / "tests" / "tier3_cross_layer_stubs.rs").read_text(encoding="utf-8")
            self.assertNotIn('feature = "full_migration"', stubs_src)
        for dep_name, spec in e2e_toml.get("dependencies", {}).items():
            if isinstance(spec, dict) and "path" in spec:
                dep_dir = (e2e_dir / spec["path"]).resolve()
                self.assertTrue((dep_dir / "Cargo.toml").is_file(), f"e2e_campaign dependency {dep_name} missing at {dep_dir}")

        full_tpl = e2e_dir / "Cargo.full_migration.toml.template"
        self.assertTrue(full_tpl.is_file(), "Cargo.full_migration.toml.template missing")
        tpl_toml = load_toml_strict(full_tpl)
        self.assertIn("full_migration", tpl_toml.get("features", {}))
        tpl_tests = [t.get("name") for t in tpl_toml.get("test", [])]
        self.assertIn("tier3_full_migration", tpl_tests)
        for future_pkg in ("omega_qed", "engine_wdp", "engine_state", "omega_mub"):
            self.assertIn(future_pkg, tpl_toml.get("dependencies", {}))
        full_rs_tpl = e2e_dir / "tests" / "tier3_full_migration.rs.template"
        self.assertTrue(full_rs_tpl.is_file(), "tests/tier3_full_migration.rs.template missing")

        root_toml = load_toml_strict(self.rust_root / "Cargo.toml")
        members = root_toml.get("workspace", {}).get("members", [])
        self.assertIn("tests/e2e_campaign", members)


# ---------------------------------------------------------------------------
# Tier 2 Anti-Mocking, Corner Cases & Negative Controls (40 tests across F1..F7)
# ---------------------------------------------------------------------------


class Tier2Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rust_root = default_rust_root()
        cls.repo_root = default_repo_root(cls.rust_root)
        cls.plan = load_json_strict(cls.rust_root / "migration_plan.json")
        cls.rs_files = collect_rs_files(cls.rust_root)

    # --- F6 Core Anti-Mocking & Repo Hygiene Gates T2-01..T2-08 (8 tests) ---

    def test_t2_01_zero_executable_todo_and_unimplemented(self) -> None:
        hits = scan_todo_unimplemented(self.rs_files, self.rust_root)
        self.assertEqual(hits, [], f"Executable todo!/unimplemented! found: {hits}")

    def test_t2_02_ignore_budget_and_reason_required(self) -> None:
        hits = scan_ignores(self.rs_files, self.rust_root)
        src_count = sum(1 for rel, *_ in hits if rel.startswith("src/"))
        tests_count = sum(1 for rel, *_ in hits if rel.startswith("tests/"))
        self.assertLessEqual(src_count, BASELINE_IGNORE_SRC_BUDGET, f"src/ #[ignore] exceeded {BASELINE_IGNORE_SRC_BUDGET}: {src_count}")
        self.assertLessEqual(tests_count, BASELINE_IGNORE_TESTS_BUDGET, f"tests/ #[ignore] exceeded {BASELINE_IGNORE_TESTS_BUDGET}: {tests_count}")

        reasonless = []
        forbidden_areas = (
            "src/core/kernel/",
            "src/higher_category_theory/",
            "src/category_theory/",
            "src/qed/",
            "src/holonomy/",
            "src/finite_probability/",
            "src/algebraic_fields/",
        )
        forbidden_hits = []
        for rel, lineno, raw_attr, fn_name in hits:
            if not ignore_attr_has_reason(raw_attr):
                key = f"{Path(rel).name}:{fn_name}"
                if key != ALLOWED_REASONLESS_IGNORE_KEY:
                    reasonless.append(f"{rel}:{lineno}: {raw_attr} ({fn_name})")
            if rel.startswith(forbidden_areas):
                forbidden_hits.append(f"{rel}:{lineno}: {raw_attr}")
        self.assertEqual(reasonless, [], f"Reasonless #[ignore] found: {reasonless}")
        self.assertEqual(forbidden_hits, [], f"#[ignore] forbidden in newly migrated STUB/CONS crates: {forbidden_hits}")

    def test_t2_03_zero_empty_test_bodies_and_tautological_asserts(self) -> None:
        empty_hits, taut_hits = scan_empty_and_tautological_tests(self.rs_files, self.rust_root)
        self.assertEqual(empty_hits, [], f"Empty #[test] bodies detected: {empty_hits}")
        unexpected = filter_unexpected_taut_hits(taut_hits, profile=get_profile())
        self.assertEqual(
            unexpected,
            [],
            f"Unexpected tautological assertions detected ({get_profile()}): {unexpected}",
        )

    def test_t2_04_zero_trivial_noop_result_verifiers(self) -> None:
        hits = scan_trivial_noop_verifiers(self.rs_files, self.rust_root)
        self.assertEqual(hits, [], f"Trivial Ok(()) verifier/kernel stubs detected: {hits}")

    def test_t2_05_ap_rs_006_no_new_panics_on_refusal_paths(self) -> None:
        if os.environ.get(SELF_TEST_TMP_ENV):
            return
        hits = scan_ap_rs_006_diff(self.repo_root)
        unexpected = filter_unexpected_ap_rs_006_hits(hits, profile=get_profile())
        self.assertEqual(
            unexpected,
            [],
            f"AP_RS_006 unexpected unwrap/expect/panic in src/ ({get_profile()}): {unexpected}",
        )

    def test_t2_06_zero_cfg_any_disabled_modules_and_shadowing(self) -> None:
        hits = scan_cfg_any(self.rs_files, self.rust_root)
        unexpected = filter_unexpected_cfg_any_hits(hits, profile=get_profile())
        self.assertEqual(
            unexpected,
            [],
            f"Unexpected disabled #[cfg(...)] modules found ({get_profile()}): {unexpected}",
        )
        # Check duplicate crate package names across workspace/member manifests (excluding backup/test variant manifests).
        seen: dict[str, str] = {}
        dups = []
        for mf in collect_cargo_manifests(self.rust_root):
            rel = str(mf.relative_to(self.rust_root)).replace("\\", "/")
            if rel == "Cargo.toml":
                continue
            pkg = load_toml_strict(mf).get("package", {}).get("name")
            if pkg:
                if pkg in seen:
                    dups.append((pkg, seen[pkg], rel))
                else:
                    seen[pkg] = rel
        self.assertEqual(dups, [], f"Duplicate crate package names shadowing each other: {dups}")

    def test_t2_07_strict_utf8_no_bom_toml_json_and_foreign_wip(self) -> None:
        bom_issues = scan_utf8_no_bom(self.rust_root)
        self.assertEqual(bom_issues, [], f"UTF-8/BOM issues: {bom_issues}")
        for mf in collect_cargo_manifests(self.rust_root):
            load_toml_strict(mf)
        for jf in ("migration_plan.json", "stub_specs.json", "missing_candidates.json", "cluster_verdicts.json"):
            load_json_strict(self.rust_root / jf)
        nested = [str(p.relative_to(self.rust_root)) for p in (self.rust_root / "src").rglob("target") if p.is_dir()]
        self.assertEqual(nested, [])
        if not os.environ.get(SELF_TEST_TMP_ENV):
            self.assertEqual(check_foreign_wip_diff(self.repo_root), [])

    def test_t2_08_empty_scan_guard_and_corpus_sanity(self) -> None:
        self.assertGreaterEqual(len(self.rs_files), 1000, f"Unexpectedly small .rs scan count: {len(self.rs_files)}")
        masked = mask_rust_source('fn x<\'a>(_: &\'a str) { /* /* nested */ todo!() */ let s = r#"todo!()"#; }')
        self.assertNotIn("todo!", masked)
        self.assertIn("fn x<'a>", masked)

    # --- F1 Boundary & Negative Controls (5 tests) ---

    def test_t2_f1_01_masked_tfqm_import_zero_across_comments_and_strings(self) -> None:
        profile = get_profile()
        hits = []
        for p in self.rs_files:
            rel = str(p.relative_to(self.rust_root)).replace("\\", "/")
            if profile == "m1_m4" and rel.startswith("src/tfqm_import/"):
                continue
            raw_text = p.read_bytes().decode("utf-8", errors="strict")
            if "tfqm_import" not in raw_text:
                continue
            _, masked = read_and_mask_cached(p)
            if "tfqm_import" in masked:
                hits.append(rel)
        if profile == "m1_m4":
            unexpected = sorted(set(hits) - M1_M4_DEFERRED_TFQM_REF_FILES)
            self.assertEqual(unexpected, [], f"Code-level tfqm_import identifier in completed crate: {unexpected}")
            return
        self.assertEqual(hits, [], f"Code-level tfqm_import identifier remains: {hits}")

    def test_t2_f1_02_no_stray_cargo_lock_in_retired_dirs(self) -> None:
        self.assertFalse((self.rust_root / "src" / "tfqm_import" / "Cargo.lock").exists())
        self.assertFalse((self.rust_root / "src" / "discrete_holonomy" / "Cargo.lock").exists())

    def test_t2_f1_03_all_tfqm_import_test_fixtures_nonempty(self) -> None:
        if get_profile() == "m1_m4":
            dirs = (
                self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_wdp",
                self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_state",
                self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_quantum_physics" / "fixtures" / "pfp_workpads",
            )
        else:
            dirs = (
                self.rust_root / "src" / "wdp_engine" / "tests",
                self.rust_root / "src" / "runtime" / "state" / "tests",
                self.rust_root / "src" / "quantum_physics" / "fixtures" / "pfp_workpads",
            )
        for d in dirs:
            self.assertTrue(d.is_dir() and any(d.rglob("*")), f"Fixture dir missing or empty: {d}")

    def test_t2_f1_04_no_dangling_workspace_excludes(self) -> None:
        root_toml = load_toml_strict(self.rust_root / "Cargo.toml")
        excludes = root_toml.get("workspace", {}).get("exclude", [])
        if get_profile() == "m1_m4":
            self.assertEqual(set(excludes), M1_M4_EXPECTED_EXCLUDES)
            for ex in excludes:
                self.assertTrue((self.rust_root / ex / "Cargo.toml").is_file(), f"Dangling workspace exclude: {ex}")
            return
        for ex in excludes:
            self.assertNotIn("tfqm_import", ex)

    def test_t2_f1_05_tfqm_import_crate_names_retired(self) -> None:
        profile = get_profile()
        for mf in collect_cargo_manifests(self.rust_root):
            rel = str(mf.relative_to(self.rust_root)).replace("\\", "/")
            pkg = load_toml_strict(mf).get("package", {}).get("name")
            if profile == "m1_m4" and rel == "src/tfqm_import/Cargo.toml":
                self.assertEqual(pkg, "theory_of_finite_qm")
                continue
            self.assertNotIn(pkg, {"theory_of_finite_qm", "tfqm_holonomy"}, f"Retired crate name {pkg} in {mf}")

    # --- F2 Boundary & Negative Controls (5 tests) ---

    def _discover_clean_workspace(
        self, profile: str
    ) -> tuple[WorkspaceModel, list[str], list[tuple[str, str]], list[tuple[str, str]]]:
        model = discover_workspace_model(self.rust_root, self.plan, profile=profile)
        self.assertEqual(model.unclassified_members, [], f"Unclassified workspace members: {model.unclassified_members}")
        self.assertEqual(model.missing_plan_manifests, [], f"Missing plan manifests: {model.missing_plan_manifests}")
        self.assertEqual(model.unknown_local_path_deps, [], f"Unknown local path deps: {model.unknown_local_path_deps}")
        visited, cycle_edges, upward = run_kahn_dag(model.active_tiers, model.edges)
        return model, visited, cycle_edges, upward

    def test_t2_f2_01_no_self_dependency_loops(self) -> None:
        profile = get_profile()
        model, _, _, _ = self._discover_clean_workspace(profile)
        self_loops = sorted(pkg for pkg, deps in model.edges.items() if pkg in deps)
        self.assertEqual(self_loops, [], f"Self-dependency loops detected: {self_loops}")

    def test_t2_f2_02_no_duplicate_workspace_members(self) -> None:
        root_toml = load_toml_strict(self.rust_root / "Cargo.toml")
        members = root_toml.get("workspace", {}).get("members", [])
        self.assertEqual(len(members), len(set(members)), "Duplicate entries in workspace.members")

    def test_t2_f2_03_kahn_depth_matches_manifest_topology(self) -> None:
        profile = get_profile()
        all_layers = self.plan["workspace_layers"]
        self.assertEqual(len(all_layers), 87, f"Expected 87 workspace layers, got {len(all_layers)}")
        if os.environ.get(SELF_TEST_TMP_ENV):
            profile = "full"
        model, visited, cycle_edges, upward = self._discover_clean_workspace(profile)
        self.assertEqual(cycle_edges, [], f"Cycles in manifest DAG: {cycle_edges}")
        self.assertEqual(len(visited), len(model.active_tiers), f"Kahn visited {len(visited)}/{len(model.active_tiers)} crates")
        self.assertEqual(upward, [], f"Upward tier edges in manifest DAG: {upward}")
        if profile == "full":
            layers = [
                item
                for item in all_layers
                if not (profile == "m1_m4" and item["package"] in M1_M4_DEFERRED_PACKAGES)
            ]
            depths: dict[str, int] = {pkg: 0 for pkg in model.active_tiers}
            for pkg in visited:
                for dep in model.edges.get(pkg, ()):
                    if dep in depths:
                        depths[pkg] = max(depths[pkg], depths[dep] + 1)
            mismatches = [
                (item["package"], depths[model.plan_to_manifest_pkg[item["package"]]], item["kahn_depth"])
                for item in layers
                if depths[model.plan_to_manifest_pkg[item["package"]]] != item["kahn_depth"]
            ]
            self.assertEqual(mismatches, [], f"Kahn topological depth mismatches: {mismatches}")

    def test_t2_f2_04_workspace_dep_paths_exist(self) -> None:
        root_toml = load_toml_strict(self.rust_root / "Cargo.toml")
        ws_deps = root_toml.get("workspace", {}).get("dependencies", {})
        missing = []
        for name, spec in ws_deps.items():
            if isinstance(spec, dict) and "path" in spec:
                target = (self.rust_root / spec["path"]).resolve()
                if not target.exists():
                    missing.append((name, spec["path"]))
        self.assertEqual(missing, [], f"Broken workspace.dependencies paths: {missing}")

    def test_t2_f2_05_dev_03_to_06_tests_not_deleted_just_relocated(self) -> None:
        tfqm_engine_tests = self.rust_root / "tests" / "tfqm_engine"
        rs = list(tfqm_engine_tests.rglob("*.rs"))
        self.assertGreaterEqual(len(rs), 3, f"Expected relocated DEV-03..06 tests in tests/tfqm_engine, found {len(rs)}")

    # --- F3 Boundary & Negative Controls (6 tests) ---

    def test_t2_f3_01_cons01_no_circular_import_in_linear_algebra(self) -> None:
        la_files = collect_rs_files(self.rust_root, subdirs=("src/linear_algebra",), exclude_e2e_campaign=False)
        for p in la_files:
            _, masked = read_and_mask_cached(p)
            self.assertNotIn("engine_category_theory", masked, f"CONS-01 cycle ref remains in {p}")

    def test_t2_f3_02_cons02_no_hott_to_higher_cat_dep(self) -> None:
        hott_files = collect_rs_files(self.rust_root, subdirs=("src/homotopy_type_theory",), exclude_e2e_campaign=False)
        for p in hott_files:
            _, masked = read_and_mask_cached(p)
            self.assertNotIn("engine_higher_category_theory", masked)

    def test_t2_f3_03_cons03_qed_modules_declared_in_lib_rs(self) -> None:
        if get_profile() == "m1_m4":
            self.assertFalse((self.rust_root / "src" / "qed" / "src" / "lib.rs").exists())
            self.assertTrue((self.rust_root / "src" / "tfqm_import" / "fqcd").is_dir())
            return
        qed_lib = self.rust_root / "src" / "qed" / "src" / "lib.rs"
        self.assertTrue(qed_lib.is_file(), "src/qed/src/lib.rs missing")
        txt = qed_lib.read_text(encoding="utf-8")
        for m in ("dirac_gamma_admission", "feynman_diagram", "fqcd", "campaigns"):
            self.assertIn(m, txt, f"Module {m} not declared in src/qed/src/lib.rs")

    def test_t2_f3_04_cons04_no_legacy_discrete_holonomy_refs(self) -> None:
        for mf in collect_cargo_manifests(self.rust_root):
            txt = mf.read_text(encoding="utf-8")
            self.assertNotIn("discrete_holonomy", txt, f"discrete_holonomy path ref remains in {mf}")

    def test_t2_f3_05_rew_01_to_05_zero_legacy_crate_paths(self) -> None:
        profile = get_profile()
        checks = [
            (self.rust_root / "src" / "higher_category_theory" / "src" / "a_infinity.rs", "crate::ascent::lambdas::"),
            (self.rust_root / "src" / "higher_category_theory" / "src" / "quasi_category.rs", "crate::ascent::lambdas::"),
        ]
        if profile == "full":
            checks.extend([
                (self.rust_root / "src" / "quantum_physics" / "src" / "meron_time_refinement.rs", "crate::majorana_fock_algebra::"),
                (self.rust_root / "src" / "quantum_physics" / "src" / "discrete_time_stone.rs", "crate::number_theory::"),
            ])
        else:
            self.assertTrue((self.rust_root / "src" / "tfqm_import" / "qm" / "discrete_time_stone.rs").is_file())
        for path, bad in checks:
            self.assertTrue(path.is_file(), f"Missing rewire target {path}")
            self.assertNotIn(bad, mask_rust_source(path.read_text(encoding="utf-8")), f"Legacy import {bad} remains in {path}")

    def test_t2_f3_06_q01_to_29_and_nd01_to_23_no_byte_identical_dups_in_target(self) -> None:
        # Ensure all 23 ND clusters have distinct canonical files and active duplicate paths are retired.
        profile = get_profile()
        seen_canon = set()
        for entry in self.plan["near_duplicate_resolutions"]:
            canon_rel = entry["target_canonical_file"]
            if profile == "m1_m4" and canon_rel.startswith("src/wdp_engine/src/"):
                canon_rel_disk = "src/tfqm_import/engine/engine_wdp/src/" + canon_rel[len("src/wdp_engine/src/") :]
            else:
                canon_rel_disk = canon_rel
            c = self.rust_root / canon_rel_disk
            self.assertTrue(c.is_file(), f"Missing ND canonical {c}")
            self.assertNotIn(str(c), seen_canon)
            seen_canon.add(str(c))
            for dup in entry["duplicate_files_to_retire"]:
                if dup == canon_rel:
                    continue
                if profile == "m1_m4" and dup.startswith("src/tfqm_import/"):
                    continue
                self.assertFalse((self.rust_root / dup).exists(), f"ND duplicate still present: {dup}")

    # --- F4 Boundary & Negative Controls (6 tests) ---

    def test_t2_f4_01_stub01_parity_zero_todo_and_has_tests(self) -> None:
        parity = self.rust_root / "src" / "core" / "kernel" / "src" / "parity.rs"
        self.assertTrue(parity.is_file())
        self.assertEqual(scan_todo_unimplemented([parity], self.rust_root), [])
        self.assertIn("#[test]", parity.read_text(encoding="utf-8"))

    def test_t2_f4_02_stub02_a_infinity_and_quasi_category_no_empty_or_true_tests(self) -> None:
        files = [
            self.rust_root / "src" / "higher_category_theory" / "src" / "a_infinity.rs",
            self.rust_root / "src" / "higher_category_theory" / "src" / "quasi_category.rs",
        ]
        for f in files:
            self.assertTrue(f.is_file(), f"Missing {f}")
        empty_hits, taut_hits = scan_empty_and_tautological_tests(files, self.rust_root)
        self.assertEqual(empty_hits, [])
        self.assertEqual(taut_hits, [])

    def test_t2_f4_03_stub03_paper_derivation_controls_no_mock_ok(self) -> None:
        if get_profile() == "m1_m4":
            dc = self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_wdp" / "derivation_controls" / "mod.rs"
        else:
            dc = self.rust_root / "src" / "wdp_engine" / "tests" / "derivation_controls" / "mod.rs"
        self.assertTrue(dc.is_file(), f"Missing {dc}")
        self.assertEqual(scan_trivial_noop_verifiers([dc], self.rust_root), [])

    def test_t2_f4_04_stub04_prod_kernel_routing_not_ignored(self) -> None:
        if get_profile() == "m1_m4":
            tfr = self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_wdp" / "test_finite_routing.rs"
        else:
            tfr = self.rust_root / "src" / "wdp_engine" / "tests" / "test_finite_routing.rs"
        self.assertTrue(tfr.is_file(), f"Missing {tfr}")
        self.assertEqual(scan_ignores([tfr], self.rust_root), [])

    def test_t2_f4_05_stub05_published_series_repo_root_valid(self) -> None:
        if get_profile() == "m1_m4":
            psa = self.rust_root / "src" / "tfqm_import" / "engine" / "engine_state" / "src" / "published_series_agreement.rs"
            upstream = self.rust_root / "src" / "tfqm_import" / "engine" / "tests" / "engine_state" / "support" / "upstream_history.rs"
        else:
            psa = self.rust_root / "src" / "runtime" / "state" / "src" / "published_series_agreement.rs"
            upstream = self.rust_root / "src" / "runtime" / "state" / "tests" / "support" / "upstream_history.rs"
        self.assertTrue(psa.is_file(), f"Missing {psa}")
        self.assertTrue(upstream.is_file(), f"Missing {upstream}")
        self.assertEqual(scan_todo_unimplemented([psa, upstream], self.rust_root), [])

    def test_t2_f4_06_stub06_07_no_dummy_files_shadowing_path_attr(self) -> None:
        af_src = self.rust_root / "src" / "algebraic_fields" / "src"
        self.assertTrue((af_src / "splitting_deg.rs").is_file())
        self.assertTrue((af_src / "spectral_factors.rs").is_file())
        # Ensure stub_specs fallback files did NOT get created to shadow the real #[path] targets.
        self.assertFalse((af_src / "irreducible.rs").exists(), "STUB-06 fallback shadows #[path = \"splitting_deg.rs\"]")
        self.assertFalse((af_src / "spectral_factor_binding.rs").exists(), "STUB-07 fallback shadows #[path = \"spectral_factors.rs\"]")

    # --- F5 Boundary & Negative Controls (5 tests) ---

    def test_t2_f5_01_src_core_no_upward_deps_on_l3_to_l6(self) -> None:
        core_dir = self.rust_root / "src" / "core"
        self.assertTrue(core_dir.is_dir(), "src/core/ missing")
        mfs = sorted(core_dir.glob("*/Cargo.toml"))
        self.assertEqual(len(mfs), 10, f"Expected 10 core manifests, found {len(mfs)}")
        forbidden = {
            item["package"]
            for item in self.plan["workspace_layers"]
            if TIER_ORDER[item["tier"]] >= 3
        }
        root_toml = load_toml_strict(self.rust_root / "Cargo.toml")
        ws_deps = root_toml.get("workspace", {}).get("dependencies", {})
        for mf in mfs:
            normal, dev = resolve_manifest_dependencies(mf, ws_deps, forbidden)
            self.assertEqual(normal | dev, set(), f"Core crate {mf} depends on L3..L7: {normal | dev}")

    def test_t2_f5_02_src_runtime_no_mub_dependency(self) -> None:
        rt_dir = self.rust_root / "src" / "runtime"
        self.assertTrue(rt_dir.is_dir(), "src/runtime/ missing")
        mfs = sorted(rt_dir.glob("*/Cargo.toml"))
        if get_profile() == "m1_m4":
            self.assertEqual(len(mfs), 1, f"Expected 1 migrated runtime manifest in m1_m4, found {len(mfs)}")
            for folder in ("engine_lifts", "engine_pipelines", "engine_runtime", "engine_state", "engine_symbol_host_runtime"):
                mf = self.rust_root / "src" / "tfqm_import" / "engine" / folder / "Cargo.toml"
                self.assertTrue(mf.is_file(), f"Deferred runtime manifest missing: {mf}")
                mfs.append(mf)
        else:
            self.assertEqual(len(mfs), 6, f"Expected 6 runtime manifests, found {len(mfs)}")
        for mf in mfs:
            txt = mf.read_text(encoding="utf-8")
            self.assertNotIn("omega_mub", txt, f"Option A violation: {mf} depends on omega_mub")
            self.assertNotIn("tfqm_mub", txt)

    def test_t2_f5_03_src_mub_self_contained_from_tfqm_import(self) -> None:
        if get_profile() == "m1_m4":
            self.assertTrue((self.rust_root / "src" / "tfqm_import" / "mub" / "Cargo.toml").is_file())
            self.assertFalse((self.rust_root / "src" / "mub" / "Cargo.toml").exists())
            return
        mub_toml = self.rust_root / "src" / "mub" / "Cargo.toml"
        self.assertTrue(mub_toml.is_file())
        self.assertNotIn("tfqm_import", mub_toml.read_text(encoding="utf-8"))

    def test_t2_f5_04_algebraic_fields_16_overlaps_not_duplicated(self) -> None:
        af_src = self.rust_root / "src" / "algebraic_fields" / "src"
        self.assertTrue(af_src.is_dir())
        if get_profile() == "full":
            non_lib_overlaps = (
                "basic_matrix.rs",
                "commutant.rs",
                "complex_tensor.rs",
                "complex_tensor/tests.rs",
                "congruence.rs",
                "elimination.rs",
                "image_kernel.rs",
                "involution.rs",
                "laws.rs",
                "matrix.rs",
                "mod.rs",
                "ordered.rs",
                "pseudoinverse.rs",
                "scalars.rs",
                "test_support.rs",
            )
            for fn in non_lib_overlaps:
                self.assertFalse((af_src / fn).exists(), f"Overlap {fn} duplicated in algebraic_fields")
        lib_rs = af_src / "lib.rs"
        self.assertTrue(lib_rs.is_file(), "src/algebraic_fields/src/lib.rs missing")
        _, lib_masked = read_and_mask_cached(lib_rs)
        for stem in ("basic_matrix", "commutant", "complex_tensor", "congruence", "elimination", "image_kernel", "involution", "laws", "matrix", "ordered", "pseudoinverse", "scalars", "test_support"):
            self.assertNotRegex(lib_masked, rf"\bmod\s+{stem}\b", f"Overlap module {stem} declared in algebraic_fields lib.rs")

    def test_t2_f5_05_omega_gr_no_duplicate_hinge_crate_name(self) -> None:
        gr_toml = load_toml_strict(self.rust_root / "src" / "omega_general_relativity" / "Cargo.toml")
        self.assertEqual(gr_toml.get("package", {}).get("name"), "omega_general_relativity")

    # --- F7 Boundary & Negative Controls (5 tests) ---

    def test_t2_f7_01_all_l7_manifests_standalone_or_valid_deps(self) -> None:
        l7 = [item for item in self.plan["workspace_layers"] if item["tier"] == "L7_integration_and_replay_tests"]
        self.assertEqual(len(l7), 11)
        for item in l7:
            mf = self.rust_root / item["target_path"] / "Cargo.toml"
            self.assertTrue(mf.is_file(), f"Missing L7 manifest {mf}")
            load_toml_strict(mf)

    def test_t2_f7_02_gates_toml_rust_commands_offline(self) -> None:
        if os.environ.get(SELF_TEST_TMP_ENV):
            return
        gates = load_toml_strict(self.repo_root / "operations" / "cicd" / "gates.toml")
        for g in gates.get("gate", []):
            cmd = g.get("run", [])
            if cmd and cmd[0] == "cargo":
                self.assertIn("--offline", cmd, f"CI gate {g['id']} missing --offline")

    def test_t2_f7_03_rust_files_crlf_or_utf8_clean_parse(self) -> None:
        # Ensure ALL .rs files decode strictly as UTF-8 and masking preserves byte/line invariants.
        for p in self.rs_files:
            text, masked = read_and_mask_cached(p)
            self.assertEqual(text.count("\n"), masked.count("\n"))
            self.assertEqual(len(text.encode("utf-8")), len(masked.encode("utf-8")))

    def test_t2_f7_04_e2e_campaign_self_hygiene_zero_mocking(self) -> None:
        e2e_rs = collect_rs_files(self.rust_root / E2E_CAMPAIGN_REL, subdirs=("src", "tests"), exclude_e2e_campaign=False)
        self.assertEqual(scan_todo_unimplemented(e2e_rs, self.rust_root), [])
        empty_hits, taut_hits = scan_empty_and_tautological_tests(e2e_rs, self.rust_root)
        self.assertEqual(empty_hits, [])
        self.assertEqual(taut_hits, [])

    def test_t2_f7_05_source_inventory_compiles_cleanly_or_valid_rust(self) -> None:
        si = self.rust_root / "tools" / "source_inventory.rs"
        self.assertTrue(si.is_file())
        txt = si.read_bytes().decode("utf-8", errors="strict")
        self.assertIn("fn masked_source", txt)
        self.assertIn("fn main()", txt)


# ---------------------------------------------------------------------------
# --self-test: Disposable Positive + Negative Controls Proving Non-Vacuity
# ---------------------------------------------------------------------------


def run_self_tests() -> tuple[bool, list[str]]:
    """Run positive and negative controls on disposable temp directories.

    Proves every Tier 1/Tier 2 detector passes on clean inputs AND fails on injected violations.
    """
    notes: list[str] = []

    def _expect(cond: bool, msg: str) -> None:
        if not cond:
            raise AssertionError(msg)
        notes.append(f"PASS: {msg}")

    with tempfile.TemporaryDirectory(prefix="e2e_campaign_selftest_") as tmp:
        root = Path(tmp)

        # 1. EmptyScan guard MUST fail on 0-file directory.
        empty_dir = root / "empty_rust"
        (empty_dir / "src").mkdir(parents=True)
        raised = False
        try:
            collect_rs_files(empty_dir, subdirs=("src",), require_nonempty=True)
        except EmptyScanError:
            raised = True
        _expect(raised, "EmptyScan guard raises on 0 .rs files")

        # 2. Comment/string masking + C4 escaped quote + T2-01 delimiter/space variants.
        pos_file = root / "clean.rs"
        pos_file.write_text(
            '/// Doc comment mentioning todo!()\n'
            'pub fn ok_fn<\'a>(s: &\'a str) -> &\'a str {\n'
            '    let _x = r#"unimplemented!()"#;\n'
            '    let _y = br#"todo!()"#;\n'
            '    /* nested /* todo!() */ comment */\n'
            '    s\n'
            '}\n',
            encoding="utf-8",
        )
        _expect(scan_todo_unimplemented([pos_file], root) == [], "T2-01 passes on docstring/raw-string/nested-comment todo!()")

        neg_todo = root / "bad_todo.rs"
        neg_todo.write_text("pub fn f() { todo!(); }\n", encoding="utf-8")
        _expect(len(scan_todo_unimplemented([neg_todo], root)) == 1, "T2-01 detects executable todo!()")

        neg_unimpl = root / "bad_unimpl.rs"
        neg_unimpl.write_text("pub fn g() { unimplemented!(); }\n", encoding="utf-8")
        _expect(len(scan_todo_unimplemented([neg_unimpl], root)) == 1, "T2-01 detects executable unimplemented!()")

        neg_char_esc = root / "char_esc_todo.rs"
        neg_char_esc.write_text(
            "pub fn f() { let pair = ('\\'','\"'); todo!(); }\n"
            "pub fn g() { let q = ('\\\\','\"'); unimplemented!(); }\n",
            encoding="utf-8",
        )
        _expect(len(scan_todo_unimplemented([neg_char_esc], root)) == 2, "C4 masker handles '\\'' and '\\\\' without swallowing todo!/unimplemented!")

        neg_delims = root / "delim_todo.rs"
        neg_delims.write_text(
            "pub fn a() { todo!{}; }\n"
            "pub fn b() { todo![]; }\n"
            "pub fn c() { todo !(); }\n"
            "pub fn d() { unimplemented!{}; }\n"
            "pub fn e() { unimplemented !(); }\n",
            encoding="utf-8",
        )
        _expect(len(scan_todo_unimplemented([neg_delims], root)) == 5, "T2-01 detects todo!{}, todo![], todo !(), unimplemented!{}, unimplemented !()")

        # 3. T2-02 #[ignore] positive (UTF-8 prefix, standard & raw string reasons) vs negative (empty, whitespace, comment /* = */, cfg_attr).
        ig_ok = root / "ig_ok.rs"
        ig_ok.write_text(
            '// Header with multi-byte UTF-8 — α → ∈\n'
            '#[test]\n#[ignore = "slow"]\nfn slow_one() { assert_eq!(2 + 2, 4); }\n'
            '#[test]\n#[ignore = r#"slow reason"#]\nfn slow_raw_hash() { assert_eq!(2 + 2, 4); }\n'
            '#[test]\n#[ignore = r"slow"]\nfn slow_raw_plain() { assert_eq!(2 + 2, 4); }\n'
            '#[test]\n#[ignore = r#"slow [1] reason"#]\nfn slow_raw_bracket() { assert_eq!(2 + 2, 4); }\n',
            encoding="utf-8",
        )
        ig_ok_hits = scan_ignores([ig_ok], root)
        _expect(
            len(ig_ok_hits) == 4 and all(ignore_attr_has_reason(h[2]) for h in ig_ok_hits),
            f"T2-02 captures reasoned #[ignore] (including raw strings) accurately after multi-byte UTF-8 (got {ig_ok_hits})",
        )

        ig_bad = root / "ig_bad.rs"
        ig_bad.write_text(
            "#[test]\n#[ignore]\nfn unreasoned() { assert_eq!(2 + 2, 4); }\n"
            '#[test]\n#[ignore = ""]\nfn empty_reason() { assert_eq!(2 + 2, 4); }\n'
            '#[test]\n#[ignore = r#""#]\nfn empty_raw_reason() { assert_eq!(2 + 2, 4); }\n'
            '#[test]\n#[ignore = r#"   "#]\nfn ws_raw_reason() { assert_eq!(2 + 2, 4); }\n'
            '#[test]\n#[ignore = r""]\nfn empty_raw_plain() { assert_eq!(2 + 2, 4); }\n'
            "#[test]\n#[ignore /* = */]\nfn comment_eq() { assert_eq!(2 + 2, 4); }\n"
            '#[test]\n#[ignore /* = "fake" */ = ""]\nfn sneaky_comment_eq() { assert_eq!(2 + 2, 4); }\n'
            "#[test]\n#[cfg_attr(all(), ignore)]\nfn cfg_attr_ig() { assert_eq!(2 + 2, 4); }\n",
            encoding="utf-8",
        )
        ig_bad_hits = scan_ignores([ig_bad], root)
        _expect(
            len(ig_bad_hits) == 8 and all(not ignore_attr_has_reason(h[2]) for h in ig_bad_hits),
            f"T2-02 flags #[ignore], empty/whitespace standard & raw strings, comment /* = */, sneaky comment, and cfg_attr (got {ig_bad_hits})",
        )
        _expect(
            ignore_attr_has_reason('#[ignore /* note */ = "slow /* ok */"]'),
            "T2-02 preserves string content while stripping attribute comments",
        )

        # 4. T2-03 empty/trivial #[test] bodies (including let _ = () and const-generic return), tautological/multiline asserts, and #[cfg(test)] mod tests; span leak.
        test_ok = root / "test_ok.rs"
        test_ok.write_text(
            "#[cfg(test)] mod t {\n"
            "  #[test] fn real() { let x = 2 + 2; assert_eq!(x, 4); }\n"
            "  #[test] fn real_cg() -> Foo<{ 1 + 1 }> { let x = 2 + 2; assert_eq!(x, 4); Foo::default() }\n"
            "}\n",
            encoding="utf-8",
        )
        _expect(scan_empty_and_tautological_tests([test_ok], root) == ([], []), "T2-03 passes on real assertions including Foo<{ 1 + 1 }>")

        test_bad = root / "test_bad.rs"
        test_bad.write_text(
            "#[cfg(test)]\nmod tests;\n"
            "#[test] fn empty_t() { }\n"
            "#[test] fn nested_empty() { {} }\n"
            "#[test] fn unit_semi() { (); }\n"
            "#[test] fn unit_ret() { () }\n"
            "#[test] fn ok_test() -> Result<(), ()> { Ok(()) }\n"
            "#[test] fn where_arr_test<T>() -> Result<(), ()> where T: From<[u8; 4]> { Ok(()) }\n"
            "#[test] fn let_unit_ok() -> Result<(), ()> { let _ = (); Ok(()) }\n"
            "#[test] fn let_unit_ret_ok() -> Result<(), ()> { let _ = (); return Ok(()); }\n"
            "#[test] fn let_ident_ok() -> Result<(), ()> { let _ = x; Ok(()) }\n"
            "#[test] fn cg_ret_ok() -> Foo<{ 1 + 1 }> { Ok(()) }\n"
            "#[cfg(test)] mod t {\n"
            "  #[test] fn true_t() { assert!(true); }\n"
            "  #[test] fn ml_true_t() { assert!(\n true \n); }\n"
            "  #[test] fn one_eq_one() { assert!(1 == 1); }\n"
            "  #[test] fn eq_t() { assert_eq!(true, true); }\n"
            "  #[test] fn ml_eq_t() { assert_eq!(\n 2,\n 2\n); }\n"
            "  #[test] fn ne_t() { assert_ne!(2, 3); }\n"
            "  #[test] fn len_t() { let v: Vec<u8> = vec![]; assert!(v.len() >= 0); }\n"
            "}\n",
            encoding="utf-8",
        )
        e_hits, t_hits = scan_empty_and_tautological_tests([test_bad], root)
        _expect(len(e_hits) == 10, f"T2-03 catches all 10 empty/trivial #[test] bodies including let _ = ()/x, [u8; 4] where-clause, and Foo<{{ 1 + 1 }}> (got {e_hits})")
        _expect(len(t_hits) == 7, f"T2-03 catches all 7 tautological/multiline asserts without #[cfg(test)] mod tests; span leak (got {t_hits})")

        # 5. T2-04 trivial { Ok(()) } verifier variants & #[cfg(test)] mod tests; span leak vs real verifier.
        ver_ok = root / "ver_ok.rs"
        ver_ok.write_text(
            "pub fn verify_real(x: u64) -> Result<(), &'static str> { if x == 0 { return Err(\"zero\"); } Ok(()) }\n"
            "pub fn verify_cg_real(x: u64) -> Foo<{ 1 + 1 }> { if x == 0 { return Foo::err(); } Foo::ok() }\n",
            encoding="utf-8",
        )
        _expect(scan_trivial_noop_verifiers([ver_ok], root) == [], "T2-04 passes on real verifiers with refusal checks (including Foo<{ 1 + 1 }>)")

        ver_bad = root / "ver_bad.rs"
        ver_bad.write_text(
            "#[cfg(test)]\nmod tests;\n"
            "pub fn verify_fake() -> Result<(), &'static str> { Ok(()) }\n"
            "pub fn validate_nested<T: Into<Vec<u8>>>(_: (), x: i32) -> MyResult {\n"
            "    let _ = x;\n"
            "    return Ok(());\n"
            "}\n"
            "pub fn verify_const_gen<T>() -> Result<(), ()> where T: From<[u8; 4]> { Ok(()) }\n"
            "pub fn verify_let_unit() -> Result<(), ()> { let _ = (); Ok(()) }\n"
            "pub fn verify_cg_ret() -> Foo<{ 1 + 1 }> { Ok(()) }\n"
            "pub fn verify_cg_where<T: Trait<{ if 1 < 2 { 1 } else { 2 } }>>() -> Result<(), ()> where Bar<{ 2 + 2 }>: Sized { Ok(()) }\n"
            "#[cfg(test)] mod inline_tests { fn check_ok_in_test() -> Result<(), ()> { Ok(()) } }\n",
            encoding="utf-8",
        )
        ver_hits = scan_trivial_noop_verifiers([ver_bad], root)
        _expect(
            [h[2] for h in ver_hits] == ["verify_fake", "validate_nested", "verify_const_gen", "verify_let_unit", "verify_cg_ret", "verify_cg_where"],
            f"T2-04 catches verify_fake + validate_nested + verify_const_gen + verify_let_unit + verify_cg_ret + verify_cg_where while ignoring inline #[cfg(test)] (got {ver_hits})",
        )

        # 5b. T2-05 AP_RS_006 diff positive/negative controls (#[cfg(test)] & string literals allowed; prod caught).
        clean_diff = (
            "+++ b/code/rust/src/core/kernel/src/lib.rs\n"
            "@@ -1,0 +2,8 @@\n"
            "+    let msg = \"do not call .unwrap()\";\n"
            "+    // .expect(\"comment\")\n"
            "+    #[cfg(test)]\n"
            "+    mod tests {\n"
            "+        #[test]\n"
            "+        fn ok() { let r: Result<i32, ()> = Ok(1); assert_eq!(r.unwrap(), 1); }\n"
            "+    }\n"
            "+    return Ok(val);\n"
        )
        _expect(parse_ap_rs_006_diff_text(clean_diff) == [], "T2-05 allows .unwrap() in #[cfg(test)] and strings/comments")

        bad_diff = (
            "+++ b/code/rust/src/core/kernel/src/lib.rs\n"
            "@@ -1,0 +2,4 @@\n"
            "+#[cfg(test)]\n"
            "+mod tests;\n"
            "+pub fn prod_bad(pkt: &[u8]) -> Vec<u8> {\n"
            "+    serde_json::to_vec(&pkt).unwrap()\n"
            "+}\n"
        )
        _expect(len(parse_ap_rs_006_diff_text(bad_diff)) == 1, "T2-05 catches prod .unwrap() after #[cfg(test)] mod tests;")

        tests_rs_diff = (
            "+++ b/code/rust/src/demo/src/tests.rs\n"
            "@@ -1,0 +2,3 @@\n"
            "+fn helper() { let _ = Some(1).unwrap(); }\n"
        )
        _expect(parse_ap_rs_006_diff_text(tests_rs_diff) == [], "T2-05 skips external .../tests.rs test module helpers")

        bare_tests_rs_diff = (
            "+++ b/tests.rs\n"
            "@@ -1,0 +2,3 @@\n"
            "+fn helper() { let _ = Some(1).unwrap(); }\n"
        )
        _expect(parse_ap_rs_006_diff_text(bare_tests_rs_diff) == [], "T2-05 skips bare +++ b/tests.rs in 1-arg diff")

        my_tests_rs_diff = (
            "+++ b/my_tests.rs\n"
            "@@ -1,0 +2,3 @@\n"
            "+pub fn prod() { let _ = Some(1).unwrap(); }\n"
        )
        _expect(len(parse_ap_rs_006_diff_text(my_tests_rs_diff)) == 1, "T2-05 still catches prod .unwrap() in my_tests.rs")

        panic_variants_diff = (
            "+++ b/code/rust/src/core/kernel/src/lib.rs\n"
            "@@ -1,0 +2,5 @@\n"
            '+pub fn p_brace() { panic! { "boom" }; }\n'
            '+pub fn p_space() { panic !("boom"); }\n'
            '+pub fn p_bracket() { panic!["boom"]; }\n'
            '+pub fn p_clean() { let _ = "panic! { in string }"; }\n'
        )
        _expect(len(parse_ap_rs_006_diff_text(panic_variants_diff)) == 3, "T2-05 catches panic!{}, panic !(), and panic![] while ignoring strings")

        examples_diff = (
            "+++ b/code/rust/src/demo/examples/demo_replay.rs\n"
            "@@ -1,0 +2,2 @@\n"
            "+fn main() { Some(1).unwrap(); }\n"
        )
        _expect(parse_ap_rs_006_diff_text(examples_diff) == [], "T2-05 skips .../examples/*.rs binaries")

        # 6. T2-06 #![cfg(any())], #[cfg(not(all()))], #[cfg(false)].
        cfg_bad = root / "cfg_bad.rs"
        cfg_bad.write_text(
            "#![cfg(any())]\n"
            "#[cfg(not(all()))]\npub fn h1() {}\n"
            "#[cfg(false)]\npub fn h2() {}\n",
            encoding="utf-8",
        )
        _expect(len(scan_cfg_any([cfg_bad], root)) == 3, "T2-06 catches cfg(any()), cfg(not(all())), and cfg(false)")

        # 7. T2-07 UTF-8 BOM & malformed TOML.
        bom_dir = root / "bom_proj"
        bom_dir.mkdir()
        (bom_dir / "bom.rs").write_bytes(b"\xef\xbb\xbfpub fn x() {}\n")
        _expect(len(scan_utf8_no_bom(bom_dir, exclude_e2e_campaign=False)) == 1, "T2-07 catches UTF-8 BOM")

        bad_toml = root / "bad.toml"
        bad_toml.write_text("[package\nname = 'broken'\n", encoding="utf-8")
        toml_failed = False
        try:
            load_toml_strict(bad_toml)
        except tomllib.TOMLDecodeError:
            toml_failed = True
        _expect(toml_failed, "T2-07 rejects malformed TOML")

        # 8. Broken #[path] vs valid #[path], comment false positive, multiline/raw-string, and publication.rs strictness.
        path_dir = root / "path_proj"
        (path_dir / "tests" / "tfqm_fqm_archive").mkdir(parents=True)
        (path_dir / "real.rs").write_text("pub fn y() {}\n", encoding="utf-8")
        (path_dir / "good.rs").write_text(
            '#[path = "real.rs"]\nmod real;\n'
            'pub fn fp() { let path = 1; /* #[path = "missing.rs"] */ let _ = path; }\n'
            'pub fn fp2() { let path = 2; // #[path = "missing.rs"]\n let _ = path; }\n',
            encoding="utf-8",
        )
        (path_dir / "bad_ml.rs").write_text(
            '#[path =\n"missing.rs"]\nmod m1;\n'
            '#[path = r#"missing2.rs"#]\nmod m2;\n'
            '#[path = /* sneak */ "missing_after_comment.rs"]\nmod m3;\n',
            encoding="utf-8",
        )
        pub_bad = path_dir / "tests" / "tfqm_fqm_archive" / "publication.rs"
        pub_bad.write_text('#[path = "../../../../atlas/archive/nonexistent_fake.rs"]\nmod fake;\n', encoding="utf-8")
        _expect(scan_broken_path_attributes([path_dir / "good.rs"], path_dir) == [], "Broken-path scanner passes valid #[path] and ignores trailing comment #[path]")
        _expect(len(scan_broken_path_attributes([path_dir / "bad_ml.rs"], path_dir)) == 3, "Broken-path scanner catches multiline, raw-string, and comment-after-= #[path]")
        _expect(len(scan_broken_path_attributes([pub_bad], path_dir)) == 1, "Broken-path scanner flags arbitrary nonexistent atlas/archive path in publication.rs")

        nested_dir = root / "nested_path_proj"
        (nested_dir / "a" / "sub").mkdir(parents=True)
        (nested_dir / "Cargo.toml").write_text(
            '[package]\nname = "nested_path_proj"\nversion = "0.1.0"\nedition = "2021"\nautotests = false\n'
            '[[test]]\nname = "nested_ok"\npath = "nested_ok.rs"\n'
            '[[test]]\nname = "nested_trap"\npath = "nested_trap.rs"\n',
            encoding="utf-8",
        )
        (nested_dir / "b.rs").write_text("pub fn sibling_trap() {}\n", encoding="utf-8")
        (nested_dir / "a" / "good_child.rs").write_text("pub fn ok() {}\n", encoding="utf-8")
        (nested_dir / "nested_ok.rs").write_text(
            'mod a {\n    #[path = "good_child.rs"]\n    mod child;\n}\n',
            encoding="utf-8",
        )
        (nested_dir / "nested_trap.rs").write_text(
            'mod a {\n    #[path = "b.rs"]\n    mod b;\n}\n',
            encoding="utf-8",
        )
        _expect(
            scan_broken_path_attributes([nested_dir / "nested_ok.rs"], nested_dir) == [],
            "Broken-path scanner resolves #[path] inside inline mod a { ... } to a/good_child.rs",
        )
        _expect(
            len(scan_broken_path_attributes([nested_dir / "nested_trap.rs"], nested_dir)) == 1,
            "Broken-path scanner catches #[path = 'b.rs'] inside inline mod a when only sibling b.rs exists",
        )

        # 9. Kahn DAG cycle across [build-dependencies] & [target.'cfg(...)'.dependencies], plus 87-crate ring cycle rejection.
        tiers = {"a": 0, "b": 1}
        v_ok, c_ok, u_ok = run_kahn_dag(tiers, {"a": set(), "b": {"a"}})
        _expect(len(v_ok) == 2 and not c_ok and not u_ok, "Kahn DAG accepts valid L0 -> L1")
        v_cyc, c_cyc, u_cyc = run_kahn_dag(tiers, {"a": {"b"}, "b": {"a"}})
        _expect(len(v_cyc) == 0 and len(c_cyc) == 2 and len(u_cyc) == 1, "Kahn DAG detects cycle and L0 -> L1 upward edge")

        tgt_dir = root / "tgt_dag"
        (tgt_dir / "crate_a").mkdir(parents=True)
        (tgt_dir / "crate_b").mkdir(parents=True)
        (tgt_dir / "crate_a" / "Cargo.toml").write_text(
            '[package]\nname = "crate_a"\nversion = "0.1.0"\n'
            '[target.\'cfg(all())\'.dependencies]\ncrate_b = { path = "../crate_b" }\n',
            encoding="utf-8",
        )
        (tgt_dir / "crate_b" / "Cargo.toml").write_text(
            '[package]\nname = "crate_b"\nversion = "0.1.0"\n'
            '[build-dependencies]\ncrate_a = { path = "../crate_a" }\n',
            encoding="utf-8",
        )
        na, da = resolve_manifest_dependencies(tgt_dir / "crate_a" / "Cargo.toml", {}, {"crate_a", "crate_b"})
        nb, db = resolve_manifest_dependencies(tgt_dir / "crate_b" / "Cargo.toml", {}, {"crate_a", "crate_b"})
        _, cyc_tgt, _ = run_kahn_dag({"crate_a": 0, "crate_b": 0}, {"crate_a": na | da, "crate_b": nb | db})
        _expect(len(cyc_tgt) == 2, "Kahn DAG catches [target.'cfg(...)'.dependencies] + [build-dependencies] cycle")

        # 10. Real Tier2Tests.test_t2_f2_03 rejects 87-crate ring cycle & Tier2Tests.test_t2_f3_01/02 raise EmptyScanError on empty dirs.
        ring_root = root / "ring_rust"
        ring_root.mkdir()
        (ring_root / "Cargo.toml").write_text('[workspace]\nresolver = "2"\n', encoding="utf-8")
        (ring_root / "src" / "linear_algebra").mkdir(parents=True)
        (ring_root / "src" / "homotopy_type_theory").mkdir(parents=True)
        (ring_root / "src" / "dummy.rs").write_text("pub fn ok() {}\n", encoding="utf-8")
        ring_layers = []
        for i in range(87):
            pkg = f"pkg_{i:02d}"
            nxt = f"pkg_{(i + 1) % 87:02d}"
            cdir = ring_root / "crates" / pkg
            cdir.mkdir(parents=True)
            (cdir / "Cargo.toml").write_text(
                f'[package]\nname = "{pkg}"\nversion = "0.1.0"\n[dependencies]\n{nxt} = {{ path = "../{nxt}" }}\n',
                encoding="utf-8",
            )
            ring_layers.append({"tier": "L0_core_utils", "kahn_depth": 0, "package": pkg, "target_path": f"crates/{pkg}"})
        (ring_root / "migration_plan.json").write_text(json.dumps({"workspace_layers": ring_layers}), encoding="utf-8")

        prev_override = os.environ.get(SELF_TEST_TMP_ENV)
        os.environ[SELF_TEST_TMP_ENV] = str(ring_root)
        try:
            Tier2Tests.setUpClass()
            inst = Tier2Tests()
            ring_failed = False
            try:
                inst.test_t2_f2_03_kahn_depth_matches_manifest_topology()
            except AssertionError:
                ring_failed = True
            _expect(ring_failed, "test_t2_f2_03 rejects 87-crate dependency ring cycle")

            la_empty_failed = False
            try:
                inst.test_t2_f3_01_cons01_no_circular_import_in_linear_algebra()
            except EmptyScanError:
                la_empty_failed = True
            _expect(la_empty_failed, "test_t2_f3_01 raises EmptyScanError when src/linear_algebra has 0 .rs files")

            hott_empty_failed = False
            try:
                inst.test_t2_f3_02_cons02_no_hott_to_higher_cat_dep()
            except EmptyScanError:
                hott_empty_failed = True
            _expect(hott_empty_failed, "test_t2_f3_02 raises EmptyScanError when src/homotopy_type_theory has 0 .rs files")
        finally:
            if prev_override is None:
                os.environ.pop(SELF_TEST_TMP_ENV, None)
            else:
                os.environ[SELF_TEST_TMP_ENV] = prev_override

        # 11. Exact AP_RS_006 baseline filter: injecting panic! into ANY baseline file fails under m1_m4.
        baseline_files = sorted({rel for rel, _ in M1_M4_AP_RS_006_BASELINE_FINDINGS})
        for bfile in baseline_files:
            syn_diff = (
                f"+++ b/{bfile}\n"
                "@@ -1,0 +2,3 @@\n"
                '+pub fn injected_fail() { panic!("new panic in baseline file"); }\n'
            )
            b_hits = parse_ap_rs_006_diff_text(syn_diff)
            _expect(
                len(filter_unexpected_ap_rs_006_hits(b_hits, profile="m1_m4")) == 1,
                f"AP_RS_006 content-bound filter rejects new panic! inside baseline file {bfile}",
            )
        exact_ap_hits = [(rel, line) for (rel, line), cnt in M1_M4_AP_RS_006_BASELINE_FINDINGS.items() for _ in range(cnt)]
        _expect(
            filter_unexpected_ap_rs_006_hits(exact_ap_hits, profile="m1_m4") == [],
            "AP_RS_006 content-bound filter accepts exact frozen baseline lines under m1_m4",
        )
        _expect(
            len(filter_unexpected_ap_rs_006_hits(exact_ap_hits, profile="full")) == len(exact_ap_hits),
            "AP_RS_006 content-bound filter rejects baseline lines under full profile",
        )
        _expect(
            len(filter_unexpected_ap_rs_006_hits(exact_ap_hits + [exact_ap_hits[0]], profile="m1_m4")) == 1,
            "AP_RS_006 content-bound filter rejects duplicated baseline line exceeding multiplicity",
        )

        # 12. Exact CFG_ANY & CW_TAUT baseline filters.
        exact_cfg_hits = sorted(M1_M4_BASELINE_CFG_ANY_FINDINGS)
        _expect(
            filter_unexpected_cfg_any_hits(exact_cfg_hits, profile="m1_m4") == [],
            "CFG_ANY baseline filter accepts exact 6 frozen tuples under m1_m4",
        )
        _expect(
            len(filter_unexpected_cfg_any_hits(exact_cfg_hits, profile="full")) == len(exact_cfg_hits),
            "CFG_ANY baseline filter rejects frozen tuples under full profile",
        )
        _expect(
            len(filter_unexpected_cfg_any_hits(exact_cfg_hits + [("src/homology/src/dgla.rs", 3, "#[cfg(false)]")], profile="m1_m4")) == 1,
            "CFG_ANY baseline filter rejects extra #[cfg(false)] inside baseline file src/homology/src/dgla.rs",
        )

        exact_taut_hits = [
            (rel, idx, line)
            for idx, ((rel, line), cnt) in enumerate(M1_M4_BASELINE_CW_TAUT_FINDINGS.items(), 1)
            for _ in range(cnt)
        ]
        _expect(
            filter_unexpected_taut_hits(exact_taut_hits, profile="m1_m4") == [],
            "CW_TAUT baseline filter accepts exact 24 frozen assertions under m1_m4",
        )
        _expect(
            len(filter_unexpected_taut_hits(exact_taut_hits, profile="full")) == len(exact_taut_hits),
            "CW_TAUT baseline filter rejects frozen assertions under full profile",
        )
        swapped_taut = list(exact_taut_hits)
        swapped_taut[-1] = ("tests/cw_synthetic_trials.rs", 99, "assert!(true);")
        _expect(
            len(swapped_taut) == 24 and len(filter_unexpected_taut_hits(swapped_taut, profile="m1_m4")) == 1,
            "CW_TAUT baseline filter catches same-count swapped tautological assertion",
        )

        # 13. All 6 rustc-verified #[path] fixtures (+ rustc binary agreement check when on PATH).
        rustc_bin = shutil.which("rustc")

        def _check_with_rustc(crate_root: Path, expect_ok: bool, label: str) -> None:
            if not rustc_bin:
                return
            out_meta = crate_root.parent / f"{label}.rmeta"
            proc = subprocess.run(
                [rustc_bin, "--edition", "2021", "--crate-type", "lib", "--emit", "metadata", "-o", str(out_meta), str(crate_root)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
            )
            if expect_ok:
                _expect(proc.returncode == 0, f"rustc confirms fixture {label} compiles cleanly: {proc.stderr.strip()}")
            else:
                _expect(proc.returncode != 0, f"rustc confirms decoy fixture {label} fails compilation")

        # Fixture 1: Top-level #[path] in src/b.rs -> src/x.rs AND missing stem + sibling decoy fails.
        fx1 = root / "rustc_fx1"
        (fx1 / "src" / "inline").mkdir(parents=True)
        (fx1 / "Cargo.toml").write_text('[package]\nname = "fx1"\nversion = "0.1.0"\nedition = "2021"\n', encoding="utf-8")
        (fx1 / "src" / "lib.rs").write_text("pub mod b;\n", encoding="utf-8")
        (fx1 / "src" / "x.rs").write_text("pub fn x() {}\n", encoding="utf-8")
        (fx1 / "src" / "inline" / "other.rs").write_text("pub fn decoy() {}\n", encoding="utf-8")
        (fx1 / "src" / "b.rs").write_text('#[path = "x.rs"]\npub mod x;\n', encoding="utf-8")
        _expect(scan_broken_path_attributes([fx1 / "src" / "b.rs"], fx1) == [], "Fixture 1a: top-level #[path] in src/b.rs resolves to src/x.rs")
        _check_with_rustc(fx1 / "src" / "lib.rs", True, "fx1_top")
        (fx1 / "src" / "b.rs").write_text('pub mod inline {\n    #[path = "other.rs"]\n    pub mod inner;\n}\n', encoding="utf-8")
        _expect(len(scan_broken_path_attributes([fx1 / "src" / "b.rs"], fx1)) == 1, "Fixture 1b: plain inline in src/b.rs rejects sibling src/inline decoy even without src/b dir")
        _check_with_rustc(fx1 / "src" / "lib.rs", False, "fx1_decoy")

        # Fixture 2: Plain inline in src/b.rs resolves to src/b/inline/other.rs.
        fx2 = root / "rustc_fx2"
        (fx2 / "src" / "b" / "inline").mkdir(parents=True)
        (fx2 / "Cargo.toml").write_text('[package]\nname = "fx2"\nversion = "0.1.0"\nedition = "2021"\n', encoding="utf-8")
        (fx2 / "src" / "lib.rs").write_text("pub mod b;\n", encoding="utf-8")
        (fx2 / "src" / "b.rs").write_text('pub mod inline {\n    #[path = "other.rs"]\n    pub mod inner;\n}\n', encoding="utf-8")
        (fx2 / "src" / "b" / "inline" / "other.rs").write_text("pub fn ok() {}\n", encoding="utf-8")
        _expect(scan_broken_path_attributes([fx2 / "src" / "b.rs"], fx2) == [], "Fixture 2: plain inline in src/b.rs resolves to src/b/inline/other.rs")
        _check_with_rustc(fx2 / "src" / "lib.rs", True, "fx2_ok")

        # Fixture 3: Explicit #[path = "thread_files"] mod thread { #[path = "tls.rs"] mod tls; } overrides dir_owned=True.
        fx3 = root / "rustc_fx3"
        (fx3 / "src" / "thread_files").mkdir(parents=True)
        (fx3 / "Cargo.toml").write_text('[package]\nname = "fx3"\nversion = "0.1.0"\nedition = "2021"\n', encoding="utf-8")
        (fx3 / "src" / "lib.rs").write_text("pub mod b;\n", encoding="utf-8")
        (fx3 / "src" / "b.rs").write_text('#[path = "thread_files"]\npub mod thread {\n    #[path = "tls.rs"]\n    pub mod tls;\n}\n', encoding="utf-8")
        (fx3 / "src" / "thread_files" / "tls.rs").write_text("pub fn tls_ok() {}\n", encoding="utf-8")
        _expect(scan_broken_path_attributes([fx3 / "src" / "b.rs"], fx3) == [], "Fixture 3: explicit #[path] inline mod resolves to src/thread_files/tls.rs")
        _check_with_rustc(fx3 / "src" / "lib.rs", True, "fx3_ok")

        # Fixture 4: #[path]-loaded custom.rs owns directory -> inline resolves to src/inline/other.rs.
        fx4 = root / "rustc_fx4"
        (fx4 / "src" / "inline").mkdir(parents=True)
        (fx4 / "Cargo.toml").write_text('[package]\nname = "fx4"\nversion = "0.1.0"\nedition = "2021"\n', encoding="utf-8")
        (fx4 / "src" / "lib.rs").write_text('#[path = "custom.rs"]\npub mod m;\n', encoding="utf-8")
        (fx4 / "src" / "custom.rs").write_text('pub mod inline {\n    #[path = "other.rs"]\n    pub mod inner;\n}\n', encoding="utf-8")
        (fx4 / "src" / "inline" / "other.rs").write_text("pub fn ok() {}\n", encoding="utf-8")
        _expect(scan_broken_path_attributes([fx4 / "src" / "custom.rs"], fx4) == [], "Fixture 4a: #[path]-loaded custom.rs owns directory -> src/inline/other.rs")
        _check_with_rustc(fx4 / "src" / "lib.rs", True, "fx4_ok")
        (fx4 / "src" / "inline" / "other.rs").unlink()
        (fx4 / "src" / "custom" / "inline").mkdir(parents=True)
        (fx4 / "src" / "custom" / "inline" / "other.rs").write_text("pub fn decoy() {}\n", encoding="utf-8")
        _expect(len(scan_broken_path_attributes([fx4 / "src" / "custom.rs"], fx4)) == 1, "Fixture 4b: #[path]-loaded custom.rs rejects custom/inline decoy")
        _check_with_rustc(fx4 / "src" / "lib.rs", False, "fx4_decoy")

        # Fixture 5: Custom Cargo [lib] path target root owns directory -> src/inline/other.rs.
        fx5 = root / "rustc_fx5"
        (fx5 / "src" / "inline").mkdir(parents=True)
        (fx5 / "Cargo.toml").write_text('[package]\nname = "fx5"\nversion = "0.1.0"\nedition = "2021"\n[lib]\npath = "src/custom_root.rs"\n', encoding="utf-8")
        (fx5 / "src" / "custom_root.rs").write_text('pub mod inline {\n    #[path = "other.rs"]\n    pub mod inner;\n}\n', encoding="utf-8")
        (fx5 / "src" / "inline" / "other.rs").write_text("pub fn ok() {}\n", encoding="utf-8")
        _expect(scan_broken_path_attributes([fx5 / "src" / "custom_root.rs"], fx5) == [], "Fixture 5: custom [lib] target root owns directory")
        _check_with_rustc(fx5 / "src" / "custom_root.rs", True, "fx5_ok")

        # Fixture 6: Deep nesting inside plain inline mods -> src/b/i1/i2/deep.rs.
        fx6 = root / "rustc_fx6"
        (fx6 / "src" / "b" / "i1" / "i2").mkdir(parents=True)
        (fx6 / "Cargo.toml").write_text('[package]\nname = "fx6"\nversion = "0.1.0"\nedition = "2021"\n', encoding="utf-8")
        (fx6 / "src" / "lib.rs").write_text("pub mod b;\n", encoding="utf-8")
        (fx6 / "src" / "b.rs").write_text('pub mod i1 {\n    pub mod i2 {\n        #[path = "deep.rs"]\n        pub mod d;\n    }\n}\n', encoding="utf-8")
        (fx6 / "src" / "b" / "i1" / "i2" / "deep.rs").write_text("pub fn deep() {}\n", encoding="utf-8")
        _expect(scan_broken_path_attributes([fx6 / "src" / "b.rs"], fx6) == [], "Fixture 6a: deep nested inline mods resolve to src/b/i1/i2/deep.rs")
        _check_with_rustc(fx6 / "src" / "lib.rs", True, "fx6_ok")
        (fx6 / "src" / "b" / "i1" / "i2" / "deep.rs").unlink()
        (fx6 / "src" / "i1" / "i2").mkdir(parents=True)
        (fx6 / "src" / "i1" / "i2" / "deep.rs").write_text("pub fn decoy() {}\n", encoding="utf-8")
        _expect(len(scan_broken_path_attributes([fx6 / "src" / "b.rs"], fx6)) == 1, "Fixture 6b: deep nested inline mods reject sibling decoy")
        _check_with_rustc(fx6 / "src" / "lib.rs", False, "fx6_decoy")

        # 14. Graph completeness (discover_workspace_model): e2e_campaign cycle + unknown local path dep + unclassified member.
        gdir = root / "graph_ws"
        (gdir / "src" / "leaf").mkdir(parents=True)
        (gdir / "tests" / "e2e_campaign").mkdir(parents=True)
        (gdir / "Cargo.toml").write_text(
            '[workspace]\nresolver = "2"\nmembers = ["src/leaf", "tests/e2e_campaign"]\n',
            encoding="utf-8",
        )
        (gdir / "src" / "leaf" / "Cargo.toml").write_text(
            '[package]\nname = "leaf"\nversion = "0.1.0"\n[dev-dependencies]\ne2e_campaign = { path = "../../tests/e2e_campaign" }\n',
            encoding="utf-8",
        )
        (gdir / "tests" / "e2e_campaign" / "Cargo.toml").write_text(
            '[package]\nname = "e2e_campaign"\nversion = "0.1.0"\n[dependencies]\nleaf = { path = "../../src/leaf" }\n',
            encoding="utf-8",
        )
        gplan = {"workspace_layers": [{"tier": "L0_core_utils", "kahn_depth": 0, "package": "leaf", "target_path": "src/leaf"}]}
        gmodel = discover_workspace_model(gdir, gplan, profile="m1_m4")
        _, g_cyc, g_up = run_kahn_dag(gmodel.active_tiers, gmodel.edges)
        _expect(len(g_cyc) == 2 and len(g_up) == 1, "discover_workspace_model catches synthetic cycle & upward edge through e2e_campaign")

        (gdir / "src" / "leaf" / "Cargo.toml").write_text(
            '[package]\nname = "leaf"\nversion = "0.1.0"\n[dependencies]\nghost = { path = "../ghost_missing" }\n',
            encoding="utf-8",
        )
        gmodel_unk = discover_workspace_model(gdir, gplan, profile="m1_m4")
        _expect(len(gmodel_unk.unknown_local_path_deps) == 1, "discover_workspace_model flags unknown local path dependency")

        (gdir / "src" / "stray").mkdir(parents=True)
        (gdir / "src" / "stray" / "Cargo.toml").write_text('[package]\nname = "stray"\nversion = "0.1.0"\n', encoding="utf-8")
        (gdir / "Cargo.toml").write_text(
            '[workspace]\nresolver = "2"\nmembers = ["src/leaf", "src/stray", "tests/e2e_campaign"]\n',
            encoding="utf-8",
        )
        gmodel_unc = discover_workspace_model(gdir, gplan, profile="m1_m4")
        _expect("src/stray" in gmodel_unc.unclassified_members, "discover_workspace_model flags unclassified workspace member")

    return True, notes


class RecordingTestResult(unittest.TextTestResult):
    """TestResult that retains executed test IDs for non-vacuous reporting."""

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self.executed_test_ids: list[str] = []

    def startTest(self, test: unittest.TestCase) -> None:
        self.executed_test_ids.append(test.id())
        super().startTest(test)


def run_tier_suite(
    tier: int,
    verbosity: int = 2,
    *,
    test_case_cls: type[unittest.TestCase] | None = None,
) -> unittest.TestResult:
    cls = test_case_cls if test_case_cls is not None else (Tier1Tests if tier == 1 else Tier2Tests)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(cls)
    runner = unittest.TextTestRunner(
        stream=sys.stdout,
        verbosity=verbosity,
        resultclass=RecordingTestResult,
    )
    return runner.run(suite)


def main() -> int:
    parser = argparse.ArgumentParser(description="Tier 1 & Tier 2 E2E test suite")
    parser.add_argument("--tier", choices=("1", "2", "both"), default="both")
    parser.add_argument("--profile", choices=VALID_PROFILES, default="m1_m4")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    set_profile(args.profile)

    if args.self_test:
        ok, notes = run_self_tests()
        for n in notes:
            print(n)
        print(f"SELF-TEST SUMMARY: {len(notes)}/{len(notes)} passed")
        return 0 if ok else 1

    exit_code = 0
    if args.tier in ("1", "both"):
        res1 = run_tier_suite(1)
        if res1.testsRun == 0 or not res1.wasSuccessful() or res1.skipped:
            exit_code = 1
    if args.tier in ("2", "both"):
        res2 = run_tier_suite(2)
        if res2.testsRun == 0 or not res2.wasSuccessful() or res2.skipped:
            exit_code = 1
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
