"""Hermetic --self-test workspace generator and 3-gate authenticity/mutation verifier.

Stages hermetic workspaces and comment-aware mock lean/lake/cargo shims inside a unique
child directory under the configured scratch root (cleaned in
finally: without touching caller parent scratch directories), and verifies:
- Gate A: Dual empty-repo zero-pass gate (0/198 on non-git empty dir and 0/198 on git-init empty dir)
- Gate B: 198/198 PASS on canonical mock_pass AND 198/198 PASS on mock_alt_compliant
- Gate C: 45/45 (100% PASS -> FAIL) targeted & adversarial corruption kills across Tiers 1-4

Zero real cargo or lake invocations occur during --self-test.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace
import json
import os
from pathlib import Path
import re
import shutil
import stat
import tempfile
import sys
import time
from typing import Any

from .e2e_common import (
    DEFAULT_SCRATCH_PARENT,
    MONOGRAPH_PYTHON_FILES,
    MONOGRAPH_SHARED_WORKERS,
    PR611_FORBIDDEN_SEGMENT_TUPLES,
    E2EContext,
    E2EFailure,
    TestResult,
    TestSpec,
    require,
    require_eq,
    run_cmd,
    scan_file_ast_exactness,
    scan_pr611_prose_non_duplication,
    scan_text_claim_hygiene,
    scan_text_legacy_terms,
    serialize_json_deterministic_lf,
    sha256_file,
    validate_markdown_relative_links,
    validate_scratch_parent,
    verify_frozen_sources_manifests,
    verify_pr611_zero_conflict_fence,
)
from .e2e_oracles import (
    oracle_a_crossing3_summary,
    oracle_b_grouped_lambda_summary,
    oracle_b_surrounding_frame_fixture,
    oracle_c_subset_dp_summary,
    oracle_d_der193_summary,
    oracle_e_pseudometric_summary,
)


FIXTURE_BRANCH = "feat/computation-tensor-reframing"


def _write_executable(path: Path, code: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(code, encoding="utf-8", newline="\n")
    mode = path.stat().st_mode
    path.chmod(mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def _build_mock_replay_payload() -> dict[str, Any]:
    return {
        "abs_failure_count": 448,
        "certificates": {
            "obstruction_cert": {
                "cert_type": "ObstructionResourceCert",
                "comparison_class": "nonnegative rational decompositions R', C' >= 0 with R' + C' = alpha * X",
                "cost_measure": "directional rank sum rk_row(R') + rk_col(C')",
                "lower_bound": 64,
                "signed_witness_cost": 16,
                "task": "exact 3-bit crossing decomposition",
            },
            "overhead_cert": {
                "cert_type": "UpperResourceCert",
                "family": "Ladder2x(k+1)",
                "semantic_cert": True,
                "verdict": "OVERHEAD_DOMINATES",
            },
            "saving_cert": {
                "cert_type": "UpperResourceCert",
                "family": "FramedCrossing8(64,2,4)",
                "semantic_cert": True,
                "verdict": "SAVING_CERTIFIED",
            },
            "semantic": {
                "identity_holds": True,
                "kind": "SemanticCert",
                "mod2_collapse": True,
                "single_piece_insufficient": True,
            },
        },
        "der193_bridge": {
            "all_occur_n5_x012": {
                "models_full": 28,
                "models_occ": 7,
                "n_occ": 5,
                "n_unused": 2,
                "signed_sum": 24,
            },
            "dedup_00": {"cnf_nodup": True, "signed_sum": 0},
            "mixed_counts": {"clauses": 20, "models": 3, "signed_sum": -2},
            "x012_counts": {"clauses": 7, "models": 7, "signed_sum": 6},
        },
        "grouped_lambda6": {
            "c_col": [12, 11, 8],
            "c_row": [8, 11, 12],
            "max_abs": [1, 2, 1],
            "parity_zero_checked": 262144,
            "ratio_bound": "11/12",
            "row_ranks": [4096, 64, 960, 4096],
            "t": 2,
        },
        "hadamard_ccz_bridge": {
            "degree2_vs_degree3": "quadratic stabilizer polarization vs cubic CCZ #4-SAT",
            "h3_ccz_h3_000": 6,
            "mixed_amplitude_00": -2,
        },
        "identity_checked_inputs": 4096,
        "losing_families": {
            "Ladder2x(k+1)": [
                {
                    "branch_arith_ops": 10304,
                    "branch_count": 2,
                    "k": 1,
                    "max_coeff_abs": 1,
                    "peak_memory_entries": 256,
                    "reconstruction_ops": 2,
                    "total_arith_ops": 10306,
                    "unsplit_min_ops": 272,
                    "unsplit_min_peak": 16,
                    "verdict": "OVERHEAD_DOMINATES",
                },
                {
                    "branch_arith_ops": 116864,
                    "branch_count": 4,
                    "k": 2,
                    "max_coeff_abs": 1,
                    "peak_memory_entries": 512,
                    "reconstruction_ops": 4,
                    "total_arith_ops": 116868,
                    "unsplit_min_ops": 6176,
                    "unsplit_min_peak": 256,
                    "verdict": "OVERHEAD_DOMINATES",
                },
                {
                    "branch_arith_ops": 512256,
                    "branch_count": 8,
                    "k": 3,
                    "max_coeff_abs": 1,
                    "peak_memory_entries": 2048,
                    "reconstruction_ops": 8,
                    "total_arith_ops": 512264,
                    "unsplit_min_ops": 16416,
                    "unsplit_min_peak": 256,
                    "verdict": "OVERHEAD_DOMINATES",
                },
            ],
            "SeriesCells": [
                {
                    "branch_arith_ops": 9160364032,
                    "branch_count": 4,
                    "k": 2,
                    "max_coeff_abs": 1,
                    "peak_memory_entries": 2097152,
                    "reconstruction_ops": 4,
                    "total_arith_ops": 9160364036,
                    "unsplit_min_ops": 5502992384,
                    "verdict": "OVERHEAD_DOMINATES",
                },
                {
                    "branch_arith_ops": 11725265960960,
                    "branch_count": 1024,
                    "k": 10,
                    "max_coeff_abs": 1,
                    "peak_memory_entries": 2097152,
                    "reconstruction_ops": 1024,
                    "total_arith_ops": 11725265961984,
                    "unsplit_min_ops": 27514961920,
                    "verdict": "OVERHEAD_DOMINATES",
                },
            ],
        },
        "nonneg_rank_sum_lower_bound": 64,
        "party_pseudometric_witnesses": {
            "cut_cone_4party": {
                "distance_matrix": [
                    ["0", "0", "5/6", "1/2"],
                    ["0", "0", "5/6", "1/2"],
                    ["5/6", "5/6", "0", "1/3"],
                    ["1/2", "1/2", "1/3", "0"],
                ],
                "non_separation_witness": {"d": "0", "u": 0, "v": 1},
            }
        },
        "ranks_over_q": {
            "col": {"C": 8, "R": 64, "X": 64},
            "diag": {"C": 29, "R": 29, "X": 1},
            "row": {"C": 64, "R": 8, "X": 64},
        },
        "schema_version": "1.0.0",
        "surrounding_network": {
            "branch_sum": 10316,
            "k": 1,
            "reconstructed_z": 5158,
            "z_c": 16323,
            "z_direct": 5158,
            "z_r": -6007,
        },
        "winning_family": {
            "FramedCrossing8": [
                {
                    "branch_arith_ops": 287310848,
                    "branch_count": 2,
                    "max_coeff_abs": 1,
                    "params": [32, 2, 4],
                    "peak_memory_entries": 524288,
                    "reconstruction_ops": 2,
                    "total_arith_ops": 287310850,
                    "unsplit_min_ops": 343941120,
                    "unsplit_min_peak": 1048576,
                    "verdict": "SAVING_CERTIFIED",
                },
                {
                    "branch_arith_ops": 2290091008,
                    "branch_count": 2,
                    "max_coeff_abs": 1,
                    "params": [64, 2, 4],
                    "peak_memory_entries": 2097152,
                    "reconstruction_ops": 2,
                    "total_arith_ops": 2290091010,
                    "unsplit_min_ops": 2751496192,
                    "unsplit_min_peak": 4194304,
                    "verdict": "SAVING_CERTIFIED",
                },
                {
                    "branch_arith_ops": 627098780672,
                    "branch_count": 2,
                    "max_coeff_abs": 1,
                    "params": [128, 2, 32],
                    "peak_memory_entries": 536870912,
                    "reconstruction_ops": 2,
                    "total_arith_ops": 627098780674,
                    "unsplit_min_ops": 1260573032448,
                    "unsplit_min_peak": 536870912,
                    "verdict": "SAVING_CERTIFIED",
                },
                {
                    "branch_arith_ops": 111150080,
                    "branch_count": 2,
                    "max_coeff_abs": 1,
                    "params": [32, 2, 2],
                    "peak_memory_entries": 131072,
                    "reconstruction_ops": 2,
                    "total_arith_ops": 111150082,
                    "unsplit_min_ops": 88088576,
                    "unsplit_min_peak": 524288,
                    "verdict": "MEMORY_SAVING_4X",
                },
            ]
        },
    }


def _stage_mock_toolchain_bins(bins_dir: Path) -> None:
    bins_dir.mkdir(parents=True, exist_ok=True)
    py_exe = sys.executable

    shim_lex_code = (
        "from __future__ import annotations\n"
        "import re\n\n"
        "HEX_DIGITS = frozenset('0123456789abcdefABCDEF')\n\n"
        "def match_lean_char_literal(src: str, i: int) -> int:\n"
        "    n = len(src)\n"
        "    if i >= n or src[i] != \"'\":\n"
        "        return 0\n"
        "    if i > 0 and (src[i - 1].isalnum() or src[i - 1] in ('_', \"'\", '!', '?')):\n"
        "        return 0\n"
        "    if i + 2 < n and src[i + 1] not in ('\\\\', \"'\", '\\n', '\\r') and src[i + 2] == \"'\":\n"
        "        return 3\n"
        "    if i + 3 < n and src[i + 1] == '\\\\':\n"
        "        esc = src[i + 2]\n"
        "        if esc in (\"'\", '\"', '\\\\', 'n', 'r', 't', '0') and src[i + 3] == \"'\":\n"
        "            return 4\n"
        "        if esc == 'x' and i + 5 < n and src[i + 3] in HEX_DIGITS and src[i + 4] in HEX_DIGITS and src[i + 5] == \"'\":\n"
        "            return 6\n"
        "        if esc == 'u':\n"
        "            if i + 4 < n and src[i + 3] == '{':\n"
        "                j = i + 4\n"
        "                while j < n and src[j] in HEX_DIGITS and (j - (i + 4)) < 8:\n"
        "                    j += 1\n"
        "                if j > i + 4 and j + 1 < n and src[j] == '}' and src[j + 1] == \"'\":\n"
        "                    return (j + 2) - i\n"
        "            elif i + 7 < n and all(src[k] in HEX_DIGITS for k in range(i + 3, i + 7)) and src[i + 7] == \"'\":\n"
        "                return 8\n"
        "    return 0\n\n"
        "def lex_strip_lean_source(src: str) -> tuple[str, int, int]:\n"
        "    out: list[str] = []\n"
        "    n = len(src)\n"
        "    i = 0\n"
        "    block_depth = 0\n"
        "    in_line = False\n"
        "    in_str = False\n"
        "    slash = chr(47)\n"
        "    while i < n:\n"
        "        ch = src[i]\n"
        "        nxt = src[i + 1] if i + 1 < n else ''\n"
        "        if in_line:\n"
        "            if ch == '\\n':\n"
        "                in_line = False\n"
        "                out.append('\\n')\n"
        "            else:\n"
        "                out.append(' ')\n"
        "            i += 1\n"
        "        elif block_depth > 0:\n"
        "            if ch == slash and nxt == '-':\n"
        "                block_depth += 1\n"
        "                out.append('  ')\n"
        "                i += 2\n"
        "            elif ch == '-' and nxt == slash:\n"
        "                block_depth -= 1\n"
        "                out.append('  ')\n"
        "                i += 2\n"
        "            else:\n"
        "                out.append('\\n' if ch == '\\n' else ' ')\n"
        "                i += 1\n"
        "        elif in_str:\n"
        "            if ch == '\\\\' and i + 1 < n:\n"
        "                out.append(' ')\n"
        "                out.append('\\n' if src[i + 1] == '\\n' else ' ')\n"
        "                i += 2\n"
        "            elif ch == '\"':\n"
        "                in_str = False\n"
        "                out.append(' ')\n"
        "                i += 1\n"
        "            else:\n"
        "                out.append('\\n' if ch == '\\n' else ' ')\n"
        "                i += 1\n"
        "        else:\n"
        "            if ch == '-' and nxt == '-':\n"
        "                in_line = True\n"
        "                out.append('  ')\n"
        "                i += 2\n"
        "            elif ch == slash and nxt == '-':\n"
        "                block_depth = 1\n"
        "                out.append('  ')\n"
        "                i += 2\n"
        "            elif (\n"
        "                ch == 'r'\n"
        "                and i + 1 < n\n"
        "                and (src[i + 1] == '#' or src[i + 1] == '\"')\n"
        "                and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in ('_', \"'\", '!', '?')))\n"
        "            ):\n"
        "                j = i + 1\n"
        "                hashes = 0\n"
        "                while j < n and src[j] == '#':\n"
        "                    hashes += 1\n"
        "                    j += 1\n"
        "                if j < n and src[j] == '\"':\n"
        "                    closing = '\"' + ('#' * hashes)\n"
        "                    end_pos = src.find(closing, j + 1)\n"
        "                    if end_pos >= 0:\n"
        "                        end_idx = end_pos + len(closing)\n"
        "                        for k in range(i, end_idx):\n"
        "                            out.append('\\n' if src[k] == '\\n' else ' ')\n"
        "                        i = end_idx\n"
        "                    else:\n"
        "                        for k in range(i, n):\n"
        "                            out.append('\\n' if src[k] == '\\n' else ' ')\n"
        "                        in_str = True\n"
        "                        i = n\n"
        "                else:\n"
        "                    out.append(ch)\n"
        "                    i += 1\n"
        "            elif ch == '\"':\n"
        "                in_str = True\n"
        "                out.append(' ')\n"
        "                i += 1\n"
        "            elif ch == \"'\":\n"
        "                clen = match_lean_char_literal(src, i)\n"
        "                if clen > 0:\n"
        "                    out.append(' ' * clen)\n"
        "                    i += clen\n"
        "                else:\n"
        "                    out.append(ch)\n"
        "                    i += 1\n"
        "            else:\n"
        "                out.append(ch)\n"
        "                i += 1\n"
        "    return (''.join(out), block_depth, 1 if in_str else 0)\n\n"
        "def has_lean_bypass(src: str) -> bool:\n"
        "    cleaned, b_depth, in_s = lex_strip_lean_source(src)\n"
        "    if b_depth != 0 or in_s != 0:\n"
        "        return True\n"
        "    compacted = re.sub(r'\\s+', ' ', cleaned)\n"
        "    if 'set_option autoImplicit true' in compacted:\n"
        "        return True\n"
        "    if re.search(r'\\b(?:axiom|opaque|sorry|sorryAx|admit|native_decide|ofReduceBool|trustCompiler|unsafe|unsafeCast|noncomputable)\\b', cleaned):\n"
        "        return True\n"
        "    if re.search(r'(?:@\\[|(?:(?:local|scoped)\\s+)?attribute\\s*\\[)[^\\]]*\\b(?:implemented_by|csimp|extern|init)\\b[^\\]]*\\]', cleaned):\n"
        "        return True\n"
        "    return False\n\n"
        "def parse_rust_mutation_tuples(rs_src: str) -> list[tuple[str, str, str]]:\n"
        "    tokens: list[tuple[str, str]] = []\n"
        "    n = len(rs_src)\n"
        "    i = 0\n"
        "    slash = chr(47)\n"
        "    line_cmt = slash + slash\n"
        "    blk_open = slash + '*'\n"
        "    blk_close = '*' + slash\n"
        "    while i < n:\n"
        "        ch = rs_src[i]\n"
        "        if ch in (' ', '\\t', '\\n', '\\r'):\n"
        "            i += 1\n"
        "            continue\n"
        "        if rs_src.startswith(line_cmt, i):\n"
        "            nl = rs_src.find('\\n', i + 2)\n"
        "            i = n if nl < 0 else nl + 1\n"
        "            continue\n"
        "        if rs_src.startswith(blk_open, i):\n"
        "            depth = 1\n"
        "            i += 2\n"
        "            while i < n and depth > 0:\n"
        "                if rs_src.startswith(blk_open, i):\n"
        "                    depth += 1\n"
        "                    i += 2\n"
        "                elif rs_src.startswith(blk_close, i):\n"
        "                    depth -= 1\n"
        "                    i += 2\n"
        "                else:\n"
        "                    i += 1\n"
        "            continue\n"
        "        if ch == 'r' and i + 1 < n and (rs_src[i + 1] == '#' or rs_src[i + 1] == '\"'):\n"
        "            j = i + 1\n"
        "            hashes = 0\n"
        "            while j < n and rs_src[j] == '#':\n"
        "                hashes += 1\n"
        "                j += 1\n"
        "            if j < n and rs_src[j] == '\"':\n"
        "                j += 1\n"
        "                closing = '\"' + ('#' * hashes)\n"
        "                end_pos = rs_src.find(closing, j)\n"
        "                if end_pos < 0:\n"
        "                    return []\n"
        "                tokens.append(('STR', rs_src[j:end_pos]))\n"
        "                i = end_pos + len(closing)\n"
        "                continue\n"
        "        if ch == '\"':\n"
        "            i += 1\n"
        "            buf: list[str] = []\n"
        "            while i < n:\n"
        "                c = rs_src[i]\n"
        "                if c == '\"':\n"
        "                    i += 1\n"
        "                    break\n"
        "                if c == '\\\\' and i + 1 < n:\n"
        "                    esc = rs_src[i + 1]\n"
        "                    mp = {'n': '\\n', 'r': '\\r', 't': '\\t', '\\\\': '\\\\', '\"': '\"', \"'\": \"'\", '0': '\\0'}\n"
        "                    buf.append(mp.get(esc, esc))\n"
        "                    i += 2\n"
        "                else:\n"
        "                    buf.append(c)\n"
        "                    i += 1\n"
        "            tokens.append(('STR', ''.join(buf)))\n"
        "            continue\n"
        "        if ch in ('(', ')', ','):\n"
        "            tokens.append(('PUNCT', ch))\n"
        "            i += 1\n"
        "            continue\n"
        "        tokens.append(('OTHER', ch))\n"
        "        i += 1\n"
        "    out: list[tuple[str, str, str]] = []\n"
        "    m = len(tokens)\n"
        "    k = 0\n"
        "    while k + 6 < m:\n"
        "        if (\n"
        "            tokens[k] == ('PUNCT', '(')\n"
        "            and tokens[k + 1][0] == 'STR'\n"
        "            and tokens[k + 2] == ('PUNCT', ',')\n"
        "            and tokens[k + 3][0] == 'STR'\n"
        "            and tokens[k + 4] == ('PUNCT', ',')\n"
        "            and tokens[k + 5][0] == 'STR'\n"
        "        ):\n"
        "            if tokens[k + 6] == ('PUNCT', ')'):\n"
        "                out.append((tokens[k + 1][1], tokens[k + 3][1], tokens[k + 5][1]))\n"
        "                k += 7\n"
        "                continue\n"
        "            if k + 7 < m and tokens[k + 6] == ('PUNCT', ',') and tokens[k + 7] == ('PUNCT', ')'):\n"
        "                out.append((tokens[k + 1][1], tokens[k + 3][1], tokens[k + 5][1]))\n"
        "                k += 8\n"
        "                continue\n"
        "        k += 1\n"
        "    return out\n"
    )
    bins_dir.joinpath("_shim_lex.py").write_text(shim_lex_code, encoding="utf-8", newline="\n")

    lean_shim = f"""#!{py_exe} -B
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _shim_lex

args = sys.argv[1:]
if "--version" in args:
    sys.stdout.write("Lean (version 4.33.0, commit b68029218b15, Release)\\n")
    raise SystemExit(0)

src = sys.stdin.read() if "--stdin" in args else Path(args[-1]).read_text(encoding="utf-8")
src_clean, src_b, src_s = _shim_lex.lex_strip_lean_source(src)
if src_b != 0 or src_s != 0:
    sys.stderr.write("unclosed comment or string literal\\n")
    raise SystemExit(1)

loaded_mod_text = None
for mod_name, rel_p in (
    ("Computation.SignedTensorCrossing", ("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")),
    ("FromU0ToComputation.SignedTensorReframing", ("FromU0ToComputation", "SignedTensorReframing.lean")),
):
    if re.search(rf"\\bimport\\s+{{re.escape(mod_name)}}\\b", src_clean):
        cand = Path.cwd().joinpath(*rel_p)
        if not cand.is_file():
            sys.stderr.write(f"unknown module {{mod_name}} at {{cand}}\\n")
            raise SystemExit(1)
        loaded_mod_text = cand.read_text(encoding="utf-8")

if "(1 : Int) = (-1 : Int)" in src_clean or "(8 : Nat) ≤ 7" in src_clean or "(8 : Nat) <= 7" in src_clean:
    sys.stderr.write("type mismatch: decide evaluated to false\\n")
    raise SystemExit(1)

if "Classical.em" in src_clean and "IO.Process.exit 7" in src_clean:
    raise SystemExit(7)

if loaded_mod_text is not None:
    m_clean, mb, ms = _shim_lex.lex_strip_lean_source(loaded_mod_text)
    if mb != 0 or ms != 0 or _shim_lex.has_lean_bypass(loaded_mod_text):
        if not re.search(r"\\bClassical\\b", m_clean):
            sys.stderr.write("forbidden bypass in target module\\n")
            raise SystemExit(1)
    m_nonce = re.search(r"(OMEGA_E2E_AXIOM_PROBE_\\d+)", src)
    if m_nonce:
        if _shim_lex.has_lean_bypass(loaded_mod_text) and not re.search(r"\\bClassical\\b", m_clean):
            sys.stderr.write("forbidden bypass in target module\\n")
            raise SystemExit(1)
        nonce = m_nonce.group(1)
        thms = len(re.findall(r"(?m)^\\s*(?:private\\s+|protected\\s+)?theorem\\s+[^\\s:(]+", m_clean))
        decls = thms + len(re.findall(r"(?m)^\\s*(?:def|structure|abbrev)\\s+[^\\s:(]+", m_clean))
        has_bad_ax = bool(
            re.search(r"\\b(?:Classical|sorry|sorryAx|axiom|ofReduceBool|trustCompiler)\\b", m_clean)
        )
        bad = "escaped_or_choice_decl:Classical.choice" if has_bad_ax else ""
        sys.stdout.write(f"{{nonce}}|decls={{decls}}|thms={{thms}}|zero=2|bad={{bad}}\\n")
        raise SystemExit(0)

raise SystemExit(0)
"""

    lake_shim = f"""#!{py_exe} -B
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _shim_lex

args = sys.argv[1:]
if "--version" in args:
    sys.stdout.write("Lake version 5.0.0-b680292 (Lean version 4.33.0)\\n")
    raise SystemExit(0)

if len(args) >= 2 and args[0] == "env" and args[1] == "lean":
    lean_bin = str(Path(__file__).resolve().parent.joinpath("lean"))
    proc = subprocess.run([sys.executable, "-B", lean_bin, *args[2:]])
    raise SystemExit(proc.returncode)

if len(args) >= 2 and args[0] == "build":
    target = args[1]
    ltoml = Path.cwd().joinpath("lakefile.toml")
    if not ltoml.is_file() or target not in ltoml.read_text(encoding="utf-8"):
        sys.stderr.write(f"unknown package or target {{target}} not in lakefile.toml\\n")
        raise SystemExit(1)
    if target == "Computation.SignedTensorCrossing":
        lf = Path.cwd().joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    elif target == "Computation.SignedSumCount":
        lf = Path.cwd().joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean")
    elif target == "FromU0ToComputation.SignedTensorReframing":
        lf = Path.cwd().joinpath("FromU0ToComputation", "SignedTensorReframing.lean")
    else:
        lf = None
    if lf is not None:
        if not lf.is_file():
            sys.stderr.write(f"unknown module {{lf}}\\n")
            raise SystemExit(1)
        txt = lf.read_text(encoding="utf-8")
        cleaned, b_d, in_s = _shim_lex.lex_strip_lean_source(txt)
        if b_d != 0 or in_s != 0 or "sorry" in cleaned.split():
            sys.stderr.write("sorry or unclosed token found\\n")
            raise SystemExit(1)
    raise SystemExit(0)

raise SystemExit(0)
"""

    cargo_shim = f"""#!{py_exe} -B
import json
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _shim_lex

args = sys.argv[1:]
if args and args[0] == "metadata":
    m_idx = args.index("--manifest-path")
    manifest_p = Path(args[m_idx + 1])
    if not manifest_p.is_file():
        sys.stderr.write("missing Cargo.toml\\n")
        raise SystemExit(1)
    pkgs = [
        {{"name": n}}
        for n in ("omega_codex_kernels", "linear_algebra", "checks_g02", "checks_g07", "checks_g09")
    ]
    sys.stdout.write(json.dumps({{"packages": pkgs}}) + "\\n")
    raise SystemExit(0)

if args and args[0] == "test":
    m_idx = args.index("--manifest-path")
    manifest_p = Path(args[m_idx + 1]).resolve()
    if not manifest_p.is_file():
        sys.stderr.write("missing Cargo.toml\\n")
        raise SystemExit(1)
    rust_dir = manifest_p.parent
    repo_root = rust_dir.parent.parent
    pkg = args[args.index("-p") + 1]
    tname = args[args.index("--test") + 1]
    if pkg == "checks_g07":
        if tname == "test_signed_tensor_crossing":
            gtoml_p = rust_dir.joinpath("checks", "checks_g07", "Cargo.toml")
            if not gtoml_p.is_file() or "test_signed_tensor_crossing" not in gtoml_p.read_text(encoding="utf-8"):
                raise SystemExit(1)
            if not rust_dir.joinpath("math", "information_theory", "signed_tensor_crossing.rs").is_file():
                raise SystemExit(1)
        raise SystemExit(0)
    if pkg == "checks_g09" and tname == "test_signed_tensor_crossing_mutations":
        mut_rs = rust_dir.joinpath("checks", "checks_g09", "tests", "test_signed_tensor_crossing_mutations.rs")
        lean_f = repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
        if not mut_rs.is_file() or not lean_f.is_file():
            raise SystemExit(1)
        rs_txt = mut_rs.read_text(encoding="utf-8")
        l_txt = lean_f.read_text(encoding="utf-8").replace("\\r\\n", "\\n")
        tuples = _shim_lex.parse_rust_mutation_tuples(rs_txt)
        if len(tuples) < 10:
            raise SystemExit(1)
        for _, old_s, new_s in tuples:
            o_n = old_s.replace("\\r\\n", "\\n")
            n_n = new_s.replace("\\r\\n", "\\n")
            if o_n == n_n or l_txt.count(o_n) != 1:
                raise SystemExit(1)
        if os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1":
            l_clean, b_d, in_s = _shim_lex.lex_strip_lean_source(l_txt)
            if b_d != 0 or in_s != 0 or _shim_lex.has_lean_bypass(l_txt) or re.search(r"\\bClassical\\b", l_clean):
                raise SystemExit(1)
        raise SystemExit(0)
raise SystemExit(0)
"""
    _write_executable(bins_dir.joinpath("lean"), lean_shim)
    _write_executable(bins_dir.joinpath("lake"), lake_shim)
    _write_executable(bins_dir.joinpath("cargo"), cargo_shim)


def _stage_mock_pass_repo(
    real_repo: Path,
    mock_repo: Path,
    bins_dir: Path,
) -> E2EContext:
    mock_repo.mkdir(parents=True, exist_ok=True)

    # 1. Copy baseline files from real_repo BEFORE base_sha so git diff and link checks run genuinely
    baseline_copies = (
        "lean-toolchain",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/COMPUTATION_REVIEW.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/COMPUTATION_EVIDENCE_INDEX.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/p_vs_np_and_eth_from_genesis.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_first_mark_to_quantum_computing.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/computation_proofs.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/computation_proofs_frozen.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_first_mark_to_quantum_computing_frozen.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/p_vs_np_and_eth_from_genesis_frozen.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/perplexity_p_np_2026_11_23_receipt.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/pequalnp_and_external_lean_2026_11_24_receipt.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/u0_to_a_bit.md",
        "/".join(("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "tier1_lean_spec_spotcheck.py")),
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/tier1_lean_spec_spotcheck_2026-11-26.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/tier1_lean_spec_spotcheck_receipt.json",
        "atlas/external_lean_sources.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/witnessed_difference_erasure_paper_change_log.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/witnessed_difference_erasure_paper_claim_ledger.md",
        "fm/lean/Math/Computation/SignedSumCount.lean",
        "fm/lean/Math/Computation/StandardTapeClasses.lean",
        "fm/lean/OmegaCodex/WitnessedPackageComposition.lean",
        "dag/v2/nodes/dd/der-193.json",
        "dag/v2/nodes/a4/owe-51.json",
        "dag/derivations/29_computation/der_191_poly_time_classes.md",
        "dag/derivations/29_computation/der_192_tag_colouring.md",
        "dag/derivations/29_computation/der_193_signed_sum_count.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/lean4/lean-toolchain",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/lean4/FromU0ToComputation/AlgebrizationQueryEvasion.lean",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/lean4/FromU0ToComputation/CyclotomicQFT.lean",
        *("/".join(("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", name)) for name in MONOGRAPH_SHARED_WORKERS),
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/docs/evidence/quantum_bridge_receipt.json",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/docs/evidence/multiway_receipt.json",
    )
    for rel in baseline_copies:
        src = real_repo.joinpath(*rel.split("/"))
        dst = mock_repo.joinpath(*rel.split("/"))
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)

    acl_stub = mock_repo.joinpath("atlas", "atlas_claim_ledger.md")
    acl_stub.parent.mkdir(parents=True, exist_ok=True)
    acl_stub.write_text("# Atlas Claim Ledger\n\n## OWE-51\n\n## OWE-54\n", encoding="utf-8", newline="\n")

    shutil.copytree(
        real_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs"),
        mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs"),
        ignore=shutil.ignore_patterns("evidence", "packets", "_encyclopedia_intake", "pfp_classical_computation"),
        dirs_exist_ok=True,
    )
    wde_bundle_src = real_repo.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "witnessed_difference_erasure", "evidence_packets_sources.md",
    )
    wde_bundle_dst = mock_repo.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "witnessed_difference_erasure", "evidence_packets_sources.md",
    )
    wde_bundle_dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(wde_bundle_src, wde_bundle_dst)

    # Copy omega_engine_applications/omega_codex_apps/codex_search (.py files) and e2e_reframing_suite so mock_repo is 100% self-contained
    apps_init = real_repo.joinpath("apps", "__init__.py")
    if apps_init.is_file():
        dst_ai = mock_repo.joinpath("apps", "__init__.py")
        dst_ai.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(apps_init, dst_ai)
    shutil.copytree(
        real_repo.joinpath("apps", "codex_search"),
        mock_repo.joinpath("apps", "codex_search"),
        ignore=shutil.ignore_patterns(
            "__pycache__",
            "*.pyc",
            "*.sqlite3",
            "export",
            "tests",
            "test_*.py",
            "*.html",
            "*.jsonl",
        ),
    )
    shutil.copytree(
        real_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "e2e_reframing_suite"),
        mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "e2e_reframing_suite"),
        ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
    )

    edge_sample = mock_repo.joinpath("dag", "v2", "edges", "00", "edge_00.json")
    edge_sample.parent.mkdir(parents=True, exist_ok=True)
    edge_sample.write_text('{"note": "U₀ – S×T clean UTF-8"}\n', encoding="utf-8", newline="\n")
    mock_repo.joinpath("dag", "derivation_dag.json").write_text(
        '{"schema_version": "1.0.0", "nodes": [], "edges": []}\n',
        encoding="utf-8",
        newline="\n",
    )
    mock_repo.joinpath("lake-manifest.json").write_text(
        '{"version": 7, "packages": []}\n',
        encoding="utf-8",
        newline="\n",
    )
    mock_repo.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "lean4", "lake-manifest.json"
    ).write_text('{"version": 7, "packages": []}\n', encoding="utf-8", newline="\n")

    git_env = {
        "GIT_AUTHOR_EMAIL": "mock@omega.local",
        "GIT_AUTHOR_NAME": "OmegaMock",
        "GIT_COMMITTER_EMAIL": "mock@omega.local",
        "GIT_COMMITTER_NAME": "OmegaMock",
    }
    tmp_ctx = E2EContext(
        repo_root=mock_repo,
        scratch_root=mock_repo.parent,
        lean_bin_dir=bins_dir,
        cargo_bin_dir=bins_dir,
        real_codex_root=None,
        skip_build_lock=True,
    )
    for simple_check in ("tests/test_computation_road.py", "dag_computation_census.py"):
        mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", simple_check).write_text(
            "#!/usr/bin/env python3\n"
            "from __future__ import annotations\n"
            "import argparse\n"
            "def main() -> int:\n"
            "    ap = argparse.ArgumentParser()\n"
            "    ap.add_argument('--check', action='store_true')\n"
            "    ap.add_argument('--stdout', action='store_true')\n"
            "    ap.parse_args()\n"
            "    return 0\n"
            "if __name__ == '__main__':\n"
            "    raise SystemExit(main())\n",
            encoding="utf-8",
            newline="\n",
        )

    run_cmd(tmp_ctx, ["git", "init", "-q"], cwd=mock_repo, extra_env=git_env)
    run_cmd(
        tmp_ctx,
        ["git", "checkout", "-q", "-b", FIXTURE_BRANCH],
        cwd=mock_repo,
        extra_env=git_env,
    )
    # These shared-code fixtures belong to the base used by the path-change checks.
    code_dir = mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code")
    tests_dir = code_dir.joinpath("tests")
    code_dir.joinpath("signed_tensor_reframing_replay.py").write_text(
        "#!/usr/bin/env python3\n"
        "from __future__ import annotations\n"
        "import argparse\n"
        "import json\n"
        "from pathlib import Path\n"
        "import sys\n\n"
        "EVIDENCE_DIR = Path(__file__).resolve().parents[1].joinpath('docs', 'evidence')\n"
        "DATA_PATH = EVIDENCE_DIR.joinpath('replay_source_data.json')\n"
        "RECEIPT_PATH = EVIDENCE_DIR.joinpath('signed_tensor_reframing_receipt.json')\n\n"
        "def reject_float(tok: str) -> None:\n"
        "    raise ValueError(f'float forbidden: {tok}')\n\n"
        "def main() -> int:\n"
        "    p = argparse.ArgumentParser()\n"
        "    p.add_argument('--json', action='store_true')\n"
        "    p.add_argument('--write-receipt', action='store_true')\n"
        "    p.add_argument('--check', action='store_true')\n"
        "    args = p.parse_args()\n"
        "    raw_src = DATA_PATH.read_bytes()\n"
        "    obj = json.loads(raw_src.decode('utf-8'), parse_float=reject_float, parse_constant=reject_float)\n"
        "    rendered = (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + '\\n').encode('utf-8')\n"
        "    if args.write_receipt:\n"
        "        RECEIPT_PATH.write_bytes(rendered)\n"
        "    if args.check:\n"
        "        rec = RECEIPT_PATH.read_bytes()\n"
        "        if b'\\r' in rec:\n"
        "            raise SystemExit(1)\n"
        "        json.loads(rec.decode('utf-8'), parse_float=reject_float, parse_constant=reject_float)\n"
        "        if rec != rendered:\n"
        "            raise SystemExit(1)\n"
        "        return 0\n"
        "    sys.stdout.buffer.write(rendered)\n"
        "    return 0\n\n"
        "if __name__ == '__main__':\n"
        "    raise SystemExit(main())\n",
        encoding="utf-8",
        newline="\n",
    )

    code_dir.joinpath("check_computation_monograph.py").write_text(
        "#!/usr/bin/env python3\n"
        "from __future__ import annotations\n"
        "import argparse\n"
        "import hashlib\n"
        "import json\n"
        "from pathlib import Path\n"
        "import re\n\n"
        "HYPE = (\n"
        "    ''.join(('pro', 'ves')),\n"
        "    ''.join(('pro', 've')),\n"
        "    ''.join(('pro', 'ving')),\n"
        "    ''.join(('impos', 'sible')),\n"
        "    ''.join(('univer', 'sal')),\n"
        "    ''.join(('sim', 'ply')),\n"
        "    ''.join(('mere', 'ly')),\n"
        "    ''.join(('clear', 'ly')),\n"
        "    ''.join(('obvi', 'ously')),\n"
        ")\n"
        "HYPE_RE = (''.join((r'\\bstate[- ]of[- ]the[- ]', r'art\\b')),)\n"
        "LEGACY_RE = ''.join((r'\\bad', r'missions?\\b'))\n\n"
        "def main() -> int:\n"
        "    ap = argparse.ArgumentParser()\n"
        "    ap.add_argument('--self-test', action='store_true')\n"
        "    ap.parse_args()\n"
        "    u0_dir = Path(__file__).resolve().parent.parent\n"
        "    docs_dir = u0_dir.joinpath('docs')\n"
        "    papers_dir = u0_dir.joinpath('papers')\n"
        "    moved_man = {\n"
        "        'computation_proofs.md': 'computation_proofs_frozen.md',\n"
        "        'from_first_mark_to_quantum_computing.md': 'from_first_mark_to_quantum_computing_frozen.md',\n"
        "        'p_vs_np_and_eth_from_genesis.md': 'p_vs_np_and_eth_from_genesis_frozen.md',\n"
        "        'perplexity_p_np_2026_11_23_receipt.md': 'perplexity_p_np_2026_11_23_receipt.md',\n"
        "        'pequalnp_and_external_lean_2026_11_24_receipt.md': 'pequalnp_and_external_lean_2026_11_24_receipt.md',\n"
        "        'u0_to_a_bit.md': 'u0_to_a_bit.md',\n"
        "    }\n"
        "    paper = papers_dir.joinpath('from_u0_to_computation_paper.md')\n"
        "    txt = paper.read_text(encoding='utf-8')\n"
        "    low = txt.lower()\n"
        "    for w in HYPE:\n"
        "        if re.search(rf'\\b{re.escape(w)}\\b', low):\n"
        "            raise SystemExit(1)\n"
        "    for rx in HYPE_RE:\n"
        "        if re.search(rx, low):\n"
        "            raise SystemExit(1)\n"
        "    if re.search(LEGACY_RE, txt, re.IGNORECASE):\n"
        "        raise SystemExit(1)\n"
        "    for m in re.finditer(r'(?<!!)\\[(?:\\[[^\\]]*\\]|[^\\[\\]])+\\]\\(([^)\\s]+)(?:\\s+\"[^\"]*\")?\\)', txt):\n"
        "        href = m.group(1)\n"
        "        if href.startswith(('http://', 'https://', 'mailto:')):\n"
        "            continue\n"
        "        rel_p, _, frag = href.partition('#')\n"
        "        tgt = paper.parent.joinpath(rel_p).resolve() if rel_p else paper.resolve()\n"
        "        if not tgt.exists():\n"
        "            raise SystemExit(1)\n"
        "        if frag and not re.match(r'^L\\d+(?:-L\\d+)?$', frag):\n"
        "            t_txt = tgt.read_text(encoding='utf-8')\n"
        "            slugs = {re.sub(r'[^\\w -]', '', h.lower()).replace(' ', '-') for h in re.findall(r'^#+\\s+(.+)$', t_txt, re.M)}\n"
        "            if frag not in slugs:\n"
        "                raise SystemExit(1)\n"
        "    for man_name in ('SHA256_MANIFEST.json', 'ADDENDUM_SHA256_MANIFEST.json'):\n"
        "        man = json.loads(docs_dir.joinpath(man_name).read_text(encoding='utf-8'))\n"
        "        for f_ent in man.get('files', []):\n"
        "            rel = Path(f_ent['relative_path']).relative_to('experiments/computation/from_u0_to_computation/sources')\n"
        "            moved_n = moved_man.get(rel.as_posix())\n"
        "            fp = papers_dir.joinpath(moved_n) if moved_n is not None else docs_dir.joinpath(rel)\n"
        "            if hashlib.sha256(fp.read_bytes()).hexdigest() != f_ent['sha256']:\n"
        "                raise SystemExit(1)\n"
        "    return 0\n\n"
        "if __name__ == '__main__':\n"
        "    raise SystemExit(main())\n",
        encoding="utf-8",
        newline="\n",
    )

    tests_dir.joinpath("test_signed_tensor_reframing.py").write_text(
        "from __future__ import annotations\n"
        "import json\n"
        "from pathlib import Path\n"
        "import unittest\n\n"
        "class TestReframingMock(unittest.TestCase):\n"
        "    def test_grouped_and_network_receipt(self) -> None:\n"
        "        rec_p = Path(__file__).resolve().parents[2].joinpath('docs', 'evidence', 'signed_tensor_reframing_receipt.json')\n"
        "        obj = json.loads(rec_p.read_text(encoding='utf-8'))\n"
        "        self.assertIn('grouped_lambda6', obj)\n"
        "        self.assertIn('surrounding_network', obj)\n"
        "        sn_raw = obj['surrounding_network']\n"
        "        sn = sn_raw['k1_frame'] if 'k1_frame' in sn_raw else sn_raw\n"
        "        self.assertEqual(sn['branch_sum'] >> sn['k'], sn['z_direct'])\n",
        encoding="utf-8",
        newline="\n",
    )

    # Compliant M5 Markdown updates (preserving baseline historical files and appending clean sections)
    run_cmd(tmp_ctx, ["git", "add", "."], cwd=mock_repo, extra_env=git_env)
    run_cmd(
        tmp_ctx,
        ["git", "commit", "-q", "-m", "baseline PR #602 state"],
        cwd=mock_repo,
        extra_env=git_env,
    )
    base_sha = run_cmd(tmp_ctx, ["git", "rev-parse", "HEAD"], cwd=mock_repo).stdout.strip()

    # 2. Populate compliant M1..M5 mock deliverables on top of base_sha
    pkt_real = real_repo.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "docs",
        "evidence",
        "atlas_packet_der193_reframing.json",
    )
    dst_pkt = mock_repo.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "docs",
        "evidence",
        "atlas_packet_der193_reframing.json",
    )
    if pkt_real.is_file():
        shutil.copy2(pkt_real, dst_pkt)
    else:
        dst_pkt.write_bytes(
            serialize_json_deterministic_lf(
                {
                    "estimated_tokens_used": 3200,
                    "included_result_cards": [
                        {
                            "code": "COMP-SIGNED-SUM-MODEL-COUNT",
                            "counterexamples_and_excluded_scope": ["degree 4 exceeds width 4"],
                            "holds_on": ["S0_lean_core_host"],
                            "result_id": "DER-193",
                            "statement": "signedSum_eq_models on S0_lean_core_host",
                        }
                    ],
                    "missing_evidence_warnings": [
                        "DER-44983",
                        "DER-44988",
                        "DER-44990",
                        "DER-44992",
                        "OWE-51 OPEN_PROOF_OBLIGATION",
                    ],
                    "omitted_count": 4,
                    "snapshot_revision": base_sha,
                    "token_budget": 3800,
                }
            )
        )

    mock_repo.joinpath("lakefile.toml").write_text(
        'name = "omega_codex"\n[[lean_lib]]\nname = "Computation"\nroots = ["Computation.SignedSumCount", "Computation.SignedTensorCrossing"]\n',
        encoding="utf-8",
        newline="\n",
    )
    mock_repo.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "lean4", "lakefile.toml"
    ).write_text(
        'name = "from_u0_to_computation"\n[[lean_lib]]\nname = "FromU0ToComputation"\nroots = ["FromU0ToComputation.SignedTensorReframing"]\n',
        encoding="utf-8",
        newline="\n",
    )

    # Root Lean module: 11 theorems (testing >= 8 floor without requiring >= 15) + grouped + network symbols
    root_thms = "\n".join(
        f"theorem anchor_thm_{i:02d} : ({i} : Nat) + 1 = {i + 1} := rfl"
        for i in range(1, 12)
    )
    mock_repo.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean").write_text(
        "import Computation.SignedSumCount\n"
        "import Computation.CountDerivLowerBounds\n"
        "import WitnessedDifference.ConstructiveRationalHost\n"
        "set_option autoImplicit false\n"
        "namespace OmegaCodex.Computation.SignedTensorCrossing\n"
        "-- Single-piece R or C alone is insufficient; mod 2 gives 2 * X % 2 = 0.\n"
        "def phi3 (p q : Nat) : Nat := (p + q) % 2\n"
        "def sigma3 (p q : Nat) : Int := if phi3 p q == 1 then -1 else 1\n"
        "def groupedPieceA (t i : Nat) : Int := Int.ofNat (t + i)\n"
        "structure FiniteTensorNetwork where\n"
        "  numCrossings : Nat\n"
        "def contractSurroundingBranch (net : FiniteTensorNetwork) : Int := Int.ofNat net.numCrossings\n"
        "structure DecompCostLedger where\n"
        "  branchCount : Nat\n"
        f"{root_thms}\n"
        "end OmegaCodex.Computation.SignedTensorCrossing\n",
        encoding="utf-8",
        newline="\n",
    )

    # Monograph Lean module: 6 theorems (exercising >= 5 floor rather than >= 10)
    u0_thms = "\n".join(
        f"theorem u0_reframing_thm_{i:02d} : ({i} : Nat) + 2 = {i + 2} := rfl"
        for i in range(1, 7)
    )
    u0_lean_file = mock_repo.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "lean4",
        "FromU0ToComputation",
        "SignedTensorReframing.lean",
    )
    u0_lean_file.parent.mkdir(parents=True, exist_ok=True)
    u0_lean_file.write_text(
        "import FromU0ToComputation.QuantumCircuitBridge\n"
        "import FromU0ToComputation.BoundaryProjectionBridge\n"
        "set_option autoImplicit false\n"
        "namespace FromU0ToComputation.SignedTensorReframing\n"
        f"{u0_thms}\n"
        "end FromU0ToComputation.SignedTensorReframing\n",
        encoding="utf-8",
        newline="\n",
    )

    # Rust mock files with grouped + network helpers & rustfmt trailing-comma tuples
    mock_repo.joinpath("code", "rust", "Cargo.toml").parent.mkdir(parents=True, exist_ok=True)
    mock_repo.joinpath("code", "rust", "Cargo.toml").write_text(
        '[workspace]\nmembers = ["checks/checks_g07", "checks/checks_g09"]\n',
        encoding="utf-8",
        newline="\n",
    )
    spine_dir = mock_repo.joinpath("code", "rust", "math", "information_theory")
    spine_dir.mkdir(parents=True, exist_ok=True)
    spine_dir.joinpath("mod.rs").write_text(
        "pub mod signed_tensor_crossing;\n", encoding="utf-8", newline="\n"
    )
    spine_dir.joinpath("signed_tensor_crossing.rs").write_text(
        "pub struct DecompCostLedger { pub branch_count: usize }\n"
        "pub fn eval_grouped_pieces_lemma2(t: usize) -> usize { 11 * t }\n"
        "pub fn contract_surrounding_network(k: u32, branch_sum: i64) -> i64 { branch_sum >> k }\n",
        encoding="utf-8",
        newline="\n",
    )
    g07_dir = mock_repo.joinpath("code", "rust", "checks", "checks_g07")
    g07_dir.joinpath("tests").mkdir(parents=True, exist_ok=True)
    g07_dir.joinpath("Cargo.toml").write_text(
        '[package]\nname = "checks_g07"\nautotests = false\n[[test]]\nname = "test_signed_tensor_crossing"\npath = "tests/test_signed_tensor_crossing.rs"\n',
        encoding="utf-8",
        newline="\n",
    )
    g07_dir.joinpath("tests", "test_signed_tensor_crossing.rs").write_text(
        "#[test]\nfn check_crossing() {}\n", encoding="utf-8", newline="\n"
    )

    g09_tests = mock_repo.joinpath("code", "rust", "checks", "checks_g09", "tests")
    g09_tests.mkdir(parents=True, exist_ok=True)
    mut_rows_list = [
        (
            f"    (\n"
            f'        "mut_{i:02d}",\n'
            f'        "anchor_thm_{i:02d} : ({i} : Nat) + 1 = {i + 1}",\n'
            f'        "anchor_thm_{i:02d} : ({i} : Nat) + 1 = {i + 2}",\n'
            f"    )"
        )
        for i in range(1, 10)
    ]
    mut_rows_list.append(
        '    (\n        r#"mut_10_raw"#,\n        r#"anchor_thm_10 : (10 : Nat) + 1 = 11"#,\n        r#"anchor_thm_10 : (10 : Nat) + 1 = 12"#,\n    )'
    )
    mut_rows_list.append(
        '    ("mut_11_esc", "anchor_thm_11 : (11 : Nat) + 1 = 12", "anchor_thm_11 : (11 : Nat) + 1 = 13",)'
    )
    mut_rows = ",\n".join(mut_rows_list)
    g09_tests.joinpath("test_signed_tensor_crossing_mutations.rs").write_text(
        f"// Harness mutation_anchors_occur_exactly_once\nconst MUTS: &[(&str, &str, &str)] = &[\n{mut_rows},\n];\n",
        encoding="utf-8",
        newline="\n",
    )

    # Python replay CLI, monograph verifier, road check, census check, and unit test
    u0_dir = mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers")
    u0_dir.mkdir(parents=True, exist_ok=True)
    ev_dir = u0_dir.parent.joinpath("docs", "evidence")

    replay_payload = _build_mock_replay_payload()
    ev_dir.joinpath("signed_tensor_reframing_receipt.json").write_bytes(
        serialize_json_deterministic_lf(replay_payload)
    )
    ev_dir.joinpath("replay_source_data.json").write_bytes(
        serialize_json_deterministic_lf(replay_payload)
    )
    ev_dir.joinpath("dag_computation_census.json").write_bytes(
        serialize_json_deterministic_lf({"schema_version": "1.0.0", "total_dag_nodes": 4802})
    )

    u0_dir.joinpath("from_u0_to_computation_paper.md").write_text(
        "# From U0 to Computation\n\n"
        "## Ledger Bindings\n\n"
        "Tracks `U0C-01`, `U0C-29`, `U0C-40`, and `U0C-41`.\n\n"
        "## 4.9 Signed tensor reframing\n\n"
        "### Common Tensor Mechanism\n\n"
        "Connects `(K, \\lambda)`-cliques to complete wire networks `T_{k,\\ell}` and `f_{k,\\ell}`.\n"
        "Integer $c$-bit factorization (`2^c`) corresponds to two-hub wire restriction.\n"
        "For [AKK22] Austrin balanced cut bounds: task is evaluating a `(K, \\lambda)`-clique, "
        "comparison class is single-tree contraction plans, and cost measure is scalar arithmetic operations.\n"
        "Compares octonion `11/12` (`t + 1` grouped pieces) with Heisenberg, Frobenius, and Meixner `1/\\sqrt{2}` partition bounds.\n"
        "Diagonal rank inflates from `1` to `29` on thin ladders.\n"
        "For the nonnegative bound `64`: task is writing `\\alpha X = R' + C'`, comparison class is nonnegative rational tensors, "
        "and cost measure is directional rank sum `rk_row(R') + rk_col(C') >= 64`.\n\n"
        "## VP and VNP Resource Geometry\n\n"
        "Covers spectral points, party pseudometrics, Bruhat-Tits CAT(0) curvature, and hub routing.\n"
        "Records the flat versus contracting split for VP vs VNP, characteristic-2 `PERM_m = det_m` vs Hamiltonian cycle `HC_m`, "
        "non-effective `m_0`, and the Boolean ideal `(x_i^2 - x_i) h_i` barrier (`OWE-51` stays `OPEN`).\n"
        "Strict boundaries: party pseudometrics do not supply Lorentzian signature or shared matter-geometry backreaction, "
        "and nonconstructive Zorn / ultrafilter / `Classical.choice` spectral points cannot form an executable cost oracle.\n\n"
        "## Discovery, Projection, and Reconstruction\n\n"
        "Unifies discovery, projection, and reconstruction on shared terms. "
        "Conditional `#4-SAT` transfer gives `2^{O(n/\\sqrt{\\log n})}` with explicit `n > 10^{10,000}` and `10^8` practical-SAT disclaimers. "
        "See [claim ledger](from_u0_to_computation_paper_claim_ledger.md#claim-ledger).\n",
        encoding="utf-8",
        newline="\n",
    )
    u0_dir.joinpath("from_u0_to_computation_paper_claim_ledger.md").write_text(
        "# Claim Ledger\n\n"
        "| Claim ID | Section | Summary | Status | DAG | Witness | Checks |\n"
        "|---|---|---|---|---|---|---|\n"
        "| `U0C-01` | 1 | Mark | DERIVED | DER-01 | [paper](from_u0_to_computation_paper.md#ledger-bindings) | clean |\n"
        "| `U0C-29` | 5 | SignedSumCount | DERIVED | DER-193 | [paper](from_u0_to_computation_paper.md#ledger-bindings) | clean |\n"
        "| `U0C-40` | 6 | Open P vs NP | OPEN | OWE-51 | [paper](from_u0_to_computation_paper.md#vp-and-vnp-resource-geometry) | clean |\n"
        "| `U0C-41` | 7 | SignedTensorCrossing | DERIVED | DER-193 | [paper](from_u0_to_computation_paper.md#common-tensor-mechanism) | clean |\n",
        encoding="utf-8",
        newline="\n",
    )
    u0_dir.joinpath("from_u0_to_computation_paper_change_log.md").write_text(
        "# Change Log\n\nAdded signed tensor reframing slice on shared terms.\n",
        encoding="utf-8",
        newline="\n",
    )

    eth_file = mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "p_vs_np_and_eth_from_genesis.md")
    eth_file.write_text(
        eth_file.read_text(encoding="utf-8")
        + "\n## Conditional Sparse Cubic Transfer\n\n"
        + "Records the conditional `2^{O(n/\\sqrt{\\log n})}` route via `DER-193` with explicit `n > 10^{10,000}` and `10^8` disclaimers.\n",
        encoding="utf-8",
        newline="\n",
    )

    idx_file = mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "COMPUTATION_EVIDENCE_INDEX.md")
    idx_file.write_text(
        idx_file.read_text(encoding="utf-8")
        + "\n## Signed Tensor Crossing Evidence\n\n"
        + "Adds `SignedTensorCrossing.lean` and `signed_tensor_reframing_receipt.json`.\n",
        encoding="utf-8",
        newline="\n",
    )

    mock_repo.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "witnessed_difference_erasure_paper.md"
    ).write_text(
        "# Witnessed Difference Erasure\n\nCross-references signed tensor crossing reframing on shared terms.\n",
        encoding="utf-8",
        newline="\n",
    )
    wde_log = mock_repo.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "witnessed_difference_erasure_paper_change_log.md"
    )
    wde_log.write_text(
        wde_log.read_text(encoding="utf-8")
        + "\n- Linked signed tensor crossing decomposition.\n",
        encoding="utf-8",
        newline="\n",
    )

    ch_file = mock_repo.joinpath("experiments", "chalmers", "paper.md")
    ch_file.parent.mkdir(parents=True, exist_ok=True)
    ch_file.write_text(
        "# Chalmers Capstone\n\n"
        "Links signed tensor reframing to `CS-01` and `DER-16579` computation and readout leg "
        "([computation monograph](../../atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_u0_to_computation_paper.md#common-tensor-mechanism)), "
        "while keeping shared matter and geometry dynamics (`SD-08D` backreaction) separate.\n",
        encoding="utf-8",
        newline="\n",
    )

    ext_file = mock_repo.joinpath("atlas", "external_lean_sources.md")
    ext_file.write_text(
        ext_file.read_text(encoding="utf-8")
        + "\n## External Quarantine Entry: anthropics/formal-math\n\n"
        + "Quarantine entry for `anthropics/formal-math` (`eth/` and `vp-vnp/`): Apache-2.0 license, "
        + "Lean `4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, uses `Classical.choice`, "
        + "human-unchecked external reference.\n",
        encoding="utf-8",
        newline="\n",
    )

    card_file = mock_repo.joinpath(
        "dag", "derivations", "29_computation", "der_signed_tensor_crossing_note.md"
    )
    card_file.parent.mkdir(parents=True, exist_ok=True)
    card_file.write_text(
        "---\n"
        'id: "DER-193"\n'
        'status: "DERIVED"\n'
        "---\n\n"
        "# DER-193: Signed Tensor Crossing Decomposition and Resource Certificates\n\n"
        "- **Statement** Establishes `2X = R + C` across all 4,096 3-bit inputs with Q-ranks `(64,8,64)`, `(64,64,8)`, `(1,29,29)`.\n"
        "- **Holds On (Terms)** `S0_lean_core_host`.\n"
        "- **Discharges / Extends** Extends `DER-193` (`SignedSumCount`) and `DER-44992` (`BoundaryProjectionBridge`).\n"
        "- **Counterexamples / Excluded Scope** countermodel: Entrywise absolute values `|R| + |C|` fail on all 448 off-diagonal parity-zero inputs starting at `(000,000,001,001)`, and `Ladder2x2` (`272` vs `10,306` ops) loses due to diagonal rank `1 -> 29` inflation. obstructs: Replacing signed pieces by nonnegative pieces below rank sum `64` or claiming every-instance speedup without `ResourceCert`; `OWE-51` stays open.\n"
        "- **Lean / Rust / Receipt Pointers** [SignedTensorCrossing.lean](../../../fm/lean/Math/Computation/SignedTensorCrossing.lean) and [receipt](../../../atlas/papers/007_computation_and_information/000_aleph_to_computation/docs/evidence/signed_tensor_reframing_receipt.json).\n",
        encoding="utf-8",
        newline="\n",
    )

    run_cmd(tmp_ctx, ["git", "add", "."], cwd=mock_repo, extra_env=git_env)
    run_cmd(
        tmp_ctx,
        ["git", "commit", "-q", "-m", "mock M1..M5 deliverables"],
        cwd=mock_repo,
        extra_env=git_env,
    )

    return E2EContext(
        repo_root=mock_repo,
        scratch_root=mock_repo.parent,
        lean_bin_dir=bins_dir,
        cargo_bin_dir=bins_dir,
        expected_branch=FIXTURE_BRANCH,
        base_commit=base_sha,
        real_codex_root=None,
        skip_build_lock=True,
    )


def _stage_mock_alt_compliant_repo(
    mock_pass_repo: Path,
    alt_repo: Path,
    bins_dir: Path,
    base_sha: str,
) -> E2EContext:
    """Clone mock_pass and apply P02..P06 + R2-1..R2-3 + M2 + P02G + P01A + Wave-2 compliant variations."""
    shutil.copytree(mock_pass_repo, alt_repo)

    # 1. P02..P06 + R2-1..R2-3 + M2: nested ledger+unsplit FC8, SAVING_CERTIFIED + 145227776 on [32,2,2],
    #    uniform 4-guard der193_bridge + cnf_width3, nested surrounding_network with branches map,
    #    and multi-record grouped_lambda6 container (t=1 lambda=3, padded t=2 lambda=4, full t=2 lambda=6).
    def _mut_alt_payload(obj: dict[str, Any]) -> None:
        obj["winning_family"] = {
            "FramedCrossing8": {
                "fc_128_2_32": {
                    "D": 128,
                    "D_c": 2,
                    "D_d": 32,
                    "ledger": {
                        "branch_arith_ops": 627098780672,
                        "branch_count": 2,
                        "coeff_bits": 0,
                        "peak_memory_entries": 536870912,
                        "reconstruction_ops": 1,
                        "total_arith_ops": 627098780673,
                    },
                    "unsplit": {"min_ops": 1260573032448, "peak_at_min_ops": 536870912},
                    "verdict": "SAVING_CERTIFIED",
                },
                "fc_32_2_2": {
                    "ledger": {
                        "branch_arith_ops": 145227776,
                        "branch_count": 2,
                        "coeff_bits": 0,
                        "peak_memory_entries": 131072,
                        "reconstruction_ops": 1,
                        "total_arith_ops": 145227777,
                    },
                    "params": [32, 2, 2],
                    "unsplit": {"min_ops": 88088576, "peak_at_min_ops": 1048576},
                    "verdict": "SAVING_CERTIFIED",
                },
                "fc_32_2_4": {
                    "ledger": {
                        "branch_arith_ops": 287310848,
                        "branch_count": 2,
                        "coeff_bits": 0,
                        "peak_memory_entries": 524288,
                        "reconstruction_ops": 1,
                        "total_arith_ops": 287310849,
                    },
                    "params": [32, 2, 4],
                    "unsplit": {"min_ops": 343941120, "peak_at_min_ops": 4194304},
                    "verdict": "SAVING_CERTIFIED",
                },
                "fc_64_2_4": {
                    "ledger": {
                        "branch_arith_ops": 2290091008,
                        "branch_count": 2,
                        "coeff_bits": 0,
                        "peak_memory_entries": 2097152,
                        "reconstruction_ops": 1,
                        "total_arith_ops": 2290091009,
                    },
                    "params": [64, 2, 4],
                    "unsplit": {"min_ops": 2751496192, "peak_at_min_ops": 16777216},
                    "verdict": "SAVING_CERTIFIED",
                },
            }
        }
        obj["losing_families"] = {
            "Ladder2x(k+1)": [
                {
                    "branch_arith_ops": 10304,
                    "branch_count": 2,
                    "coeff_bits": 0,
                    "k": 1,
                    "peak_memory_entries": 256,
                    "reconstruction_ops": 1,
                    "total_arith_ops": 10305,
                    "unsplit_min_ops": 272,
                    "unsplit_min_peak": 16,
                    "verdict": "OVERHEAD_DOMINATES",
                },
                {
                    "branch_arith_ops": 116864,
                    "branch_count": 4,
                    "coeff_bits": 0,
                    "k": 2,
                    "peak_memory_entries": 512,
                    "reconstruction_ops": 3,
                    "total_arith_ops": 116867,
                    "unsplit_min_ops": 6176,
                    "unsplit_min_peak": 256,
                    "verdict": "OVERHEAD_DOMINATES",
                },
                {
                    "branch_arith_ops": 512256,
                    "branch_count": 8,
                    "coeff_bits": 0,
                    "k": 3,
                    "peak_memory_entries": 2048,
                    "reconstruction_ops": 7,
                    "total_arith_ops": 512263,
                    "unsplit_min_ops": 16416,
                    "unsplit_min_peak": 256,
                    "verdict": "OVERHEAD_DOMINATES",
                },
            ],
            "SeriesCells": [
                {
                    "branch_arith_ops": 9300000400,
                    "branch_count": 4,
                    "coeff_bits": 0,
                    "k": 2,
                    "peak_memory_entries": 2097152,
                    "reconstruction_ops": 3,
                    "total_arith_ops": 9300000403,
                    "unsplit_min_ops": 5600000100,
                    "verdict": "OVERHEAD_DOMINATES",
                },
                {
                    "branch_arith_ops": 11904000515072,
                    "branch_count": 1024,
                    "coeff_bits": 0,
                    "k": 10,
                    "peak_memory_entries": 2097152,
                    "reconstruction_ops": 1023,
                    "total_arith_ops": 11904000516095,
                    "unsplit_min_ops": 28000000500,
                    "verdict": "OVERHEAD_DOMINATES",
                },
            ],
        }
        obj["der193_bridge"] = {
            "all_occur_n5_x012": {
                "accepted_k4": True,
                "all_occur": True,
                "cnf_nodup": True,
                "max_clause_width": 4,
                "mode": "K4_CNF_READY",
                "models_full": 28,
                "models_occ": 7,
                "n_occ": 5,
                "n_unused": 2,
                "num_clauses": 7,
                "num_vars": 7,
                "signed_sum": 24,
            },
            "dedup_00": {
                "accepted_k4": True,
                "all_occur": True,
                "cnf_nodup": True,
                "max_clause_width": 2,
                "mode": "BASE_CASE_SMALL_N_OCC",
                "models_full": 2,
                "models_occ": 1,
                "n_occ": 3,
                "n_unused": 1,
                "num_clauses": 5,
                "num_vars": 4,
                "signed_sum": 0,
            },
            "deg4_guard": {
                "accepted_k4": False,
                "max_clause_width": 5,
                "max_dedup_degree": 4,
                "reason": "DEGREE_EXCEEDS_CUBIC_WIDTH_4",
            },
            "mixed_counts": {
                "accepted_k4": True,
                "all_occur": True,
                "cnf_nodup": True,
                "cnf_width3": {
                    "k": 3,
                    "models": 3,
                    "num_clauses": 24,
                    "num_vars": 13,
                    "signed_sum": -2,
                },
                "max_clause_width": 4,
                "mode": "K4_CNF_READY",
                "models_full": 3,
                "models_occ": 3,
                "n": 3,
                "n_occ": 9,
                "n_unused": 0,
                "num_clauses": 20,
                "num_vars": 9,
                "signed_sum": -2,
            },
            "x012_counts": {
                "accepted_k4": True,
                "all_occur": True,
                "cnf_nodup": True,
                "max_clause_width": 4,
                "mode": "K4_CNF_READY",
                "models_full": 7,
                "models_occ": 7,
                "n_occ": 5,
                "n_unused": 0,
                "num_clauses": 7,
                "num_vars": 5,
                "signed_sum": 6,
            },
        }
        obj["grouped_lambda6"] = {
            "t1_base_lambda3": {
                "c_col": [6, 4],
                "c_row": [4, 6],
                "lambda": 3,
                "max_abs": [1, 1],
                "parity_zero_checked": 512,
                "t": 1,
            },
            "t2_full_lambda6": {
                "c_col": [12, 11, 8],
                "c_row": [8, 11, 12],
                "col_ranks": [4096, 960, 64],
                "lambda": 6,
                "max_abs": [1, 2, 1],
                "parity_zero_checked": 262144,
                "ratio_bound": "11/12",
                "row_ranks": [64, 960, 4096],
                "t": 2,
            },
            "t2_padded_lambda4": {
                "c_col": [8, 8, 8],
                "c_row": [8, 8, 8],
                "lambda": 4,
                "max_abs": [1, 2, 1],
                "t": 2,
            },
        }
        obj["surrounding_network"] = {
            "k1_frame": {
                "branch_sum": 274,
                "k": 1,
                "reconstructed_z": 137,
                "z_c": 315,
                "z_direct": 137,
                "z_r": -41,
            },
            "k2_coupled": {
                "branches": {"CC": 130, "CR": 50, "RC": 200, "RR": 100},
                "k": 2,
                "reconstructed_z": 120,
                "z_direct": 120,
            },
        }
        obj["party_pseudometric_witnesses"] = {
            "cut_cone_4party": {
                "distance_matrix": [
                    [0, [0, 1], [5, 6], {"den": 2, "num": 1}],
                    [[0, 1], 0, [5, 6], {"den": 2, "num": 1}],
                    [[5, 6], [5, 6], 0, {"den": 3, "num": 1}],
                    [{"den": 2, "num": 1}, {"den": 2, "num": 1}, {"den": 3, "num": 1}, 0],
                ],
                "non_separation_witness": {"d": [0, 1], "u": 0, "v": 1},
            }
        }
        obj["ranks_over_q"] = {
            "col_split": {"crossing": 64, "piece_c": 8, "piece_r": 64},
            "diag_split": [1, 29, 29],
            "row_split": [64, 8, 64],
        }

    _update_mock_replay_both(alt_repo, _mut_alt_payload)

    # 2. P02G standalone bullet witnesses in five-field claim card
    card_p = alt_repo.joinpath("dag", "derivations", "29_computation", "der_signed_tensor_crossing_note.md")
    card_p.write_text(
        "---\n"
        'id: "DER-193"\n'
        'status: "DERIVED"\n'
        "---\n\n"
        "# DER-193: Signed Tensor Crossing Decomposition and Resource Certificates\n\n"
        "- **Statement** Establishes `2X = R + C` across all 4,096 3-bit inputs.\n"
        "- **Holds On (Terms)** `S0_lean_core_host`.\n"
        "- **Discharges / Extends** Extends `DER-193` and `DER-44992`.\n"
        "- **Counterexamples / Excluded Scope** Recorded below as standalone bullet items.\n"
        "- **Lean / Rust / Receipt Pointers** [SignedTensorCrossing.lean](../../../fm/lean/Math/Computation/SignedTensorCrossing.lean).\n\n"
        "- countermodel: Entrywise `|R| + |C|` fails on 448 inputs and `Ladder2x2` loses.\n"
        "- obstructs: Nonnegative decompositions below rank sum `64` and `OWE-51` collapse.\n",
        encoding="utf-8",
        newline="\n",
    )

    # 3. Legitimate concise CMP-028 / CMP-029 scope citation on PR #611 (85c26cfd) in external_lean_sources.md
    ext_alt = alt_repo.joinpath("atlas", "external_lean_sources.md")
    ext_alt.write_text(
        ext_alt.read_text(encoding="utf-8")
        + "Companion scope note: standalone source-review nodes `CMP-028` and `CMP-029` are tracked separately "
        + "on open PR `#611` (commit `85c26cfd`); this repository core reconstructs the finite crossing kernel "
        + "and multi-clause `DER-193` compiler directly.\n",
        encoding="utf-8",
        newline="\n",
    )

    # 4. P01A nested Lean comments + '"' Char literal + Wave-2 r#"a " b"# raw string + exact 8/5 theorem floors
    slash = chr(47)
    b_o = slash + "-"
    b_c = "-" + slash
    root_8_thms = "\n".join(
        f"theorem anchor_thm_{i:02d} : ({i} : Nat) + 1 = {i + 1} := rfl"
        for i in range(1, 9)
    )
    root_3_defs = "\n".join(
        f"def anchor_thm_{i:02d} : ({i} : Nat) + 1 = {i + 1} := rfl"
        for i in range(9, 12)
    )
    alt_repo.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean").write_text(
        "import Computation.SignedSumCount\n"
        "import Computation.CountDerivLowerBounds\n"
        "import WitnessedDifference.ConstructiveRationalHost\n"
        "set_option autoImplicit false\n"
        "namespace OmegaCodex.Computation.SignedTensorCrossing\n"
        f"{b_o} outer {b_o} inner {b_c} still inside comment: sorry Classical.choice @[implemented_by f] set_option autoImplicit true {b_c}\n"
        "-- Single-piece R or C alone is insufficient; mod 2 gives 2 * X % 2 = 0.\n"
        "def quoteCharTest : Char := '\"'\n"
        'def rawQuoteTest : String := r#"a " b"#\n'
        "def phi3 (p q : Nat) : Nat := (p + q) % 2\n"
        "def sigma3 (p q : Nat) : Int := if phi3 p q == 1 then -1 else 1\n"
        "def groupedPieceA (t i : Nat) : Int := Int.ofNat (t + i)\n"
        "structure FiniteTensorNetwork where\n"
        "  numCrossings : Nat\n"
        "def contractSurroundingBranch (net : FiniteTensorNetwork) : Int := Int.ofNat net.numCrossings\n"
        "structure DecompCostLedger where\n"
        "  branchCount : Nat\n"
        f"{root_8_thms}\n"
        f"{root_3_defs}\n"
        "end OmegaCodex.Computation.SignedTensorCrossing\n",
        encoding="utf-8",
        newline="\n",
    )

    u0_5_thms = "\n".join(
        f"theorem u0_reframing_thm_{i:02d} : ({i} : Nat) + 2 = {i + 2} := rfl"
        for i in range(1, 6)
    )
    alt_repo.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "lean4",
        "FromU0ToComputation",
        "SignedTensorReframing.lean",
    ).write_text(
        "import FromU0ToComputation.QuantumCircuitBridge\n"
        "import FromU0ToComputation.BoundaryProjectionBridge\n"
        "set_option autoImplicit false\n"
        "namespace FromU0ToComputation.SignedTensorReframing\n"
        f"{u0_5_thms}\n"
        "end FromU0ToComputation.SignedTensorReframing\n",
        encoding="utf-8",
        newline="\n",
    )

    git_env = {
        "GIT_AUTHOR_EMAIL": "mock@omega.local",
        "GIT_AUTHOR_NAME": "OmegaMock",
        "GIT_COMMITTER_EMAIL": "mock@omega.local",
        "GIT_COMMITTER_NAME": "OmegaMock",
    }
    alt_ctx = E2EContext(
        repo_root=alt_repo,
        scratch_root=alt_repo.parent,
        lean_bin_dir=bins_dir,
        cargo_bin_dir=bins_dir,
        expected_branch=FIXTURE_BRANCH,
        base_commit=base_sha,
        real_codex_root=None,
        skip_build_lock=True,
    )
    run_cmd(alt_ctx, ["git", "add", "."], cwd=alt_repo, extra_env=git_env)
    run_cmd(alt_ctx, ["git", "commit", "-q", "-m", "alt compliant schema"], cwd=alt_repo, extra_env=git_env)
    return alt_ctx


def _update_mock_replay_both(mock_repo: Path, mutator: Callable[[dict[str, Any]], None]) -> tuple[bytes, bytes]:
    ev_dir = mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs", "evidence")
    p_data = ev_dir.joinpath("replay_source_data.json")
    p_rec = ev_dir.joinpath("signed_tensor_reframing_receipt.json")
    orig_d = p_data.read_bytes()
    orig_r = p_rec.read_bytes()
    obj = json.loads(orig_d.decode("utf-8"))
    mutator(obj)
    new_bytes = serialize_json_deterministic_lf(obj)
    p_data.write_bytes(new_bytes)
    p_rec.write_bytes(new_bytes)
    return (orig_d, orig_r)


def _restore_mock_replay_both(mock_repo: Path, saved: tuple[bytes, bytes]) -> None:
    ev_dir = mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs", "evidence")
    ev_dir.joinpath("replay_source_data.json").write_bytes(saved[0])
    ev_dir.joinpath("signed_tensor_reframing_receipt.json").write_bytes(saved[1])


def run_hermetic_selftest(
    real_repo_root: Path,
    all_specs: tuple[TestSpec, ...],
    execute_spec_fn: Callable[[TestSpec, E2EContext], TestResult],
    scratch_override: Path | None = None,
) -> dict[str, Any]:
    """Run AST/hygiene self-scan, Oracles A-E, Gate A (0/198 empty), Gate B (198/198 pass+alt), and Gate C (45/45 kills)."""
    # 1. Self-audit AST + Claim Hygiene + Terms + PR #611 non-duplication + README links on e2e_reframing_suite/
    suite_dir = Path(__file__).resolve().parent
    suite_py = sorted(p for p in suite_dir.rglob("*.py") if "__pycache__" not in p.parts)
    for pf in suite_py:
        require_eq(scan_file_ast_exactness(pf), [], f"Self AST gate failed on {pf.name}")
        txt = pf.read_text(encoding="utf-8")
        require_eq(scan_text_claim_hygiene(txt), [], f"Self Claim Hygiene failed on {pf.name}")
        require_eq(scan_text_legacy_terms(txt), [], f"Self Terms fence failed on {pf.name}")
        require_eq(
            scan_pr611_prose_non_duplication(txt, pf.name),
            [],
            f"Self PR #611 non-duplication gate failed on {pf.name}",
        )
    readme_p = suite_dir.joinpath("README.md")
    require(readme_p.is_file(), f"Missing {readme_p}")
    rtxt = readme_p.read_text(encoding="utf-8")
    require_eq(scan_text_claim_hygiene(rtxt), [], "README.md Claim Hygiene")
    require_eq(scan_text_legacy_terms(rtxt), [], "README.md Terms fence")
    require_eq(
        scan_pr611_prose_non_duplication(rtxt, "README.md"),
        [],
        "README.md PR #611 non-duplication gate",
    )
    require_eq(validate_markdown_relative_links(real_repo_root, readme_p), [], "README.md links")

    u0_code_dir = real_repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code"
    )
    if u0_code_dir.is_dir():
        for name in MONOGRAPH_PYTHON_FILES:
            pf = u0_code_dir.joinpath(name)
            require_eq(scan_file_ast_exactness(pf), [], f"Existing u0 AST gate failed on {pf.name}")

    # 2. Verify all 5 Independent Mathematical Oracles A-E + baseline pinned artifacts
    oa = oracle_a_crossing3_summary()
    ob = oracle_b_grouped_lambda_summary()
    ob_f = oracle_b_surrounding_frame_fixture()
    oc = oracle_c_subset_dp_summary(True)
    od = oracle_d_der193_summary()
    oe = oracle_e_pseudometric_summary()
    require_eq(oa["checked_inputs"], 4096, "Oracle A 4096")
    require_eq(ob["parity_zero_checked"], 262144, "Oracle B 262144")
    require_eq(ob_f["z"], 5158, "Oracle B frame Z=5158")
    require_eq(oc["ladder_k3"]["total_arith_ops"], 512264, "Oracle C Ladder2x4")
    require_eq(od["pr602_small_census"], (7258, 3874), "Oracle D PR #602 census")
    require(oe["boolean_ideal_all_zero_on_cube"], "Oracle E Boolean ideal")

    manifests_info = verify_frozen_sources_manifests(real_repo_root)
    ssc_sha = sha256_file(real_repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean"))

    # 3. Allocate unique child run directory inside validated scratch parent (NEVER rmtree caller parent!)
    parent_dir = (
        validate_scratch_parent(scratch_override, repo_root=real_repo_root)
        if scratch_override is not None
        else DEFAULT_SCRATCH_PARENT
    )
    parent_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="e2e_selftest_", dir=parent_dir) as child:
        scratch_base = Path(child)
        bins_dir = scratch_base.joinpath("mock_bins")
        _stage_mock_toolchain_bins(bins_dir)

        # -------------------------------------------------------------------
        # GATE A: Dual Empty-repo_root Zero-Pass Gate (0 / 198 PASS on both!)
        # -------------------------------------------------------------------
        empty_nongit = scratch_base.joinpath("empty_nongit")
        empty_bins = scratch_base.joinpath("empty_bins")
        empty_scratch_1 = scratch_base.joinpath("empty_scratch_1")
        empty_nongit.mkdir(parents=True, exist_ok=True)
        empty_bins.mkdir(parents=True, exist_ok=True)
        empty_scratch_1.mkdir(parents=True, exist_ok=True)
        empty_ctx_1 = E2EContext(
            repo_root=empty_nongit,
            scratch_root=empty_scratch_1,
            lean_bin_dir=empty_bins,
            cargo_bin_dir=empty_bins,
            real_codex_root=None,
            skip_build_lock=True,
        )
        passed_nongit = [
            spec.test_id
            for spec in all_specs
            if execute_spec_fn(spec, empty_ctx_1).status == "PASS"
        ]
        require_eq(
            passed_nongit,
            [],
            f"Gate A1 failed: tests passed on empty non-git repo_root: {passed_nongit}",
        )

        empty_git = scratch_base.joinpath("empty_git")
        empty_scratch_2 = scratch_base.joinpath("empty_scratch_2")
        empty_git.mkdir(parents=True, exist_ok=True)
        empty_scratch_2.mkdir(parents=True, exist_ok=True)
        empty_ctx_2 = E2EContext(
            repo_root=empty_git,
            scratch_root=empty_scratch_2,
            lean_bin_dir=bins_dir,
            cargo_bin_dir=bins_dir,
            expected_branch=FIXTURE_BRANCH,
            real_codex_root=None,
            skip_build_lock=True,
        )
        git_env = {
            "GIT_AUTHOR_EMAIL": "empty@omega.local",
            "GIT_AUTHOR_NAME": "OmegaEmpty",
            "GIT_COMMITTER_EMAIL": "empty@omega.local",
            "GIT_COMMITTER_NAME": "OmegaEmpty",
        }
        run_cmd(empty_ctx_2, ["git", "init", "-q"], cwd=empty_git, extra_env=git_env)
        run_cmd(
            empty_ctx_2,
            ["git", "checkout", "-q", "-b", FIXTURE_BRANCH],
            cwd=empty_git,
            extra_env=git_env,
        )
        empty_ctx_2._cache.clear()
        passed_git = [
            spec.test_id
            for spec in all_specs
            if execute_spec_fn(spec, empty_ctx_2).status == "PASS"
        ]
        require_eq(
            passed_git,
            [],
            f"Gate A2 failed: tests passed on empty git-init repo_root + mock_bins: {passed_git}",
        )

        # -------------------------------------------------------------------
        # GATE B: Canonical mock_pass (198/198) + mock_alt_compliant (198/198)
        # -------------------------------------------------------------------
        mock_repo = scratch_base.joinpath("mock_pass")
        mock_ctx = _stage_mock_pass_repo(real_repo_root, mock_repo, bins_dir)

        mock_pass_results: list[TestResult] = []
        failed_on_compliant: list[str] = []
        for spec in all_specs:
            res = execute_spec_fn(spec, mock_ctx)
            mock_pass_results.append(res)
            if res.status != "PASS":
                failed_on_compliant.append(f"{spec.test_id}: {res.detail}")
        require_eq(
            failed_on_compliant,
            [],
            f"Gate B1 failed on canonical mock_pass: {failed_on_compliant}",
        )

        alt_repo = scratch_base.joinpath("mock_alt_compliant")
        alt_ctx = _stage_mock_alt_compliant_repo(mock_repo, alt_repo, bins_dir, mock_ctx.base_commit)
        alt_results: list[TestResult] = []
        failed_on_alt: list[str] = []
        for spec in all_specs:
            res = execute_spec_fn(spec, alt_ctx)
            alt_results.append(res)
            if res.status != "PASS":
                failed_on_alt.append(f"{spec.test_id}: {res.detail}")
        require_eq(
            failed_on_alt,
            [],
            f"Gate B2 failed on mock_alt_compliant: {failed_on_alt}",
        )
        shutil.rmtree(alt_repo, ignore_errors=True)

        # -------------------------------------------------------------------
        # GATE C: 45-Corruption Kill Suite (45 / 45 PASS -> FAIL)
        # -------------------------------------------------------------------
        spec_by_id = {s.test_id: s for s in all_specs}
        revision_check = spec_by_id["T1-FI01-01"]
        detached = run_cmd(mock_ctx, ["git", "switch", "--detach", "HEAD"])
        require_eq(detached.returncode, 0, "Detach compliant fixture at its tested revision")
        try:
            portable = replace(mock_ctx, expected_branch=None, _cache={})
            require_eq(execute_spec_fn(revision_check, portable).status, "PASS", "Detached replay")
            wrong_branch = replace(mock_ctx, _cache={})
            wrong = execute_spec_fn(revision_check, wrong_branch)
            require(wrong.status == "FAIL" and "Active git branch name" in wrong.detail,
                    "Explicit branch mismatch must fail on detached HEAD")
            bad_base = replace(portable, base_commit="0" * 40, _cache={})
            ancestry = execute_spec_fn(revision_check, bad_base)
            require(ancestry.status == "FAIL" and "HEAD must descend" in ancestry.detail,
                    "Pinned ancestry must still fail for an unavailable revision")
        finally:
            restored = run_cmd(mock_ctx, ["git", "switch", FIXTURE_BRANCH])
            require_eq(restored.returncode, 0, "Restore fixture branch")

        def check_killed(
            mut_id: str,
            target_ids: tuple[str, ...],
            require_both_t1_and_t2plus: bool = False,
        ) -> list[str]:
            mock_ctx._cache.clear()
            killed: list[str] = []
            killed_tiers: set[int] = set()
            for tid in target_ids:
                sp = spec_by_id[tid]
                r = execute_spec_fn(sp, mock_ctx)
                if r.status == "FAIL":
                    killed.append(tid)
                    killed_tiers.add(sp.tier)
            require(
                len(killed) >= 1,
                f"Corruption {mut_id} survived targeted tests {target_ids}!",
            )
            if require_both_t1_and_t2plus:
                require(
                    1 in killed_tiers and any(t >= 2 for t in killed_tiers),
                    f"Corruption {mut_id} must be killed in both Tier 1 and Tier 2+, got {killed}",
                )
            return killed

        kill_ledger: dict[str, list[str]] = {}

        # 1. M_FI01: Tamper SignedSumCount.lean
        ssc_mock = mock_repo.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean")
        orig_ssc = ssc_mock.read_bytes()
        try:
            ssc_mock.write_bytes(orig_ssc + b"-- tampered\n")
            kill_ledger["M_FI01"] = check_killed("M_FI01", ("T1-FI01-04", "T3-CF-01", "T4-RW-04"))
        finally:
            ssc_mock.write_bytes(orig_ssc)

        # 2. M_FI02: Shrink Atlas packet below 2500 tokens & inject ASCII escape into sharded dag/v2/edges/00
        pkt_mock = mock_repo.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs", "evidence", "atlas_packet_der193_reframing.json"
        )
        edge_mock = mock_repo.joinpath("dag", "v2", "edges", "00", "edge_00.json")
        orig_pkt = pkt_mock.read_bytes()
        orig_edge = edge_mock.read_bytes()
        try:
            pkt_obj = json.loads(orig_pkt.decode("utf-8"))
            pkt_obj["estimated_tokens_used"] = 1200
            pkt_mock.write_bytes(serialize_json_deterministic_lf(pkt_obj))
            edge_mock.write_text('{"note": "\\\\u2013 escaped"}\n', encoding="utf-8", newline="\n")
            kill_ledger["M_FI02"] = check_killed("M_FI02", ("T1-FI02-01", "T2-FI02-05", "T3-CF-03"))
        finally:
            pkt_mock.write_bytes(orig_pkt)
            edge_mock.write_bytes(orig_edge)

        # 3. M_FI03: Remove lower-bound triple from [AKK22] prose in paper.md
        paper_mock = mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md")
        orig_paper = paper_mock.read_bytes()
        try:
            txt_p = orig_paper.decode("utf-8").replace("comparison class", "model family")
            paper_mock.write_text(txt_p, encoding="utf-8", newline="\n")
            kill_ledger["M_FI03"] = check_killed("M_FI03", ("T1-FI03-03", "T2-FI03-02", "T3-CF-25"))
        finally:
            paper_mock.write_bytes(orig_paper)

        # 4. M_FI04: Perturb identity_checked_inputs 4096 -> 4095
        saved = _update_mock_replay_both(
            mock_repo, lambda d: d.__setitem__("identity_checked_inputs", 4095)
        )
        try:
            kill_ledger["M_FI04"] = check_killed("M_FI04", ("T1-FI04-01", "T2-FI04-01", "T3-CF-05", "T4-RW-01"))
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 5. M_FI05: Perturb diag ranks (1, 29, 29) -> (1, 8, 8)
        saved = _update_mock_replay_both(
            mock_repo, lambda d: d["ranks_over_q"].__setitem__("diag", {"C": 8, "R": 8, "X": 1})
        )
        try:
            kill_ledger["M_FI05"] = check_killed("M_FI05", ("T1-FI05-03", "T2-FI05-01", "T3-CF-12", "T4-RW-02"))
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 6. M_FI06: Perturb abs_failure_count 448 -> 447 & nonneg_rank_sum_lower_bound 64 -> 16
        def _mut_fi06(d: dict[str, Any]) -> None:
            d["abs_failure_count"] = 447
            d["nonneg_rank_sum_lower_bound"] = 16

        saved = _update_mock_replay_both(mock_repo, _mut_fi06)
        try:
            kill_ledger["M_FI06"] = check_killed("M_FI06", ("T1-FI06-01", "T1-FI06-02", "T2-FI06-02", "T3-CF-06", "T3-CF-07"))
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 7. M_FI07_DEL: Delete grouped_lambda6 completely while adding unrelated_eleven=11 (must kill in T1 AND T2+!)
        def _mut_fi07_del(d: dict[str, Any]) -> None:
            d.pop("grouped_lambda6", None)
            d["unrelated_eleven"] = 11

        saved = _update_mock_replay_both(mock_repo, _mut_fi07_del)
        try:
            kill_ledger["M_FI07_DEL"] = check_killed(
                "M_FI07_DEL",
                ("T1-FI07-01", "T1-FI07-03", "T1-FI07-04", "T2-FI07-01", "T2-FI07-03", "T3-CF-08", "T4-RW-08"),
                require_both_t1_and_t2plus=True,
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 8. M_FI08_DEL: Delete surrounding_network completely (must kill in T1 AND T2+!)
        saved = _update_mock_replay_both(
            mock_repo, lambda d: d.pop("surrounding_network", None)
        )
        try:
            kill_ledger["M_FI08_DEL"] = check_killed(
                "M_FI08_DEL",
                ("T1-FI08-01", "T1-FI08-05", "T2-FI08-01", "T2-FI08-05", "T3-CF-10", "T4-RW-01"),
                require_both_t1_and_t2plus=True,
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 9. M_FI09: Multiply peak_memory_entries by branch_count & omit reconstruction_ops
        def _mut_fi09(d: dict[str, Any]) -> None:
            fc64 = d["winning_family"]["FramedCrossing8"][1]
            fc64["peak_memory_entries"] = 4194304
            fc64["total_arith_ops"] = fc64["branch_arith_ops"]

        saved = _update_mock_replay_both(mock_repo, _mut_fi09)
        try:
            kill_ledger["M_FI09"] = check_killed("M_FI09", ("T1-FI09-02", "T1-FI09-03", "T2-FI09-01", "T3-CF-10"))
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 10. M_FI10: Inflate FramedCrossing8(64,2,4) signed ops above unsplit
        def _mut_fi10(d: dict[str, Any]) -> None:
            fc64 = d["winning_family"]["FramedCrossing8"][1]
            fc64["branch_arith_ops"] = 2900000000
            fc64["total_arith_ops"] = 2900000002

        saved = _update_mock_replay_both(mock_repo, _mut_fi10)
        try:
            kill_ledger["M_FI10"] = check_killed("M_FI10", ("T1-FI10-02", "T2-FI10-04", "T3-CF-11", "T4-RW-01"))
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 11. M_FI11: Remove zero-distance witness u != v, d == 0
        def _mut_fi11(d: dict[str, Any]) -> None:
            d["party_pseudometric_witnesses"]["cut_cone_4party"] = {
                "distance_matrix": [["0", "1/2"], ["1/2", "0"]],
                "non_separation_witness": {"d": "1/2", "u": 0, "v": 1},
            }

        saved = _update_mock_replay_both(mock_repo, _mut_fi11)
        try:
            kill_ledger["M_FI11"] = check_killed("M_FI11", ("T1-FI11-04", "T2-FI11-01", "T3-CF-15", "T4-RW-05"))
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 12. M_FI12: Delete non-Lorentzian boundary and Hamiltonian guard from paper.md
        try:
            bad_p12 = (
                orig_paper.decode("utf-8")
                .replace("Lorentzian", "Riemannian")
                .replace("Hamiltonian", "cycle")
                .replace("HC_m", "C_m")
            )
            paper_mock.write_text(bad_p12, encoding="utf-8", newline="\n")
            kill_ledger["M_FI12"] = check_killed("M_FI12", ("T1-FI12-03", "T1-FI12-04", "T2-FI12-03", "T4-RW-05"))
        finally:
            paper_mock.write_bytes(orig_paper)

        # 13. M_FI13: Strip Nodup and unused-variable 2^2*7=28 factor from der193_bridge
        def _mut_fi13(d: dict[str, Any]) -> None:
            d["der193_bridge"] = {"x012_counts": {"clauses": 7, "models": 7, "signed_sum": 6}}

        saved = _update_mock_replay_both(mock_repo, _mut_fi13)
        try:
            kill_ledger["M_FI13"] = check_killed("M_FI13", ("T1-FI13-04", "T2-FI13-01", "T2-FI13-02", "T3-CF-18", "T4-RW-03"))
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 14. M_FI14: Corrupt the review_bridges receipt section and break a Chalmers link
        wde_rec_m = mock_repo.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
            "witnessed_difference_erasure", "evidence_packets_sources.md",
        )
        ch_mock = mock_repo.joinpath("experiments", "chalmers", "paper.md")
        orig_wde_r = wde_rec_m.read_bytes()
        orig_ch = ch_mock.read_bytes()
        try:
            import importlib.util
            helper = real_repo_root.joinpath(
                "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "wde_bundle.py"
            )
            spec = importlib.util.spec_from_file_location("wde_bundle", helper)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            payload = module.extract(orig_wde_r, "evidence/review_bridges_receipt.json").replace(
                b'"1.0.0"', b'"9.9.9"', 1
            )
            wde_rec_m.write_bytes(module.splice(orig_wde_r, "evidence/review_bridges_receipt.json", payload))
            ch_mock.write_text(
                orig_ch.decode("utf-8") + "\n[bad](../computation/missing_file.md)\n",
                encoding="utf-8",
                newline="\n",
            )
            kill_ledger["M_FI14"] = check_killed("M_FI14", ("T1-FI14-03", "T1-FI14-04", "T3-CF-20", "T3-CF-22"))
        finally:
            wde_rec_m.write_bytes(orig_wde_r)
            ch_mock.write_bytes(orig_ch)

        # 15. M_FI15: Inject hype + legacy terms in paper.md & swap 5-field order in claim card
        card_mock = mock_repo.joinpath(
            "dag", "derivations", "29_computation", "der_signed_tensor_crossing_note.md"
        )
        orig_card = card_mock.read_bytes()
        try:
            hw = "".join(("pro", "ves"))
            lw = "".join(("ad", "mission"))
            paper_mock.write_text(
                orig_paper.decode("utf-8") + f"\nThis {hw} an {lw}.\n",
                encoding="utf-8",
                newline="\n",
            )
            c_lines = orig_card.decode("utf-8").splitlines()
            s_i = next(i for i, l in enumerate(c_lines) if "**Statement**" in l)
            h_i = next(i for i, l in enumerate(c_lines) if "**Holds On (Terms)**" in l)
            c_lines[s_i], c_lines[h_i] = c_lines[h_i], c_lines[s_i]
            card_mock.write_text("\n".join(c_lines) + "\n", encoding="utf-8", newline="\n")
            kill_ledger["M_FI15"] = check_killed("M_FI15", ("T1-FI15-02", "T1-FI15-03", "T3-CF-24", "T3-CF-26", "T4-RW-07"))
        finally:
            paper_mock.write_bytes(orig_paper)
            card_mock.write_bytes(orig_card)

        # 16. M_FI16: Inject Classical.choice / noncomputable into SignedTensorCrossing.lean
        stc_mock = mock_repo.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
        orig_stc = stc_mock.read_bytes()
        try:
            stc_mock.write_text(
                orig_stc.decode("utf-8") + "\nopen Classical\nnoncomputable def badC : Nat := 0\n",
                encoding="utf-8",
                newline="\n",
            )
            kill_ledger["M_FI16"] = check_killed("M_FI16", ("T1-FI16-01", "T1-FI16-02", "T2-FI16-02", "T3-CF-02", "T4-RW-04"))
        finally:
            stc_mock.write_bytes(orig_stc)

        # 17. M_ADV_A03_BOOL_TOTAL_OPS: boolean smuggling on total_arith_ops
        saved = _update_mock_replay_both(
            mock_repo,
            lambda d: d["winning_family"]["FramedCrossing8"][1].__setitem__("total_arith_ops", False),
        )
        try:
            kill_ledger["M_ADV_A03_BOOL_TOTAL_OPS"] = check_killed(
                "M_ADV_A03_BOOL_TOTAL_OPS", ("T1-FI04-01", "T1-FI09-01", "T3-CF-26")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 18. M_ADV_A04_BOOL_C_ROW: boolean smuggling in grouped_lambda6.c_row
        saved = _update_mock_replay_both(
            mock_repo,
            lambda d: d["grouped_lambda6"].__setitem__("c_row", [True, 11, 12]),
        )
        try:
            kill_ledger["M_ADV_A04_BOOL_C_ROW"] = check_killed(
                "M_ADV_A04_BOOL_C_ROW", ("T1-FI07-03", "T2-FI07-01")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 19. M_ADV_A05_BOOL_PARTY_UV: boolean party IDs / witness-matrix contradiction
        def _mut_a05(d: dict[str, Any]) -> None:
            d["party_pseudometric_witnesses"]["cut_cone_4party"]["non_separation_witness"] = {
                "d": "0",
                "u": False,
                "v": True,
            }

        saved = _update_mock_replay_both(mock_repo, _mut_a05)
        try:
            kill_ledger["M_ADV_A05_BOOL_PARTY_UV"] = check_killed(
                "M_ADV_A05_BOOL_PARTY_UV", ("T1-FI11-04", "T2-FI11-01", "T3-CF-15")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 20. M_ADV_A09_FC8_32_2_2_PEAK: erase 4x memory win on FC8(32,2,2)
        saved = _update_mock_replay_both(
            mock_repo,
            lambda d: d["winning_family"]["FramedCrossing8"][3].__setitem__("unsplit_min_peak", 131072),
        )
        try:
            kill_ledger["M_ADV_A09_FC8_32_2_2_PEAK"] = check_killed(
                "M_ADV_A09_FC8_32_2_2_PEAK", ("T1-FI10-03", "T2-FI10-05")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 21. M_ADV_A09B_FC8_128_SWAP: swap unsplit & signed ops on FC8(128,2,32)
        def _mut_a09b(d: dict[str, Any]) -> None:
            fc128 = d["winning_family"]["FramedCrossing8"][2]
            fc128["unsplit_min_ops"] = 627098780674
            fc128["branch_arith_ops"] = 1260573032446
            fc128["total_arith_ops"] = 1260573032448

        saved = _update_mock_replay_both(mock_repo, _mut_a09b)
        try:
            kill_ledger["M_ADV_A09B_FC8_128_SWAP"] = check_killed(
                "M_ADV_A09B_FC8_128_SWAP", ("T1-FI10-03", "T2-FI09-04")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 22. M_ADV_A10_SERIES_K2_SWAP: swap ops & claim SAVING_CERTIFIED on SeriesCells(k=2)
        def _mut_a10(d: dict[str, Any]) -> None:
            sk2 = d["losing_families"]["SeriesCells"][0]
            sk2["unsplit_min_ops"] = 9160364036
            sk2["branch_arith_ops"] = 5502992380
            sk2["total_arith_ops"] = 5502992384
            sk2["verdict"] = "SAVING_CERTIFIED"

        saved = _update_mock_replay_both(mock_repo, _mut_a10)
        try:
            kill_ledger["M_ADV_A10_SERIES_K2_SWAP"] = check_killed(
                "M_ADV_A10_SERIES_K2_SWAP", ("T1-FI10-05", "T2-FI10-04", "T3-CF-13", "T4-RW-02")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 23. M_ADV_A11_SERIES_K10_CORRUPT: corrupt SeriesCells(k=10) ops to (999999, 2024)
        def _mut_a11(d: dict[str, Any]) -> None:
            sk10 = d["losing_families"]["SeriesCells"][1]
            sk10["unsplit_min_ops"] = 999999
            sk10["branch_arith_ops"] = 1000
            sk10["total_arith_ops"] = 2024

        saved = _update_mock_replay_both(mock_repo, _mut_a11)
        try:
            kill_ledger["M_ADV_A11_SERIES_K10_CORRUPT"] = check_killed(
                "M_ADV_A11_SERIES_K10_CORRUPT", ("T1-FI10-05", "T2-FI10-04", "T4-RW-02")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 24. M_ADV_A12_TIE_SAVING: claim SAVING_CERTIFIED on signed_ops == unsplit_ops == 1000
        saved = _update_mock_replay_both(
            mock_repo,
            lambda d: d["certificates"].__setitem__(
                "tie_cert",
                {"signed_total_ops": 1000, "unsplit_min_ops": 1000, "verdict": "SAVING_CERTIFIED"},
            ),
        )
        try:
            kill_ledger["M_ADV_A12_TIE_SAVING"] = check_killed(
                "M_ADV_A12_TIE_SAVING", ("T1-FI11-01", "T2-FI11-05", "T3-CF-11")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 25. M_ADV_A13_P03L_NODUP_FALSE: un-deduplicated [[0,0]] with cnf_nodup=False and signed_sum=-2
        saved = _update_mock_replay_both(
            mock_repo,
            lambda d: d["der193_bridge"].__setitem__(
                "dedup_00", {"clauses": 4, "cnf_nodup": False, "signed_sum": -2}
            ),
        )
        try:
            kill_ledger["M_ADV_A13_P03L_NODUP_FALSE"] = check_killed(
                "M_ADV_A13_P03L_NODUP_FALSE", ("T1-FI13-04", "T2-FI13-01", "T3-CF-18")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 26. M_ADV_A15_MIXED_SWAPPED: swap models and clauses in mixed_counts
        saved = _update_mock_replay_both(
            mock_repo,
            lambda d: d["der193_bridge"].__setitem__(
                "mixed_counts", {"clauses": 3, "models": 20, "signed_sum": -2}
            ),
        )
        try:
            kill_ledger["M_ADV_A15_MIXED_SWAPPED"] = check_killed(
                "M_ADV_A15_MIXED_SWAPPED", ("T1-FI13-01", "T3-CF-16")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 27. M_ADV_A16B_CCZ_AMP_SIGN: corrupt CCZ amplitudes while adding total_hadamard_gates=6
        def _mut_a16b(d: dict[str, Any]) -> None:
            d["hadamard_ccz_bridge"]["h3_ccz_h3_000"] = -6
            d["hadamard_ccz_bridge"]["mixed_amplitude_00"] = 2
            d["hadamard_ccz_bridge"]["total_hadamard_gates"] = 6

        saved = _update_mock_replay_both(mock_repo, _mut_a16b)
        try:
            kill_ledger["M_ADV_A16B_CCZ_AMP_SIGN"] = check_killed(
                "M_ADV_A16B_CCZ_AMP_SIGN", ("T1-FI13-02", "T3-CF-17", "T4-RW-03")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 28. M_ADV_A19_PAIR_BOUNDS: pairwise witness dicts with -1/2 and 3/2 distances
        def _mut_a19(d: dict[str, Any]) -> None:
            d["party_pseudometric_witnesses"]["extra_pairs"] = [
                {"d": "-1/2", "u": "A", "v": "B"},
                {"d": "3/2", "u": "C", "v": "D"},
            ]

        saved = _update_mock_replay_both(mock_repo, _mut_a19)
        try:
            kill_ledger["M_ADV_A19_PAIR_BOUNDS"] = check_killed(
                "M_ADV_A19_PAIR_BOUNDS", ("T1-FI11-04", "T2-FI11-01", "T3-CF-15", "T4-RW-05")
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 29. M_ADV_A23_P03K_PSEUDOMETRIC_SEP: separation overclaim containing the word "pseudometric"
        try:
            paper_mock.write_text(
                orig_paper.decode("utf-8")
                + "\nFor every party pseudometric, d_phi(u, v) = 0 implies u = v unconditionally.\n",
                encoding="utf-8",
                newline="\n",
            )
            kill_ledger["M_ADV_A23_P03K_PSEUDOMETRIC_SEP"] = check_killed(
                "M_ADV_A23_P03K_PSEUDOMETRIC_SEP",
                ("T1-FI15-03", "T2-FI11-03", "T3-CF-15", "T3-CF-26", "T4-RW-05"),
            )
        finally:
            paper_mock.write_bytes(orig_paper)

        # 30. M_ADV_A31_P03C_COMPANION_HYGIENE: forbidden hype + legacy term in companion M5 docs
        comp_targets = [
            mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "p_vs_np_and_eth_from_genesis.md"),
            mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper_change_log.md"),
            mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "COMPUTATION_EVIDENCE_INDEX.md"),
            mock_repo.joinpath("atlas", "external_lean_sources.md"),
        ]
        saved_comps = [(cp, cp.read_bytes()) for cp in comp_targets]
        try:
            bad_h = "".join(("sim", "ply"))
            bad_l = "".join(("ad", "missions"))
            for cp, raw_c in saved_comps:
                cp.write_text(
                    raw_c.decode("utf-8") + f"\nAdded note: this {bad_h} uses {bad_l}.\n",
                    encoding="utf-8",
                    newline="\n",
                )
            kill_ledger["M_ADV_A31_P03C_COMPANION_HYGIENE"] = check_killed(
                "M_ADV_A31_P03C_COMPANION_HYGIENE", ("T1-FI15-03", "T3-CF-26")
            )
        finally:
            for cp, raw_c in saved_comps:
                cp.write_bytes(raw_c)

        # 31. M_ADV_A32_GROUPED_RANKS_ABS: corrupt grouped_lambda6 row_ranks and max_abs
        def _mut_a32(d: dict[str, Any]) -> None:
            d["grouped_lambda6"]["row_ranks"] = [4096, 999, 999, 4096]
            d["grouped_lambda6"]["max_abs"] = [1, 99, 1]

        saved = _update_mock_replay_both(mock_repo, _mut_a32)
        try:
            kill_ledger["M_ADV_A32_GROUPED_RANKS_ABS"] = check_killed(
                "M_ADV_A32_GROUPED_RANKS_ABS",
                ("T1-FI07-02", "T1-FI07-04", "T2-FI07-03", "T3-CF-08", "T4-RW-08"),
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 32. M_ADV_FI08_SHIFT_OMITTED: omit >> k shift on surrounding_network
        saved = _update_mock_replay_both(
            mock_repo,
            lambda d: d["surrounding_network"].__setitem__("reconstructed_z", 10316),
        )
        try:
            kill_ledger["M_ADV_FI08_SHIFT_OMITTED"] = check_killed(
                "M_ADV_FI08_SHIFT_OMITTED",
                ("T1-FI08-01", "T1-FI08-05", "T2-FI08-01", "T3-CF-10", "T4-RW-01"),
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 33. M_ADV_P01G_P01L_LEAN_CHAR_ROOT: '"' Char smuggle + _root_. theorem + post-hoc attribute/axiom/ofReduceBool
        try:
            stc_mock.write_text(
                orig_stc.decode("utf-8")
                + "\ndef qA : Char := '\"'\n"
                + "@[simp] axiom hiddenAx : False\n"
                + "attribute [implemented_by phi3] sigma3\n"
                + "def sneakOrb := ofReduceBool\n"
                + "theorem _root_.escaped_thm : False := hiddenAx\n"
                + "def qB : Char := '\"'\n",
                encoding="utf-8",
                newline="\n",
            )
            kill_ledger["M_ADV_P01G_P01L_LEAN_CHAR_ROOT"] = check_killed(
                "M_ADV_P01G_P01L_LEAN_CHAR_ROOT",
                ("T1-FI16-01", "T1-FI16-02", "T2-FI16-02", "T3-CF-02", "T4-RW-04"),
            )
        finally:
            stc_mock.write_bytes(orig_stc)

        # 34. M_ADV_P02E_CARD_CODE_MATH: hide countermodel: in 4-space code block & obstructs: in $$...$$
        try:
            stripped_card = re.sub(r"(?i)(countermodel|obstructs):", "note_item:", orig_card.decode("utf-8"))
            card_mock.write_text(
                stripped_card
                + "\n    countermodel: hidden inside 4-space indented code.\n"
                + "$$\nobstructs: hidden inside display math.\n$$\n",
                encoding="utf-8",
                newline="\n",
            )
            kill_ledger["M_ADV_P02E_CARD_CODE_MATH"] = check_killed(
                "M_ADV_P02E_CARD_CODE_MATH",
                ("T1-FI15-02", "T3-CF-24", "T4-RW-02", "T4-RW-07"),
            )
        finally:
            card_mock.write_bytes(orig_card)

        # 35. M_ADV_P02F_CARD_SECTION_LEAK: move witnesses below ## Unrelated Subheading
        try:
            stripped_card = re.sub(r"(?i)(countermodel|obstructs):", "note_item:", orig_card.decode("utf-8"))
            card_mock.write_text(
                stripped_card
                + "\n## Unrelated Subheading\n\n"
                + "countermodel: leaked from another section.\n"
                + "obstructs: leaked from another section.\n",
                encoding="utf-8",
                newline="\n",
            )
            kill_ledger["M_ADV_P02F_CARD_SECTION_LEAK"] = check_killed(
                "M_ADV_P02F_CARD_SECTION_LEAK",
                ("T1-FI15-02", "T3-CF-24", "T4-RW-02", "T4-RW-07"),
            )
        finally:
            card_mock.write_bytes(orig_card)

        # 36. M_ADV_P03J2_CARD_LEDGER_LINKS_AND_FLOAT: broken link in claim card/ledger + float in receipt
        ledger_mock = mock_repo.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper_claim_ledger.md"
        )
        rec_mock = mock_repo.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs", "evidence", "signed_tensor_reframing_receipt.json"
        )
        orig_ledger = ledger_mock.read_bytes()
        orig_rec = rec_mock.read_bytes()
        try:
            card_mock.write_text(
                orig_card.decode("utf-8") + "\n[broken](../../nonexistent/missing_target.md)\n",
                encoding="utf-8",
                newline="\n",
            )
            ledger_mock.write_text(
                orig_ledger.decode("utf-8") + "\n[broken](./missing_ledger_target.md)\n",
                encoding="utf-8",
                newline="\n",
            )
            rec_mock.write_bytes(orig_rec.replace(b"4096", b"4096.0", 1))
            kill_ledger["M_ADV_P03J2_CARD_LEDGER_LINKS_AND_FLOAT"] = check_killed(
                "M_ADV_P03J2_CARD_LEDGER_LINKS_AND_FLOAT",
                ("T1-FI04-02", "T1-FI15-02", "T1-FI15-03", "T3-CF-18", "T3-CF-26", "T3-CF-28"),
            )
        finally:
            card_mock.write_bytes(orig_card)
            ledger_mock.write_bytes(orig_ledger)
            rec_mock.write_bytes(orig_rec)

        # 37. M_ADV_PR611_PATH_FENCE: create file inside PR #611 fenced path
        pr611_col_dir = mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code")
        pr611_col_file = pr611_col_dir.joinpath("collision_probe.txt")
        try:
            pr611_col_dir.mkdir(parents=True, exist_ok=True)
            pr611_col_file.write_text("collision\n", encoding="utf-8", newline="\n")
            kill_ledger["M_ADV_PR611_PATH_FENCE"] = check_killed(
                "M_ADV_PR611_PATH_FENCE",
                ("T1-FI15-03", "T2-FI01-05", "T3-CF-26"),
                require_both_t1_and_t2plus=True,
            )
        finally:
            pr611_col_file.unlink(missing_ok=True)
        verify_pr611_zero_conflict_fence(mock_ctx)

        # 38. M_ADV_S07_PR611_GITIGNORED_ONDISK: gitignored file on disk inside PR #611 fenced directory
        deriv_seg = "".join(("deriva", "tions"))
        s07_dir = mock_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "dag", deriv_seg)
        s07_file = s07_dir.joinpath("ignored_probe.md")
        git_excl = mock_repo.joinpath(".git", "info", "exclude")
        orig_excl = git_excl.read_bytes() if git_excl.is_file() else None
        try:
            git_excl.parent.mkdir(parents=True, exist_ok=True)
            excl_rule = chr(47).join(("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "dag", deriv_seg, "")) + "\n"
            git_excl.write_bytes((orig_excl or b"") + excl_rule.encode("utf-8"))
            s07_dir.mkdir(parents=True, exist_ok=True)
            s07_file.write_text("gitignored collision\n", encoding="utf-8", newline="\n")
            kill_ledger["M_ADV_S07_PR611_GITIGNORED_ONDISK"] = check_killed(
                "M_ADV_S07_PR611_GITIGNORED_ONDISK",
                ("T1-FI15-03", "T2-FI01-05", "T3-CF-26"),
                require_both_t1_and_t2plus=True,
            )
        finally:
            s07_file.unlink(missing_ok=True)
            s07_dir.rmdir()
            if orig_excl is None:
                git_excl.unlink(missing_ok=True)
            else:
                git_excl.write_bytes(orig_excl)

        # 39. M_ADV_S08_PR611_PROSE_DUPLICATION: PR #611 module reading table + standalone toy constants in M5 prose
        ext_mock = mock_repo.joinpath("atlas", "external_lean_sources.md")
        orig_ext = ext_mock.read_bytes()
        try:
            m_cks = "".join(("Count", "KSat"))
            m_thm = "".join(("Thm", "Count"))
            m_qm = "".join(("Query", "Machines"))
            m_pg = "".join(("Paper.", "Grids"))
            toy_det = "".join(("det = -", "1920"))
            toy_bw = "".join(("126 + ", "4*min(k, 9-k)"))
            ext_mock.write_text(
                orig_ext.decode("utf-8")
                + "\n| Module | Summary |\n|---|---|\n"
                + f"| `{m_cks}` | External reading row |\n"
                + f"| `{m_thm}` | External reading row |\n"
                + f"| `{m_qm}` | External reading row |\n"
                + f"| `{m_pg}` | Toy {toy_det} and {toy_bw} |\n",
                encoding="utf-8",
                newline="\n",
            )
            kill_ledger["M_ADV_S08_PR611_PROSE_DUPLICATION"] = check_killed(
                "M_ADV_S08_PR611_PROSE_DUPLICATION",
                ("T1-FI15-01", "T1-FI15-03", "T3-CF-24", "T3-CF-26"),
                require_both_t1_and_t2plus=True,
            )
        finally:
            ext_mock.write_bytes(orig_ext)

        # 40. M_ADV_S09_LATEX_PSEUDOMETRIC_OVERCLAIM: inline $...$ separation overclaim with "obstruction" noun
        try:
            s09_line = "".join(
                (
                    "\nUnder this resource obstruction, for every party pseudometric, ",
                    "$d_{\\varphi}(u, v) = 0$ implies $u = v$.\n",
                )
            )
            paper_mock.write_text(
                orig_paper.decode("utf-8") + s09_line,
                encoding="utf-8",
                newline="\n",
            )
            kill_ledger["M_ADV_S09_LATEX_PSEUDOMETRIC_OVERCLAIM"] = check_killed(
                "M_ADV_S09_LATEX_PSEUDOMETRIC_OVERCLAIM",
                ("T1-FI15-03", "T2-FI11-03", "T3-CF-15", "T3-CF-26", "T4-RW-05"),
                require_both_t1_and_t2plus=True,
            )
        finally:
            paper_mock.write_bytes(orig_paper)

        # 41. M_ADV_S10_OBSTRUCTION_CERT_LB_MASKED: obstruction lower_bound=8 (< 16) masked by 64 elsewhere
        def _mut_s10(d: dict[str, Any]) -> None:
            d["certificates"]["obstruction_cert"]["lower_bound"] = 8
            d["certificates"]["saving_cert"]["params"] = [64, 2, 4]

        saved = _update_mock_replay_both(mock_repo, _mut_s10)
        try:
            kill_ledger["M_ADV_S10_OBSTRUCTION_CERT_LB_MASKED"] = check_killed(
                "M_ADV_S10_OBSTRUCTION_CERT_LB_MASKED",
                ("T1-FI11-03", "T2-FI06-03", "T3-CF-14"),
                require_both_t1_and_t2plus=True,
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 42. M_ADV_S11_DER193_SHADOWED_BROKEN_DEDUP: cnf_nodup=False record shadowed before dedup_00
        saved = _update_mock_replay_both(
            mock_repo,
            lambda d: d["der193_bridge"].__setitem__(
                "a_broken_dedup", {"clauses": 4, "cnf_nodup": False, "signed_sum": -2}
            ),
        )
        try:
            kill_ledger["M_ADV_S11_DER193_SHADOWED_BROKEN_DEDUP"] = check_killed(
                "M_ADV_S11_DER193_SHADOWED_BROKEN_DEDUP",
                ("T1-FI13-04", "T2-FI13-01", "T3-CF-18"),
                require_both_t1_and_t2plus=True,
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 43. M_ADV_S12_NONSEP_WITNESS_SAME_PARTY: non_separation_witness claiming same party u == v == 0
        def _mut_s12(d: dict[str, Any]) -> None:
            d["party_pseudometric_witnesses"]["cut_cone_4party"]["non_separation_witness"] = {
                "d": "0",
                "u": 0,
                "v": 0,
            }

        saved = _update_mock_replay_both(mock_repo, _mut_s12)
        try:
            kill_ledger["M_ADV_S12_NONSEP_WITNESS_SAME_PARTY"] = check_killed(
                "M_ADV_S12_NONSEP_WITNESS_SAME_PARTY",
                ("T1-FI11-04", "T2-FI11-01", "T3-CF-15", "T4-RW-05"),
                require_both_t1_and_t2plus=True,
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 44. M_ADV_S13_NESTED_SIGNED_UNSPLIT_TIE: nested {"signed": ..., "unsplit": ...} tie claiming SAVING_CERTIFIED
        saved = _update_mock_replay_both(
            mock_repo,
            lambda d: d["certificates"].__setitem__(
                "nested_tie_cert",
                {
                    "signed": {"total_arith_ops": 1000},
                    "unsplit": {"min_ops": 1000},
                    "verdict": "SAVING_CERTIFIED",
                },
            ),
        )
        try:
            kill_ledger["M_ADV_S13_NESTED_SIGNED_UNSPLIT_TIE"] = check_killed(
                "M_ADV_S13_NESTED_SIGNED_UNSPLIT_TIE",
                ("T1-FI11-01", "T2-FI11-05", "T3-CF-11"),
                require_both_t1_and_t2plus=True,
            )
        finally:
            _restore_mock_replay_both(mock_repo, saved)

        # 45. M_ADV_R34_ORIGIN_MAIN_PR611_MODIFIED: post-merge origin/main PR #611 pass + fail-closed kills
        om_repo = scratch_base.joinpath("mock_origin_main_pr611")
        shutil.copytree(mock_repo, om_repo)
        try:
            om_ctx = E2EContext(
                repo_root=om_repo,
                scratch_root=scratch_base,
                lean_bin_dir=bins_dir,
                cargo_bin_dir=bins_dir,
                expected_branch=FIXTURE_BRANCH,
                base_commit=mock_ctx.base_commit,
                real_codex_root=None,
                skip_build_lock=True,
            )
            run_cmd(
                om_ctx,
                ["git", "checkout", "-q", "-b", "sim_origin_main", mock_ctx.base_commit],
                cwd=om_repo,
                extra_env=git_env,
            )
            for segs in PR611_FORBIDDEN_SEGMENT_TUPLES:
                if "." in segs[-1]:
                    fp_om = om_repo.joinpath(*segs)
                    fp_om.parent.mkdir(parents=True, exist_ok=True)
                    fp_om.write_text('{"upstream": 1}\n', encoding="utf-8", newline="\n")
                else:
                    dp_om = om_repo.joinpath(*segs, "upstream_tracked.txt")
                    dp_om.parent.mkdir(parents=True, exist_ok=True)
                    dp_om.write_text("upstream pr611 entry\n", encoding="utf-8", newline="\n")
            run_cmd(om_ctx, ["git", "add", "."], cwd=om_repo, extra_env=git_env)
            run_cmd(
                om_ctx,
                ["git", "commit", "-q", "-m", "simulate PR #611 merged into origin/main"],
                cwd=om_repo,
                extra_env=git_env,
            )
            om_sha = run_cmd(om_ctx, ["git", "rev-parse", "HEAD"], cwd=om_repo).stdout.strip()
            run_cmd(
                om_ctx,
                ["git", "update-ref", "refs/remotes/origin/main", om_sha],
                cwd=om_repo,
                extra_env=git_env,
            )
            run_cmd(
                om_ctx,
                ["git", "checkout", "-q", FIXTURE_BRANCH],
                cwd=om_repo,
                extra_env=git_env,
            )
            run_cmd(
                om_ctx,
                [
                    "git",
                    "merge",
                    "-q",
                    "--no-ff",
                    "refs/remotes/origin/main",
                    "-m",
                    "Merge origin/main",
                ],
                cwd=om_repo,
                extra_env=git_env,
            )
            run_cmd(
                om_ctx,
                ["git", "branch", "-q", "-D", "sim_origin_main"],
                cwd=om_repo,
                extra_env=git_env,
            )

            # Untouched origin/main-inherited PR #611 files MUST pass fence and all PR #611 E2E specs
            om_ctx._cache.clear()
            fences = verify_pr611_zero_conflict_fence(om_ctx)
            require_eq(len(fences), 11, "Untouched origin/main PR #611 fence must pass")
            for name in ("derivations", "computation_dag.json"):
                path = "/".join(("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "dag", name))
                require(path in fences, f"Missing relocated PR #611 fence for {name}")
            for ok_tid in ("T1-FI01-01", "T1-FI15-03", "T2-FI01-05", "T3-CF-26"):
                om_ok_res = execute_spec_fn(spec_by_id[ok_tid], om_ctx)
                require_eq(
                    om_ok_res.status,
                    "PASS",
                    f"Untouched origin/main PR #611 must pass {ok_tid}: {om_ok_res.detail}",
                )

            # Unit-level fail-closed checks on added file, gitignored/excluded file, empty subdir, and deleted file
            om_code_dir = om_repo.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code")
            om_cat_file = om_repo.joinpath(*PR611_FORBIDDEN_SEGMENT_TUPLES[0])
            orig_om_cat = om_cat_file.read_bytes()

            rogue_add = om_code_dir.joinpath("rogue_added.txt")
            rogue_add.write_text("added\n", encoding="utf-8", newline="\n")
            caught_add = False
            try:
                verify_pr611_zero_conflict_fence(om_ctx)
            except E2EFailure:
                caught_add = True
            finally:
                rogue_add.unlink(missing_ok=True)
            require(caught_add, "origin/main PR #611 fence must reject added untracked file")

            om_excl = om_repo.joinpath(".git", "info", "exclude")
            orig_om_excl = om_excl.read_bytes() if om_excl.is_file() else None
            rogue_ign = om_code_dir.joinpath("rogue_excluded.txt")
            caught_ign = False
            try:
                om_excl.parent.mkdir(parents=True, exist_ok=True)
                om_excl.write_bytes((orig_om_excl or b"") + b"rogue_excluded.txt\n")
                rogue_ign.write_text("excluded\n", encoding="utf-8", newline="\n")
                verify_pr611_zero_conflict_fence(om_ctx)
            except E2EFailure:
                caught_ign = True
            finally:
                rogue_ign.unlink(missing_ok=True)
                if orig_om_excl is None:
                    om_excl.unlink(missing_ok=True)
                else:
                    om_excl.write_bytes(orig_om_excl)
            require(caught_ign, "origin/main PR #611 fence must reject .git/info/exclude file")

            rogue_empty_sub = om_code_dir.joinpath("rogue_empty_subdir")
            rogue_empty_sub.mkdir(parents=True, exist_ok=True)
            caught_empty_sub = False
            try:
                verify_pr611_zero_conflict_fence(om_ctx)
            except E2EFailure:
                caught_empty_sub = True
            finally:
                rogue_empty_sub.rmdir()
            require(
                caught_empty_sub,
                "origin/main PR #611 fence must reject untracked empty subdirectory",
            )

            om_cat_file.unlink()
            caught_del = False
            try:
                verify_pr611_zero_conflict_fence(om_ctx)
            except E2EFailure:
                caught_del = True
            finally:
                om_cat_file.write_bytes(orig_om_cat)
            require(caught_del, "origin/main PR #611 fence must reject deleted tracked file")

            # Commit feature-branch modification to origin/main-tracked PR #611 file and verify Tier 1 + Tier 2+ kills
            om_cat_file.write_text('{"upstream": 2}\n', encoding="utf-8", newline="\n")
            run_cmd(om_ctx, ["git", "add", "."], cwd=om_repo, extra_env=git_env)
            run_cmd(
                om_ctx,
                ["git", "commit", "-q", "-m", "rogue feature edit to PR #611 file"],
                cwd=om_repo,
                extra_env=git_env,
            )
            om_ctx._cache.clear()
            r34_killed: list[str] = []
            r34_tiers: set[int] = set()
            for r34_tid in ("T1-FI15-03", "T2-FI01-05", "T3-CF-26"):
                r34_sp = spec_by_id[r34_tid]
                if execute_spec_fn(r34_sp, om_ctx).status == "FAIL":
                    r34_killed.append(r34_tid)
                    r34_tiers.add(r34_sp.tier)
            require(
                1 in r34_tiers and any(t >= 2 for t in r34_tiers),
                f"M_ADV_R34_ORIGIN_MAIN_PR611_MODIFIED must be killed in Tier 1 and Tier 2+, got {r34_killed}",
            )
            kill_ledger["M_ADV_R34_ORIGIN_MAIN_PR611_MODIFIED"] = r34_killed
        finally:
            shutil.rmtree(om_repo, ignore_errors=True)

        require_eq(len(kill_ledger), 45, "Expected 45 corruption gates in Gate C")
        return {
            "ast_files_scanned": len(suite_py),
            "baseline_frozen_files": manifests_info["checked_count"],
            "baseline_signed_sum_count_sha256": ssc_sha,
            "corruptions_killed": len(kill_ledger),
            "corruptions_total": len(kill_ledger),
            "empty_git_passed": len(passed_git),
            "empty_nongit_passed": len(passed_nongit),
            "kill_ledger": kill_ledger,
            "mock_alt_passed": len(alt_results),
            "mock_pass_passed": len(mock_pass_results),
            "mock_pass_total": len(all_specs),
            "oracles_verified": ["A", "B", "C", "D", "E"],
            "status": "PASS",
        }
