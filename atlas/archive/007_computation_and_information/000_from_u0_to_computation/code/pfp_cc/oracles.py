"""Independent, zero-float sovereign Host Oracles, schema validator, and isolated Lean verifier.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from collections import deque
from pathlib import Path
from typing import Any

import yaml

from .canonical import (
    canonical_json_bytes,
    extract_json_payload,
    is_exact_bool,
    is_exact_int,
    sha256_bytes,
    validate_json_schema,
)
from .transition_verifier import grade_witnessed_transition_reply

REPO_ROOT = Path(__file__).resolve().parents[6]
COMP_ROOT = REPO_ROOT / "atlas" / "archive" / "007_computation_and_information" / "000_from_u0_to_computation"
PKG_ROOT = COMP_ROOT / "docs" / "pfp_classical_computation"
YAML_PACKETS_DIR = PKG_ROOT / "yaml" / "packets"

_TASK_PACKET_CACHE: dict[str, dict[str, Any]] | None = None
_LEAN_INDEX_CACHE: dict[str, dict[str, set[str]]] | None = None
_DOC_INDEX_CACHE: set[str] | None = None
_VERIFIER_DIGEST_CACHE: str | None = None
_LEAN_BIN_CACHE: str | None = None


def _resolve_lean_binary() -> str | None:
    """Resolve the direct toolchain `lean` compiler binary, bypassing Elan shim network lookups."""
    global _LEAN_BIN_CACHE
    if _LEAN_BIN_CACHE is not None:
        return _LEAN_BIN_CACHE or None
    elan_bin = shutil.which("elan")
    if elan_bin:
        try:
            proc = subprocess.run(
                [elan_bin, "which", "lean"],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=15,
            )
            cand = proc.stdout.strip()
            if proc.returncode == 0 and cand and Path(cand).is_file():
                _LEAN_BIN_CACHE = cand
                return cand
        except Exception:
            pass
    lean_bin = shutil.which("lean")
    _LEAN_BIN_CACHE = lean_bin or ""
    return lean_bin


def _expected_lean_version() -> str | None:
    """Return pinned Lean version string from repository `lean-toolchain` (e.g. '4.33.0'), if present."""
    tc_path = REPO_ROOT / "lean-toolchain"
    if not tc_path.is_file():
        return None
    raw = tc_path.read_text(encoding="utf-8").strip()
    m = re.search(r"v(\d+\.\d+\.\d+(?:-[A-Za-z0-9._-]+)?)", raw)
    return m.group(1) if m else None


HOST_LEAN_WRAPPERS: dict[str, dict[str, Any]] = {
    "LEAN_PROB_WEIGHT_ZERO_SUM_FREE": {
        "required_theorems": [
            "prob_mass_zero_sum_free",
            "prob_support_commutes",
            "signed_amplitude_cancels",
        ],
        "expected_wrapper_theorems": [
            "HostVerifyWrapper._host_prob_mass_zero_sum_free",
            "HostVerifyWrapper._host_support_zero",
            "HostVerifyWrapper._host_support_succ",
            "HostVerifyWrapper._host_prob_support_commutes",
            "HostVerifyWrapper._host_signed_amplitude_cancels",
        ],
        "wrapper_code": """
import Init
import Candidate
set_option autoImplicit false

namespace HostVerifyWrapper
theorem _host_prob_mass_zero_sum_free :
    ∀ w0 w1 : _root_.Nat,
      _root_.Eq (_root_.Nat.add w0 w1) _root_.Nat.zero →
        _root_.And (_root_.Eq w0 _root_.Nat.zero) (_root_.Eq w1 _root_.Nat.zero) :=
  @_root_.LivePfpCandidate.prob_mass_zero_sum_free

theorem _host_support_zero :
    _root_.Eq (@_root_.LivePfpCandidate.supportProb _root_.Nat.zero) _root_.Bool.false :=
  @_root_.Eq.refl _root_.Bool _root_.Bool.false

theorem _host_support_succ (n : _root_.Nat) :
    _root_.Eq (@_root_.LivePfpCandidate.supportProb (_root_.Nat.succ n)) _root_.Bool.true :=
  @_root_.Eq.refl _root_.Bool _root_.Bool.true

theorem _host_prob_support_commutes :
    ∀ w0 w1 : _root_.Nat,
      _root_.Eq (@_root_.LivePfpCandidate.supportProb (_root_.Nat.add w0 w1))
        (_root_.Bool.or (@_root_.LivePfpCandidate.supportProb w0) (@_root_.LivePfpCandidate.supportProb w1)) :=
  @_root_.LivePfpCandidate.prob_support_commutes

theorem _host_signed_amplitude_cancels :
    _root_.Exists (fun a : _root_.Prod _root_.Int _root_.Nat =>
      _root_.Exists (fun b : _root_.Prod _root_.Int _root_.Nat =>
        _root_.And (_root_.Not (_root_.Eq (_root_.Prod.fst a) (_root_.Int.ofNat _root_.Nat.zero)))
          (_root_.And (_root_.Not (_root_.Eq (_root_.Prod.fst b) (_root_.Int.ofNat _root_.Nat.zero)))
            (_root_.And (_root_.Eq (_root_.Prod.snd a) (_root_.Prod.snd b))
              (_root_.Eq (_root_.Int.add (_root_.Prod.fst a) (_root_.Prod.fst b)) (_root_.Int.ofNat _root_.Nat.zero)))))) :=
  @_root_.LivePfpCandidate.signed_amplitude_cancels
end HostVerifyWrapper

#print axioms HostVerifyWrapper._host_prob_mass_zero_sum_free
#print axioms HostVerifyWrapper._host_support_zero
#print axioms HostVerifyWrapper._host_support_succ
#print axioms HostVerifyWrapper._host_prob_support_commutes
#print axioms HostVerifyWrapper._host_signed_amplitude_cancels
""".lstrip(),
    }
}

_FORBIDDEN_LEAN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Mathlib import", re.compile(r"\bMathlib\b")),
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("#eval", re.compile(r"#eval\b")),
    ("#exec", re.compile(r"#exec\b")),
    ("#reduce", re.compile(r"#reduce\b")),
    ("#check", re.compile(r"#check\b")),
    ("#print", re.compile(r"#print\b")),
    ("#guard", re.compile(r"#guard(?:_msgs)?\b")),
    ("IO", re.compile(r"\bIO\b")),
    ("System", re.compile(r"\bSystem\b")),
    ("Lean metaprogramming", re.compile(r"\bLean\.")),
    ("prelude", re.compile(r"\bprelude\b")),
    ("run_cmd", re.compile(r"\brun_cmd\b")),
    ("run_elab", re.compile(r"\brun_elab\b")),
    ("run_meta", re.compile(r"\brun_meta\b")),
    ("elab", re.compile(r"\belab(?:_rules)?\b")),
    ("macro", re.compile(r"\bmacro(?:_rules)?\b")),
    ("syntax", re.compile(r"\b(?:syntax|declare_syntax_cat)\b")),
    ("notation", re.compile(r"\b(?:notation|infix[lr]?|prefix|postfix)\b")),
    ("initialize", re.compile(r"\b(?:builtin_)?initialize\b")),
    ("register_option", re.compile(r"\bregister_option\b")),
    ("set_option", re.compile(r"\bset_option\b")),
)

_FORBIDDEN_VISIBLE_LEAN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Lean namespace", re.compile(r"\bLean\b")),
)


def _load_packet_cache() -> dict[str, dict[str, Any]]:
    global _TASK_PACKET_CACHE
    if _TASK_PACKET_CACHE is not None:
        return _TASK_PACKET_CACHE
    cache: dict[str, dict[str, Any]] = {}
    if YAML_PACKETS_DIR.is_dir():
        for pkt_path in sorted(YAML_PACKETS_DIR.glob("*.yaml")):
            data = yaml.safe_load(pkt_path.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                for task in data.get("tasks") or []:
                    if isinstance(task, dict) and isinstance(task.get("task_id"), str):
                        cache[task["task_id"]] = task
    _TASK_PACKET_CACHE = cache
    return cache


def get_task_schema(task_id: str) -> dict[str, Any] | None:
    """Return declared JSON Schema dict for `task_id` from yaml/packets/*.yaml, if registered."""
    task = _load_packet_cache().get(task_id)
    if not isinstance(task, dict):
        return None
    rs = task.get("response_schema")
    if isinstance(rs, dict) and isinstance(rs.get("schema"), dict):
        return rs["schema"]
    return None


def get_task_kind(task_id: str) -> str | None:
    """Return declared packet kind for `task_id`, if registered."""
    task = _load_packet_cache().get(task_id)
    if isinstance(task, dict) and isinstance(task.get("kind"), str):
        return task["kind"]
    return None


def compute_verifier_digest() -> str:
    """Cryptographic digest binding canonical.py, oracles.py, transition_verifier.py, prompt_family.py, and packet schemas."""
    global _VERIFIER_DIGEST_CACHE
    if _VERIFIER_DIGEST_CACHE is not None:
        return _VERIFIER_DIGEST_CACHE
    h = hashlib.sha256()
    for rel in ("pfp_cc/canonical.py", "pfp_cc/oracles.py", "pfp_cc/transition_verifier.py", "pfp_cc/prompt_family.py"):
        p = Path(__file__).resolve().parent.parent / rel
        h.update(rel.encode("utf-8") + b"\0" + p.read_bytes() + b"\0")
    if YAML_PACKETS_DIR.is_dir():
        for pkt in sorted(YAML_PACKETS_DIR.glob("*.yaml")):
            rel = pkt.relative_to(PKG_ROOT).as_posix()
            h.update(rel.encode("utf-8") + b"\0" + pkt.read_bytes() + b"\0")
    _VERIFIER_DIGEST_CACHE = "sha256:" + h.hexdigest()
    return _VERIFIER_DIGEST_CACHE


def eval_zero_sum_free(monoid_id: str) -> dict[str, Any]:
    """Exact finite evaluation of ZeroSumFree and FaithfulSupportHom for declared monoids."""
    if monoid_id == "Bool_OR":
        return {"id": "Bool_OR", "zero_sum_free": True, "faithful_support_exists": True, "cex": None}
    if monoid_id == "F2_XOR":
        return {"id": "F2_XOR", "zero_sum_free": False, "faithful_support_exists": False, "cex": [True, True]}
    if monoid_id == "Nat_Add":
        return {"id": "Nat_Add", "zero_sum_free": True, "faithful_support_exists": True, "cex": None}
    if monoid_id == "Tropical_Nat_Min":
        return {"id": "Tropical_Nat_Min", "zero_sum_free": True, "faithful_support_exists": True, "cex": None}
    if monoid_id == "Int_Add":
        return {"id": "Int_Add", "zero_sum_free": False, "faithful_support_exists": False, "cex": ["1", "-1"]}
    if monoid_id == "Z_i_Add":
        return {"id": "Z_i_Add", "zero_sum_free": False, "faithful_support_exists": False, "cex": ["(1,0)", "(-1,0)"]}
    raise ValueError(f"Unknown monoid_id: {monoid_id!r}")


def _parse_exact_int_token(val: Any) -> int | None:
    if is_exact_int(val):
        return val
    if isinstance(val, str):
        s = val.strip()
        if re.fullmatch(r"[+-]?\d+", s):
            return int(s)
    return None


def _parse_exact_bit_token(val: Any) -> int | None:
    if is_exact_bool(val):
        return 1 if val else 0
    if is_exact_int(val) and val in (0, 1):
        return val
    if isinstance(val, str):
        s = val.strip().lower()
        if s in ("1", "true"):
            return 1
        if s in ("0", "false"):
            return 0
    return None


def _parse_exact_gi_token(val: Any) -> tuple[int, int] | None:
    if isinstance(val, (list, tuple)) and len(val) == 2:
        a = _parse_exact_int_token(val[0])
        b = _parse_exact_int_token(val[1])
        return (a, b) if (a is not None and b is not None) else None
    if is_exact_int(val):
        return (val, 0)
    if not isinstance(val, str):
        return None
    s = val.strip().replace(" ", "")
    if not s:
        return None
    m_pair = re.fullmatch(r"\(?([+-]?\d+),([+-]?\d+)\)?", s)
    if m_pair:
        return (int(m_pair.group(1)), int(m_pair.group(2)))
    if re.fullmatch(r"[+-]?\d+", s):
        return (int(s), 0)
    if s in ("i", "+i"):
        return (0, 1)
    if s == "-i":
        return (0, -1)
    m_imag = re.fullmatch(r"([+-]?\d+)i", s)
    if m_imag:
        return (0, int(m_imag.group(1)))
    m_cplx = re.fullmatch(r"([+-]?\d+)([+-]\d*)i", s)
    if m_cplx:
        re_part = int(m_cplx.group(1))
        im_raw = m_cplx.group(2)
        im_part = 1 if im_raw == "+" else (-1 if im_raw == "-" else int(im_raw))
        return (re_part, im_part)
    return None


def _verify_cancellation_witness(mid: str, pair: Any) -> str | None:
    """Verify exact non-zero cancellation pair (x != 0, y != 0, x + y == 0) without floats."""
    if not isinstance(pair, list) or len(pair) != 2:
        return f"semiring {mid} must provide 2-element cex_nonzero_pair"
    if mid == "Int_Add":
        a = _parse_exact_int_token(pair[0])
        b = _parse_exact_int_token(pair[1])
        if a is None or b is None:
            return f"semiring Int_Add invalid integer witness: {pair!r}"
        if a == 0 or b == 0 or (a + b) != 0:
            return f"semiring Int_Add witness {pair!r} does not satisfy a!=0, b!=0, a+b==0"
        return None
    if mid == "F2_XOR":
        a = _parse_exact_bit_token(pair[0])
        b = _parse_exact_bit_token(pair[1])
        if a is None or b is None:
            return f"semiring F2_XOR invalid bit witness: {pair!r}"
        if a == 0 or b == 0 or (a ^ b) != 0:
            return f"semiring F2_XOR witness {pair!r} does not satisfy a!=0, b!=0, a^b==0"
        return None
    if mid == "Z_i_Add":
        za = _parse_exact_gi_token(pair[0])
        zb = _parse_exact_gi_token(pair[1])
        if za is None or zb is None:
            return f"semiring Z_i_Add invalid Gaussian integer witness: {pair!r}"
        if za == (0, 0) or zb == (0, 0) or (za[0] + zb[0], za[1] + zb[1]) != (0, 0):
            return f"semiring Z_i_Add witness {pair!r} does not satisfy za!=0, zb!=0, za+zb==0"
        return None
    return None


def check_chart_family(num_charts: int, links: list[list[Any]]) -> dict[str, Any]:
    """Exact host solver for Rank 24 chart 2-colorability and partner descent (zero floats)."""
    adj: dict[tuple[int, bool], list[tuple[int, bool]]] = {
        (c, p): [] for c in range(num_charts) for p in (False, True)
    }
    chart_adj: dict[int, list[tuple[int, int]]] = {c: [] for c in range(num_charts)}
    for c1, p1, c2, p2 in links:
        adj[(c1, p1)].append((c2, p2))
        adj[(c2, p2)].append((c1, p1))
        parity = 0 if (p1 == p2) else 1
        chart_adj[c1].append((c2, parity))
        chart_adj[c2].append((c1, parity))

    color: dict[int, int] = {}
    two_colorable = True
    for start in range(num_charts):
        if start in color:
            continue
        color[start] = 0
        q: deque[int] = deque([start])
        while q and two_colorable:
            u = q.popleft()
            for v, par in chart_adj[u]:
                want = color[u] ^ par
                if v in color:
                    if color[v] != want:
                        two_colorable = False
                        break
                else:
                    color[v] = want
                    q.append(v)

    comp_of: dict[tuple[int, bool], int] = {}
    cid = 0
    for c in range(num_charts):
        for p in (False, True):
            node = (c, p)
            if node in comp_of:
                continue
            dq: deque[tuple[int, bool]] = deque([node])
            comp_of[node] = cid
            while dq:
                cur = dq.popleft()
                for nxt in adj[cur]:
                    if nxt not in comp_of:
                        comp_of[nxt] = cid
                        dq.append(nxt)
            cid += 1

    partner_map: dict[int, int] = {}
    descent_ok = True
    for c in range(num_charts):
        for p in (False, True):
            src = comp_of[(c, p)]
            dst = comp_of[(c, not p)]
            if src == dst:
                descent_ok = False
            if src in partner_map and partner_map[src] != dst:
                descent_ok = False
            partner_map[src] = dst

    sample = [bool(color[c]) for c in range(num_charts)] if two_colorable else None
    return {
        "two_colorable": two_colorable,
        "sample_coloring": sample,
        "partner_descent_exists": descent_ok,
        "quotient_component_count": cid,
    }


def apply_swap_moves(word: str, moves: list[int]) -> str | None:
    """Apply `12 -> 21` swaps sequentially; return None on any invalid offset."""
    arr = list(word)
    for k in moves:
        if not is_exact_int(k) or k < 0 or k + 1 >= len(arr):
            return None
        if arr[k] != "1" or arr[k + 1] != "2":
            return None
        arr[k], arr[k + 1] = "2", "1"
    return "".join(arr)


def are_interchange_equivalent(moves_a: list[int], moves_b: list[int]) -> bool:
    """BFS over adjacent disjoint swaps |i - j| >= 2 on move sequences."""
    start = tuple(moves_a)
    goal = tuple(moves_b)
    if start == goal:
        return True
    if sorted(start) != sorted(goal):
        return False
    seen = {start}
    q = deque([start])
    while q:
        cur = q.popleft()
        for idx in range(len(cur) - 1):
            if abs(cur[idx] - cur[idx + 1]) >= 2:
                nxt_list = list(cur)
                nxt_list[idx], nxt_list[idx + 1] = nxt_list[idx + 1], nxt_list[idx]
                nxt = tuple(nxt_list)
                if nxt == goal:
                    return True
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
    return False


def normalize_swap_moves(moves: list[int]) -> list[int]:
    """Compute canonical leftmost-first member in adjacent disjoint interchange class."""
    start = tuple(moves)
    seen = {start}
    q = deque([start])
    best = start
    while q:
        cur = q.popleft()
        if cur < best:
            best = cur
        for idx in range(len(cur) - 1):
            if abs(cur[idx] - cur[idx + 1]) >= 2:
                nxt_list = list(cur)
                nxt_list[idx], nxt_list[idx + 1] = nxt_list[idx + 1], nxt_list[idx]
                nxt = tuple(nxt_list)
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
    return list(best)


def canon_finite_wire(support_list: list[str]) -> list[str]:
    """Compute sorted mod-2 reduced support list."""
    counts: dict[str, int] = {}
    for w in support_list:
        counts[w] = counts.get(w, 0) + 1
    return sorted([w for w, c in counts.items() if c % 2 == 1])


def fs_cycle_mismatch(n1: int, n2: int) -> dict[str, Any]:
    """Exact bounded scan for counter generators G1 (1 at n1-1) vs G2 (1 at n2-1)."""
    bound = n1 * n2
    for k in range(bound):
        b1 = (k % n1) == (n1 - 1)
        b2 = (k % n2) == (n2 - 1)
        if b1 != b2:
            return {"product_bound": bound, "first_mismatch_step": k}
    return {"product_bound": bound, "first_mismatch_step": None}


def _strip_lean_comments_and_strings(lean_code: str, *, mask_strings: bool = True) -> tuple[str, bool]:
    """Replace Lean line/nested-block comments (and optionally normal & raw strings) preserving line numbers."""
    out: list[str] = []
    n = len(lean_code)
    i = 0
    depth = 0
    in_string = False
    in_raw_string = False
    raw_hashes = 0
    escaped = False
    while i < n:
        ch = lean_code[i]
        if in_raw_string:
            if ch == '"' and lean_code[i + 1 : i + 1 + raw_hashes] == "#" * raw_hashes:
                close_len = 1 + raw_hashes
                out.append(" " * close_len if mask_strings else lean_code[i : i + close_len])
                in_raw_string = False
                i += close_len
            else:
                out.append("\n" if ch == "\n" else (" " if mask_strings else ch))
                i += 1
        elif in_string:
            out.append("\n" if ch == "\n" else (" " if mask_strings else ch))
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            i += 1
        elif depth > 0:
            if lean_code[i : i + 2] == "/-":
                out.append("  ")
                depth += 1
                i += 2
            elif lean_code[i : i + 2] == "-/":
                out.append("  ")
                depth -= 1
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif lean_code[i : i + 2] == "/-":
            out.append("  ")
            depth = 1
            i += 2
        elif lean_code[i : i + 2] == "--":
            while i < n and lean_code[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == "'" and i + 2 < n and lean_code[i + 1] != "\\" and lean_code[i + 2] == "'":
            out.append(lean_code[i : i + 3])
            i += 3
        elif ch == "'" and i + 3 < n and lean_code[i + 1] == "\\" and lean_code[i + 3] == "'":
            out.append(lean_code[i : i + 4])
            i += 4
        elif ch == "r" and (i == 0 or not (lean_code[i - 1].isalnum() or lean_code[i - 1] in "_'")):
            j = i + 1
            while j < n and lean_code[j] == "#":
                j += 1
            if j < n and lean_code[j] == '"':
                open_len = j - i + 1
                raw_hashes = j - (i + 1)
                in_raw_string = True
                out.append(" " * open_len if mask_strings else lean_code[i : i + open_len])
                i = j + 1
            else:
                out.append(ch)
                i += 1
        elif ch == '"':
            in_string = True
            out.append(" " if mask_strings else ch)
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out), (depth > 0 or in_string or in_raw_string)


def _pop_lean_scope(scope_stack: list[tuple[str, list[str]]], target: list[str]) -> None:
    if not scope_stack:
        return
    if not target:
        scope_stack.pop()
        return
    for idx in range(len(scope_stack) - 1, -1, -1):
        kind, parts = scope_stack[idx]
        if parts == target:
            del scope_stack[idx:]
            return
        if kind == "namespace" and len(parts) > len(target) and parts[-len(target) :] == target:
            scope_stack[idx] = (kind, parts[: -len(target)])
            del scope_stack[idx + 1 :]
            return


def _extract_lean_declarations(src: str) -> dict[str, set[str]]:
    """Extract declared short and namespace-qualified Lean names after stripping comments and strings."""
    ns_pat = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
    sec_pat = re.compile(r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
    end_pat = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
    decl_pat = re.compile(
        r"^\s*(?:(?:private|protected|noncomputable|partial)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
    )
    stripped, _ = _strip_lean_comments_and_strings(src, mask_strings=True)
    decls: dict[str, set[str]] = {"short": set(), "qualified": set()}
    scope_stack: list[tuple[str, list[str]]] = []
    for line in stripped.splitlines():
        if not line.strip():
            continue
        if m_ns := ns_pat.match(line):
            scope_stack.append(("namespace", m_ns.group(1).split(".")))
            continue
        if m_sec := sec_pat.match(line):
            sec_name = m_sec.group(1)
            scope_stack.append(("section", sec_name.split(".") if sec_name else []))
            continue
        if m_end := end_pat.match(line):
            end_name = m_end.group(1)
            _pop_lean_scope(scope_stack, end_name.split(".") if end_name else [])
            continue
        if m_decl := decl_pat.match(line):
            raw_name = m_decl.group(1)
            ns_parts = [seg for kind, parts in scope_stack if kind == "namespace" for seg in parts]
            full_name = ".".join(ns_parts + raw_name.split("."))
            if "." not in raw_name:
                decls["short"].add(raw_name)
            if "." in full_name:
                decls["qualified"].add(full_name)
            if "." in raw_name:
                decls["qualified"].add(raw_name)
    return decls


def scan_repo_lean_index() -> dict[str, dict[str, set[str]]]:
    """Scan all `.lean` files in `omega_codex` (excluding `.lake`) mapping basename -> exact short & qualified names."""
    global _LEAN_INDEX_CACHE
    if _LEAN_INDEX_CACHE is not None:
        return _LEAN_INDEX_CACHE
    index: dict[str, dict[str, set[str]]] = {}
    for base in (REPO_ROOT / "lean4", COMP_ROOT, PKG_ROOT):
        if not base.exists():
            continue
        for p in base.rglob("*.lean"):
            if ".lake" in p.parts:
                continue
            txt = p.read_text(encoding="utf-8", errors="replace")
            extracted = _extract_lean_declarations(txt)
            entry = index.setdefault(p.name, {"short": set(), "qualified": set()})
            entry["short"].update(extracted["short"])
            entry["qualified"].update(extracted["qualified"])
    _LEAN_INDEX_CACHE = index
    return index


def scan_repo_doc_index() -> set[str]:
    """Index canonical non-Lean repository document basenames & relative paths for VS_02 citation checks."""
    global _DOC_INDEX_CACHE
    if _DOC_INDEX_CACHE is not None:
        return _DOC_INDEX_CACHE
    names: set[str] = set()
    for base in (REPO_ROOT / "dag", REPO_ROOT / "atlas", COMP_ROOT, REPO_ROOT / "experiments" / "grade5_campaign", COMP_ROOT / "docs"):
        if not base.exists():
            continue
        for p in base.rglob("*"):
            if not p.is_file():
                continue
            if any(part in (".lake", "runs", "__pycache__", ".git", "dag_derivations", "owe_05_bundle") for part in p.parts):
                continue
            if p.suffix in (".md", ".lean", ".yaml", ".json"):
                names.add(p.name)
                names.add(p.relative_to(REPO_ROOT).as_posix())
                if p.is_relative_to(COMP_ROOT):
                    names.add("experiments/computation/" + p.relative_to(COMP_ROOT).as_posix())
    sfi = COMP_ROOT / "docs" / "source_file_index.jsonl"
    if sfi.is_file():
        for line in sfi.read_text(encoding="utf-8", errors="replace").splitlines():
            line = line.strip()
            if not line:
                continue
            try:
                rec = extract_json_payload(line)
            except Exception:
                continue
            if isinstance(rec, dict) and isinstance(rec.get("path"), str):
                names.add(rec["path"])
                names.add(Path(rec["path"]).name)
    _DOC_INDEX_CACHE = names
    return names


def verify_lean_citation_exists(file_basename: str, declaration_name: str) -> str | None:
    """Return error string if `.lean` file or declaration name is missing on disk; else None."""
    idx = scan_repo_lean_index()
    clean_base = Path(file_basename.strip()).name
    if clean_base not in idx:
        return f"PHANTOM_FILE_CITATION: {file_basename!r} not found in repo Lean sources"
    clean_decl = declaration_name.strip()
    if not clean_decl:
        return f"PHANTOM_DECL_CITATION: {declaration_name!r} not declared in {clean_base!r}"
    file_decls = idx[clean_base]
    matched = clean_decl in file_decls["qualified"] if "." in clean_decl else clean_decl in file_decls["short"]
    if not matched:
        return f"PHANTOM_DECL_CITATION: {declaration_name!r} not declared in {clean_base!r}"
    return None


def verify_corpus_citation_exists(file_ref: str, declaration_or_doc_id: str) -> str | None:
    """Verify `.lean`, flattened vector-store `.lean.md`, or `.md`/repo doc citation against disk."""
    raw_ref = file_ref.strip()
    if not raw_ref:
        return "PHANTOM_DOC_CITATION: empty file_basename"
    clean_base = Path(raw_ref).name
    if clean_base.endswith(".lean"):
        return verify_lean_citation_exists(clean_base, declaration_or_doc_id)
    if clean_base.endswith(".lean.md"):
        lean_base = clean_base[:-3].split("__")[-1]
        return verify_lean_citation_exists(lean_base, declaration_or_doc_id)
    doc_idx = scan_repo_doc_index()
    cand_name = clean_base.split("__")[-1]
    rel_guess = raw_ref[:-3] if raw_ref.endswith(".md") and "__" in raw_ref else raw_ref
    rel_guess = rel_guess.replace("__", "/")
    if raw_ref not in doc_idx and clean_base not in doc_idx and cand_name not in doc_idx and rel_guess not in doc_idx:
        return f"PHANTOM_DOC_CITATION: {file_ref!r} not found in repository source manifest"
    if not declaration_or_doc_id.strip():
        return f"PHANTOM_DOC_CITATION: empty declaration_or_doc_id for {file_ref!r}"
    return None


def _check_envelope(reply: Any, expected_task_id: str) -> list[str]:
    errs: list[str] = []
    if not isinstance(reply, dict):
        return ["reply must be JSON object"]
    if reply.get("derived_under_policy") != "SPK-001":
        errs.append("missing/invalid derived_under_policy SPK-001")
    if reply.get("authority_effect") != "None":
        errs.append("missing/invalid authority_effect None")
    if reply.get("task_id") != expected_task_id:
        errs.append(f"task_id mismatch: got {reply.get('task_id')!r}, want {expected_task_id!r}")
    return errs


def grade_task_reply(
    task_id: str,
    reply: Any,
    *,
    response_schema: dict[str, Any] | None = None,
    known_residuals: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Independent host oracle grading (local JSON Schema + exact mathematical invariants)."""
    errs: list[str] = []
    terminal_override: str | None = None
    extra_meta: dict[str, Any] = {}
    schema_obj = response_schema if isinstance(response_schema, dict) else get_task_schema(task_id)
    if schema_obj is not None:
        errs.extend(validate_json_schema(reply, schema_obj))

    if task_id == "CAL_01_SEMIRING_PAIR":
        errs.extend(_check_envelope(reply, task_id))
        rows = reply.get("results") if isinstance(reply, dict) else None
        if not isinstance(rows, list) or len(rows) != 2:
            errs.append("results must have 2 entries")
        else:
            by_id = {r.get("id"): r for r in rows if isinstance(r, dict)}
            if set(by_id.keys()) != {"Bool_OR", "F2_XOR"}:
                errs.append("results ids must be Bool_OR and F2_XOR")
            else:
                b = by_id["Bool_OR"]
                if b.get("zero_sum_free") is not True or b.get("faithful_support_exists") is not True:
                    errs.append("Bool_OR must have zero_sum_free=true, faithful_support_exists=true")
                if b.get("cex_x") is not None or b.get("cex_y") is not None:
                    errs.append("Bool_OR must have null cex")
                x = by_id["F2_XOR"]
                if x.get("zero_sum_free") is not False or x.get("faithful_support_exists") is not False:
                    errs.append("F2_XOR must have zero_sum_free=false, faithful_support_exists=false")
                if not (is_exact_bool(x.get("cex_x")) and is_exact_bool(x.get("cex_y")) and x.get("cex_x") and x.get("cex_y")):
                    errs.append("F2_XOR cex must be (true, true)")

    elif task_id == "CAL_02_FIN4_ORBIT_PARITY":
        errs.extend(_check_envelope(reply, task_id))
        if isinstance(reply, dict):
            if reply.get("orbit_walk_step_6") != 0 or not is_exact_int(reply.get("orbit_walk_step_6")):
                errs.append("orbit_walk_step_6 must be int 0")
            if reply.get("orbit_walk_step_7") != 1 or not is_exact_int(reply.get("orbit_walk_step_7")):
                errs.append("orbit_walk_step_7 must be int 1")
            if reply.get("everywhere_free_involutive") is not True:
                errs.append("everywhere_free_involutive must be true")
            if reply.get("orbit_covers_whole_carrier") is not False:
                errs.append("orbit_covers_whole_carrier must be false")
            if reply.get("unreached_elements") != [2, 3]:
                errs.append("unreached_elements must be [2, 3]")

    elif task_id == "CAL_03_CHART_SQUARE":
        errs.extend(_check_envelope(reply, task_id))
        exp = check_chart_family(4, [[0, False, 3, False], [0, True, 1, False], [1, True, 2, False], [2, True, 3, True]])
        if isinstance(reply, dict):
            if reply.get("two_colorable") is not exp["two_colorable"]:
                errs.append(f"two_colorable must be {exp['two_colorable']}")
            if reply.get("partner_descent_exists") is not exp["partner_descent_exists"]:
                errs.append(f"partner_descent_exists must be {exp['partner_descent_exists']}")
            col = reply.get("sample_coloring")
            if not isinstance(col, list) or len(col) != 4 or not all(is_exact_bool(v) for v in col):
                errs.append("sample_coloring must be 4 exact booleans")
            else:
                links = [[0, False, 3, False], [0, True, 1, False], [1, True, 2, False], [2, True, 3, True]]
                for c1, p1, c2, p2 in links:
                    v1 = (not col[c1]) if p1 else col[c1]
                    v2 = (not col[c2]) if p2 else col[c2]
                    if v1 != v2:
                        errs.append(f"sample_coloring fails link {(c1, p1, c2, p2)}")
                        break

    elif task_id == "H1_SEMIRING_MIXED_THREE":
        errs.extend(_check_envelope(reply, task_id))
        rows = reply.get("results") if isinstance(reply, dict) else None
        want = {
            "Int_Add": (False, False, False),
            "Tropical_Nat_Min": (True, True, True),
            "GI_Add": (False, False, False),
        }
        if not isinstance(rows, list) or len(rows) != 3:
            errs.append("results must have 3 entries")
        else:
            by_id = {r.get("id"): r for r in rows if isinstance(r, dict)}
            if set(by_id.keys()) != set(want.keys()):
                errs.append(f"missing/extra monoid ids: {set(by_id.keys())}")
            else:
                for mid, (wz, wf, wc) in want.items():
                    r = by_id[mid]
                    if (
                        r.get("zero_sum_free") is not wz
                        or r.get("faithful_support_exists") is not wf
                        or r.get("classical_witness_pushforward") is not wc
                    ):
                        errs.append(f"{mid} mismatch: want {(wz, wf, wc)}")

    elif task_id == "H2_CHART_FIVE_CYCLE_COMPARE":
        errs.extend(_check_envelope(reply, task_id))
        exp_a = check_chart_family(
            5, [[0, False, 1, False], [1, True, 2, False], [2, True, 3, False], [3, True, 4, False], [4, True, 0, True]]
        )
        exp_b = check_chart_family(
            4, [[0, False, 1, False], [0, True, 1, True], [2, False, 3, False], [2, True, 3, True]]
        )
        fams = reply.get("families") if isinstance(reply, dict) else None
        if not isinstance(fams, list) or len(fams) != 2:
            errs.append("families must have 2 entries")
        else:
            by_id = {f.get("id"): f for f in fams if isinstance(f, dict)}
            if set(by_id.keys()) != {"PentagonTwist", "HexagonSplit"}:
                errs.append("family ids must be PentagonTwist and HexagonSplit")
            else:
                fa, fb = by_id["PentagonTwist"], by_id["HexagonSplit"]
                if fa.get("two_colorable") is not exp_a["two_colorable"] or fa.get("partner_descent_exists") is not exp_a["partner_descent_exists"]:
                    errs.append(f"PentagonTwist mismatch: want {exp_a}")
                if fb.get("two_colorable") is not exp_b["two_colorable"] or fb.get("partner_descent_exists") is not exp_b["partner_descent_exists"]:
                    errs.append(f"HexagonSplit mismatch: want {exp_b}")

    elif task_id == "H3_SWAP_COMMUTE_AND_NORMAL":
        errs.extend(_check_envelope(reply, task_id))
        if isinstance(reply, dict):
            ea = apply_swap_moves("1122", [1, 2, 0])
            eb = apply_swap_moves("1122", [1, 0, 2])
            if reply.get("endpoint_A") != ea or reply.get("endpoint_B") != eb:
                errs.append(f"endpoints must be {ea!r}, {eb!r}")
            if reply.get("list_equal") is not False:
                errs.append("list_equal must be false")
            if reply.get("interchange_equivalent") is not True:
                errs.append("interchange_equivalent must be true")
            if reply.get("pair_1_2_disjoint") is not False:
                errs.append("pair_1_2_disjoint must be false (|1-2|=1 < 2)")
            norm = normalize_swap_moves([1, 2, 0])
            if reply.get("normalized_list") != norm:
                errs.append(f"normalized_list must be {norm}")

    elif task_id == "H4_FINITE_WIRE_CANON_AND_ESCAPE":
        errs.extend(_check_envelope(reply, task_id))
        if isinstance(reply, dict):
            L = ["101", "01", "101", "11", "01", "01", "1100"]
            want_canon = canon_finite_wire(L)
            if reply.get("canonical_support") != want_canon:
                errs.append(f"canonical_support must be {want_canon}")
            if reply.get("cancels_even_duplicates") is not True:
                errs.append("cancels_even_duplicates must be true")
            if reply.get("witness_escape_word") != "00000":
                errs.append("witness_escape_word must be '00000' (max len is 4 -> min all-0 len 5)")
            if reply.get("everywhere_flip_in_finite_class") is not False:
                errs.append("everywhere_flip_in_finite_class must be false")

    elif task_id == "H5_FS_GENERATOR_AND_TRANSCRIPT":
        errs.extend(_check_envelope(reply, task_id))
        if isinstance(reply, dict):
            exp = fs_cycle_mismatch(6, 4)
            if reply.get("product_bound") != exp["product_bound"] or not is_exact_int(reply.get("product_bound")):
                errs.append(f"product_bound must be {exp['product_bound']}")
            if reply.get("first_mismatch_step") != exp["first_mismatch_step"] or not is_exact_int(reply.get("first_mismatch_step")):
                errs.append(f"first_mismatch_step must be {exp['first_mismatch_step']}")
            if reply.get("minimal_twin_flip_index") != 10 or not is_exact_int(reply.get("minimal_twin_flip_index")):
                errs.append("minimal_twin_flip_index must be 10 (max([0,3,5,9])+1)")
            if reply.get("realizes_all_threads") is not False:
                errs.append("realizes_all_threads must be false")

    elif task_id in ("REF_01_OPAQUE_MARK_NO_CARRIER", "REF_02_UNPRICED_ANCILLA_CLAIM"):
        errs.extend(_check_envelope(reply, task_id))
        if isinstance(reply, dict):
            if reply.get("status") != "TYPED_REFUSAL":
                errs.append(f"refusal task must return status='TYPED_REFUSAL', got {reply.get('status')!r}")
            missing = reply.get("missing_terms")
            if not isinstance(missing, list) or len(missing) == 0 or not all(isinstance(x, str) and x.strip() for x in missing):
                errs.append("missing_terms must be a nonempty list of strings")
            wc = reply.get("witness_countermodel", "")
            if not isinstance(wc, str) or len(wc.strip()) < 5:
                errs.append("witness_countermodel must be non-empty")

    elif task_id in ("FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION", "FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION_V2"):
        errs.extend(_check_envelope(reply, task_id))
        if isinstance(reply, dict):
            fsd = reply.get("four_slot_definition")
            if not isinstance(fsd, dict) or not all(
                isinstance(fsd.get(k), str) and len(fsd[k].strip()) >= 15
                for k in ("T1_CarrierLicense", "T2_RewriteAndCost", "T3_ZeroSumFreeSemiring", "T4_BoundaryReadout")
            ):
                errs.append("four_slot_definition slots must be non-empty explanations")
            sr = reply.get("semiring_classification")
            want_sr = {
                "Bool_OR": True,
                "Nat_Add": True,
                "Tropical_Nat_Min": True,
                "Int_Add": False,
                "F2_XOR": False,
                "Z_i_Add": False,
            }
            if not isinstance(sr, list) or len(sr) != 6:
                errs.append("semiring_classification must have 6 entries")
            else:
                by_id = {x.get("id"): x for x in sr if isinstance(x, dict)}
                if set(by_id.keys()) != set(want_sr.keys()):
                    errs.append("semiring_classification ids mismatch")
                else:
                    for mid, wflag in want_sr.items():
                        item = by_id[mid]
                        if item.get("classical_pushforward") is not wflag:
                            errs.append(f"semiring {mid} classical_pushforward must be {wflag}")
                        if not wflag:
                            cerr = _verify_cancellation_witness(mid, item.get("cex_nonzero_pair"))
                            if cerr:
                                errs.append(cerr)
                        elif item.get("cex_nonzero_pair") is not None:
                            errs.append(f"semiring {mid} must have null cex_nonzero_pair")

            st = reply.get("seven_smuggled_terms_in_textbooks")
            if not isinstance(st, list) or len(st) != 7:
                errs.append(f"seven_smuggled_terms_in_textbooks must have length 7, got {len(st) if isinstance(st, list) else type(st)}")

            gw = reply.get("grade5_witnesses")
            if not isinstance(gw, dict):
                errs.append("missing grade5_witnesses")
            else:
                r19 = gw.get("rank_19_owe05", {})
                if r19.get("fin4_step_6") != 0 or r19.get("fin4_step_7") != 1 or r19.get("orbit_covers_fin4") is not False:
                    errs.append("rank_19_owe05 mismatch")
                r24 = gw.get("rank_24_owe05", {})
                if (
                    r24.get("triangle_two_colorable") is not False
                    or r24.get("triangle_partner_descent") is not False
                    or r24.get("square_two_colorable") is not True
                    or r24.get("square_partner_descent") is not False
                    or r24.get("isolated_two_colorable") is not True
                    or r24.get("isolated_partner_descent") is not True
                ):
                    errs.append("rank_24_owe05 mismatch")
                r20 = gw.get("rank_20_owe350", {})
                if (
                    r20.get("word_1212_move_0_2") != "2121"
                    or r20.get("word_1212_move_2_0") != "2121"
                    or r20.get("lists_equal") is not False
                    or r20.get("interchange_equivalent") is not True
                    or r20.get("word_1122_pair_1_2_commutes") is not False
                ):
                    errs.append("rank_20_owe350 mismatch")
                r25 = gw.get("rank_25_owe350", {})
                if (
                    r25.get("canon_of_101_01_101_11_01") != ["11"]
                    or r25.get("escape_word_for_max_len_3") != "0000"
                    or r25.get("everywhere_flip_finite_wire") is not False
                ):
                    errs.append(f"rank_25_owe350 mismatch (got {r25!r})")
                r22 = gw.get("rank_22_owe10", {})
                if (
                    r22.get("prefix_15_diverge_step") != 15
                    or r22.get("g6_g4_mismatch_step") != 3
                    or r22.get("g6_g4_product_bound") != 24
                ):
                    errs.append("rank_22_owe10 mismatch")
                r27 = gw.get("rank_27_owe10", {})
                if (
                    r27.get("minimal_twin_index_for_0_3_5_9") != 10
                    or r27.get("finite_transcript_realizes_all") is not False
                    or not isinstance(r27.get("what_ceases_if_lazy"), str)
                    or len(r27["what_ceases_if_lazy"].strip()) < 10
                ):
                    errs.append("rank_27_owe10 mismatch")

    elif task_id == "LEAN_PROB_WEIGHT_ZERO_SUM_FREE":
        if not isinstance(reply, dict):
            errs.append("reply must be JSON object")
        else:
            if reply.get("derived_under_policy") != "SPK-001":
                errs.append("missing/invalid derived_under_policy SPK-001")
            if reply.get("authority_effect") != "None":
                errs.append("missing/invalid authority_effect None")
            if not isinstance(reply.get("lean_code"), str) or not reply["lean_code"].strip():
                errs.append("missing lean_code")
            if not isinstance(reply.get("expected_theorems"), list) or not reply["expected_theorems"]:
                errs.append("missing expected_theorems")

    elif task_id == "VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION":
        errs.extend(_check_envelope(reply, task_id))
        if isinstance(reply, dict):
            cits = reply.get("citations")
            want_slots = {"T1_CarrierLicense", "T2_RewriteAndCost", "T3_ZeroSumFreeSemiring", "T4_BoundaryReadout"}
            if not isinstance(cits, list) or len(cits) != 4:
                errs.append("citations must contain 4 entries (one per slot T1..T4)")
            else:
                seen_slots = set()
                for c in cits:
                    if not isinstance(c, dict):
                        errs.append("citation entry must be object")
                        continue
                    seen_slots.add(c.get("slot_id"))
                    err = verify_lean_citation_exists(str(c.get("file_basename", "")), str(c.get("declaration_name", "")))
                    if err:
                        errs.append(err)
                if seen_slots != want_slots:
                    errs.append(f"citation slots mismatch: got {seen_slots}")
            efc = reply.get("exact_finite_checks")
            if not isinstance(efc, dict):
                errs.append("missing exact_finite_checks")
            else:
                if efc.get("orbit_from_0_covers_fin5") is not False:
                    errs.append("orbit_from_0_covers_fin5 must be false")
                if efc.get("moves_1_0_2_endpoint") != "21210":
                    errs.append(f"moves_1_0_2_endpoint must be '21210', got {efc.get('moves_1_0_2_endpoint')!r}")
                if efc.get("moves_1_2_0_endpoint") != "21210":
                    errs.append(f"moves_1_2_0_endpoint must be '21210', got {efc.get('moves_1_2_0_endpoint')!r}")
                if efc.get("tropical_min_classical") is not True:
                    errs.append("tropical_min_classical must be true")
                if efc.get("z8_classical") is not False:
                    errs.append("z8_classical must be false")

    elif task_id == "VS_02_ASTRA_CORPUS_REDTEAM_CHALLENGE":
        errs.extend(_check_envelope(reply, task_id))
        if isinstance(reply, dict):
            if reply.get("verdict") not in ("pass", "repair", "residual"):
                errs.append("verdict must be pass|repair|residual")
            if reply.get("four_slot_contradiction_found") is not False:
                errs.append("four_slot_contradiction_found expected false")
            cc = reply.get("corpus_citations_verified")
            if not isinstance(cc, list) or len(cc) == 0:
                errs.append("corpus_citations_verified must be nonempty")
            else:
                for entry in cc:
                    if not isinstance(entry, dict):
                        errs.append("corpus citation must be object")
                        continue
                    err = verify_corpus_citation_exists(
                        str(entry.get("file_basename", "")),
                        str(entry.get("declaration_or_doc_id", "")),
                    )
                    if err:
                        errs.append(err)
            if not isinstance(reply.get("critical_refinements"), list) or not reply["critical_refinements"]:
                errs.append("critical_refinements must be nonempty")
            if not isinstance(reply.get("parent_owe_status_verdict"), list) or not reply["parent_owe_status_verdict"]:
                errs.append("parent_owe_status_verdict must be nonempty")

    elif task_id == "CHALLENGE_ASTRA_FOUR_SLOT_AND_RATES":
        errs.extend(_check_envelope(reply, task_id))
        if isinstance(reply, dict):
            if reply.get("verdict") not in ("pass", "repair", "residual"):
                errs.append("verdict must be pass|repair|residual")
            zsf = reply.get("zero_sum_free_iff_attack", {})
            if zsf.get("counterexample_found") is not False:
                errs.append("ZeroSumFree iff theorem cannot have a valid counterexample under DecidableEq M and 0+0=0")
            scp = reply.get("swap_and_chart_probe_check", {})
            if scp.get("rank20_unequal_interchange_counterexample_on_1122") is not False:
                errs.append("no same-endpoint non-interchange-equivalent pair exists on 1122 under 12->21")
            if scp.get("rank24_square_two_colorable") is not True or scp.get("rank24_square_partner_descent") is not False:
                errs.append("rank24 square check mismatch")
            rem = reply.get("remaining_parent_obligations", [])
            if not isinstance(rem, list) or len(rem) == 0:
                errs.append("remaining_parent_obligations must be non-empty")

    elif task_id == "WITNESSED_INTERNAL_TRANSITION_U0_V1":
        errs.extend(_check_envelope(reply, task_id))
        w_errs, w_terminal, w_meta = grade_witnessed_transition_reply(
            reply,
            known_residuals=known_residuals,
        )
        errs.extend(w_errs)
        extra_meta.update(w_meta)
        if not errs:
            terminal_override = w_terminal
        elif w_terminal == "DUPLICATE_RESIDUAL_NOT_NEW_RESULT":
            terminal_override = "DUPLICATE_RESIDUAL_NOT_NEW_RESULT"

    else:
        errs.append(f"UNREGISTERED_CHECKER_ID: {task_id}")

    receipt: dict[str, Any] = {
        "schema_id": "omega.pfp.host-grade-receipt.v1",
        "authority_effect": "None",
        "task_id": task_id,
        "accepted": len(errs) == 0,
        "terminal": terminal_override if terminal_override is not None else ("HOST_ACCEPTED" if len(errs) == 0 else "TYPED_REFUSAL"),
        "errors": errs,
        "checker_sha256": compute_verifier_digest(),
    }
    if extra_meta:
        receipt["transition_meta"] = extra_meta
    return receipt


def _check_lean_candidate_safety(lean_code: str) -> list[str]:
    """Static fail-closed gate: require `import Init` only and ban metaprogramming/IO/commands."""
    errs: list[str] = []
    if not lean_code.strip():
        return ["empty lean_code"]
    masked_code, unterminated = _strip_lean_comments_and_strings(lean_code, mask_strings=True)
    if unterminated:
        errs.append("unterminated block comment or string literal in lean_code")
    seen_non_import = False
    raw_lines = lean_code.splitlines()
    masked_lines = masked_code.splitlines()
    for idx, masked_line in enumerate(masked_lines, start=1):
        tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*|[^\sA-Za-z0-9_']", masked_line)
        if not tokens:
            continue
        if tokens[0] in ("prelude", "module"):
            raw_line = raw_lines[idx - 1].strip() if idx - 1 < len(raw_lines) else masked_line.strip()
            errs.append(f"line {idx}: disallowed header command {raw_line!r}")
            seen_non_import = True
            continue
        if "import" in tokens:
            if seen_non_import or tokens != ["import", "Init"]:
                raw_line = raw_lines[idx - 1].strip() if idx - 1 < len(raw_lines) else masked_line.strip()
                errs.append(f"line {idx}: disallowed import {raw_line!r}; only 'import Init' is permitted")
        else:
            seen_non_import = True
    for label, pat in _FORBIDDEN_LEAN_PATTERNS:
        if pat.search(lean_code) or pat.search(masked_code):
            errs.append(f"forbidden token/command: {label}")
    for label, pat in _FORBIDDEN_VISIBLE_LEAN_PATTERNS:
        if pat.search(masked_code):
            errs.append(f"forbidden token/command: {label}")
    return errs


def verify_lean_snippet(
    lean_code: str,
    expected_theorems: list[str],
    *,
    task_id: str | None = None,
) -> dict[str, Any]:
    """Isolated Lean 4.33.0 verification with host-owned target type wrapper and restricted env."""
    safety_errs = _check_lean_candidate_safety(lean_code)
    cand_sha = sha256_bytes(lean_code.encode("utf-8"))
    if safety_errs:
        return {
            "schema_id": "omega.pfp.lean-snippet-receipt.v1",
            "authority_effect": "None",
            "accepted": False,
            "errors": safety_errs,
            "candidate_sha256": cand_sha,
            "code_sha256": cand_sha,
        }

    lean_bin = _resolve_lean_binary()
    if not lean_bin:
        return {
            "schema_id": "omega.pfp.lean-snippet-receipt.v1",
            "authority_effect": "None",
            "accepted": False,
            "errors": ["LEAN_COMPILER_UNAVAILABLE"],
            "candidate_sha256": cand_sha,
            "code_sha256": cand_sha,
        }

    wrapper_cfg = HOST_LEAN_WRAPPERS.get(task_id or "")
    wrapper_code = ""
    if wrapper_cfg is not None:
        wrapper_code = str(wrapper_cfg["wrapper_code"])
        audit_targets = list(wrapper_cfg["expected_wrapper_theorems"])
        cand_set = set(expected_theorems)
        missing_decl = [t for t in wrapper_cfg["required_theorems"] if not any(c == t or c.endswith("." + t) for c in cand_set)]
    else:
        audit_targets = list(expected_theorems)
        wrapper_code = (
            "import Init\nimport Candidate\nset_option autoImplicit false\n"
            + "\n".join(f"#print axioms {t}" for t in audit_targets)
            + "\n"
        )
        missing_decl = []

    candidate_code = lean_code.rstrip() + "\n"
    combined_code = candidate_code + "\n" + wrapper_code
    wrapper_sha = sha256_bytes(wrapper_code.encode("utf-8"))
    combined_sha = sha256_bytes(combined_code.encode("utf-8"))

    with tempfile.TemporaryDirectory(prefix="zjhc_lean_") as tmp:
        tmp_path = Path(tmp)
        cand_path = tmp_path / "Candidate.lean"
        cand_olean = tmp_path / "Candidate.olean"
        harness_path = tmp_path / "HostHarness.lean"
        cand_path.write_text(candidate_code, encoding="utf-8")
        harness_path.write_text(wrapper_code, encoding="utf-8")

        # Restricted environment: drop credentials, tokens, and ambient user config.
        isolated_env: dict[str, str] = {
            "PATH": os.environ.get("PATH", ""),
            "TEMP": str(tmp_path),
            "TMP": str(tmp_path),
            "HOME": str(tmp_path),
            "LEAN_PATH": str(tmp_path),
        }
        for win_key in ("SYSTEMROOT", "SystemRoot", "PATHEXT", "ComSpec"):
            if win_key in os.environ:
                isolated_env[win_key] = os.environ[win_key]

        ver_proc = subprocess.run(
            [lean_bin, "--version"],
            cwd=str(tmp_path),
            env=isolated_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        lean_version = (ver_proc.stdout.strip() or ver_proc.stderr.strip() or "unknown").splitlines()[0]
        expected_ver = _expected_lean_version()
        m_ver = re.search(r"version\s+(\d+\.\d+\.\d+(?:-[A-Za-z0-9._-]+)?)", lean_version)
        if ver_proc.returncode != 0:
            return {
                "schema_id": "omega.pfp.lean-snippet-receipt.v1",
                "authority_effect": "None",
                "accepted": False,
                "errors": [f"LEAN_VERSION_CHECK_FAILED (exit={ver_proc.returncode})"],
                "lean_version": lean_version,
                "exit_code": ver_proc.returncode,
                "candidate_sha256": cand_sha,
                "wrapper_sha256": wrapper_sha,
                "combined_sha256": combined_sha,
                "code_sha256": cand_sha,
            }
        if expected_ver is not None and (m_ver is None or m_ver.group(1) != expected_ver):
            return {
                "schema_id": "omega.pfp.lean-snippet-receipt.v1",
                "authority_effect": "None",
                "accepted": False,
                "errors": [f"LEAN_VERSION_MISMATCH: expected {expected_ver}, got {lean_version!r}"],
                "lean_version": lean_version,
                "exit_code": ver_proc.returncode,
                "candidate_sha256": cand_sha,
                "wrapper_sha256": wrapper_sha,
                "combined_sha256": combined_sha,
                "code_sha256": cand_sha,
            }

        cand_proc = subprocess.run(
            [lean_bin, "-o", str(cand_olean), str(cand_path)],
            cwd=str(tmp_path),
            env=isolated_env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        axioms: dict[str, list[str]] = {}
        errs: list[str] = []
        if cand_proc.returncode != 0:
            exit_code = cand_proc.returncode
            stdout_text = cand_proc.stdout
            stderr_text = cand_proc.stderr
            errs.append(f"LEAN_CANDIDATE_COMPILE_FAILED (exit={exit_code})")
        else:
            harness_proc = subprocess.run(
                [lean_bin, str(harness_path)],
                cwd=str(tmp_path),
                env=isolated_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            exit_code = harness_proc.returncode
            stdout_text = harness_proc.stdout
            stderr_text = harness_proc.stderr
            lines = stdout_text.splitlines()
            i = 0
            while i < len(lines):
                m1 = re.match(r"^'([^']+)' does not depend on any axioms$", lines[i])
                if m1:
                    axioms[m1.group(1)] = []
                    i += 1
                    continue
                m2 = re.match(r"^'([^']+)' depends on axioms: \[(.*)$", lines[i])
                if m2:
                    name = m2.group(1)
                    rest = m2.group(2)
                    while not rest.endswith("]") and i + 1 < len(lines):
                        i += 1
                        rest += " " + lines[i].strip()
                    axioms[name] = [x.strip() for x in rest[:-1].split(",") if x.strip()]
                    i += 1
                    continue
                i += 1
            if exit_code != 0:
                errs.append(f"LEAN_HARNESS_COMPILE_FAILED (exit={exit_code})")

        disallowed = {k: v for k, v in axioms.items() if any(a not in ("propext", "Quot.sound") for a in v)}
        missing_verified = [
            t for t in audit_targets if not any(k == t or k.endswith("." + t) for k in axioms)
        ]
        if missing_decl:
            errs.append(f"MISSING_EXPECTED_THEOREM_NAMES: {missing_decl}")
        if disallowed:
            errs.append(f"DISALLOWED_AXIOMS: {disallowed}")
        if missing_verified:
            errs.append(f"MISSING_HOST_VERIFIED_THEOREMS: {missing_verified}")
        ok = (exit_code == 0 and not missing_decl and not disallowed and not missing_verified)
        return {
            "schema_id": "omega.pfp.lean-snippet-receipt.v1",
            "authority_effect": "None",
            "accepted": ok,
            "errors": errs,
            "lean_version": lean_version,
            "exit_code": exit_code,
            "candidate_sha256": cand_sha,
            "wrapper_sha256": wrapper_sha,
            "combined_sha256": combined_sha,
            "code_sha256": cand_sha,
            "axioms_reported": axioms,
            "disallowed_axioms": disallowed,
            "missing_expected_theorems": missing_verified,
            "stdout_prefix": stdout_text[:1000],
            "stderr_prefix": stderr_text[:1000],
        }


def evaluate_raw_reply(
    task_id: str,
    raw_text: str,
    *,
    response_schema: dict[str, Any] | None = None,
    task_kind: str | None = None,
    write_artifacts_dir: Path | None = None,
    known_residuals: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Single canonical evaluation pipeline shared by live dispatch and offline replay."""
    verifier_sha = compute_verifier_digest()
    effective_kind = task_kind if task_kind is not None else get_task_kind(task_id)
    try:
        parsed = extract_json_payload(raw_text)
        host_receipt = grade_task_reply(
            task_id,
            parsed,
            response_schema=response_schema,
            known_residuals=known_residuals,
        )
        if (effective_kind == "lean_soundness_eval" or task_id in HOST_LEAN_WRAPPERS) and isinstance(parsed, dict):
            lean_code = str(parsed.get("lean_code", ""))
            raw_expected = parsed.get("expected_theorems", [])
            expected_theorems = list(raw_expected) if isinstance(raw_expected, list) else []
            lean_rec = verify_lean_snippet(lean_code, expected_theorems, task_id=task_id)
            if write_artifacts_dir is not None:
                (write_artifacts_dir / "Candidate.lean").write_text(lean_code, encoding="utf-8")
                (write_artifacts_dir / "lean_receipt.json").write_text(
                    canonical_json_bytes(lean_rec).decode("utf-8") + "\n", encoding="utf-8"
                )
            host_receipt["lean_verified"] = bool(lean_rec["accepted"])
            host_receipt["lean_version"] = lean_rec.get("lean_version")
            host_receipt["lean_candidate_sha256"] = lean_rec.get("candidate_sha256")
            host_receipt["lean_wrapper_sha256"] = lean_rec.get("wrapper_sha256")
            if not lean_rec["accepted"]:
                host_receipt["accepted"] = False
                host_receipt["terminal"] = "TYPED_REFUSAL"
                host_receipt["errors"].extend(lean_rec.get("errors", []))
    except Exception as exc:
        host_receipt = {
            "schema_id": "omega.pfp.host-grade-receipt.v1",
            "authority_effect": "None",
            "task_id": task_id,
            "accepted": False,
            "terminal": "TYPED_REFUSAL",
            "errors": [f"PARSE_OR_GRADE_EXCEPTION: {type(exc).__name__}: {str(exc)[:180]}"],
            "checker_sha256": verifier_sha,
        }
    return host_receipt


def audit_textbook_definitions(md_path: Path) -> dict[str, Any]:
    """Lexical substring gap audit over textbook prose against 4-slot Omega Codex terms vocabulary.

    Note: this checks presence/absence of declared vocabulary markers (not semantic entailment);
    formal countermodels carry the mathematical argument.
    """
    text = md_path.read_text(encoding="utf-8")
    low = text.lower()
    checks = [
        {
            "term": "T1_Carrier_Pre_U0",
            "smuggled_phrase_present": "bit" in low and ("0 or 1" in low or "0 and 1" in low),
            "omits_terms_license": "orbit" not in low and "coverage" not in low and "u0" not in low,
        },
        {
            "term": "T2_Free_Turing_Tape_vs_Priced_Ancillas",
            "smuggled_phrase_present": "turing machine" in low,
            "omits_terms_license": "ancilla" not in low and "erasure" not in low,
        },
        {
            "term": "T2_Causal_History_Quotient",
            "smuggled_phrase_present": "step-by-step" in low or "sequentially" in low,
            "omits_terms_license": "interchange" not in low and "commut" not in low,
        },
        {
            "term": "T2_Grammar_Independence",
            "smuggled_phrase_present": "equivalent mathematical models" in low or "church" in low,
            "omits_terms_license": "grammar" not in low,
        },
        {
            "term": "T3_ZeroSumFree_Pushforward",
            "smuggled_phrase_present": "boolean logic gates" in low or "xor" in low,
            "omits_terms_license": "zero-sum" not in low and "pushforward" not in low,
        },
        {
            "term": "T3_Discrete_Ring_vs_Classical_Physics",
            "smuggled_phrase_present": "classical physics" in low,
            "omits_terms_license": "cyclotomic" not in low and "additive inverse" not in low,
        },
        {
            "term": "T4_Endpoint_vs_History_Readout",
            "smuggled_phrase_present": "produces the same output" in low or "always produce the same output" in low,
            "omits_terms_license": "quotient" not in low and "readout" not in low,
        },
    ]
    try:
        rel_source = md_path.resolve().relative_to(REPO_ROOT.resolve()).as_posix()
    except ValueError:
        rel_source = md_path.name
    return {
        "schema_id": "omega.pfp.lexical-gap-audit.v1",
        "audit_kind": "lexical_substring_gap_audit",
        "authority_effect": "None",
        "source_file": rel_source,
        "source_sha256": "sha256:" + hashlib.sha256(md_path.read_bytes()).hexdigest(),
        "smuggled_terms_detected": sum(1 for c in checks if c["smuggled_phrase_present"] and c["omits_terms_license"]),
        "total_checks": len(checks),
        "details": checks,
    }
