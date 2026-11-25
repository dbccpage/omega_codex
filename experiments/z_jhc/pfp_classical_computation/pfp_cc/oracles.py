"""Independent, zero-float sovereign Host Oracles for Classical Computation and Grade 5 targets.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import re
import subprocess
import tempfile
from collections import deque
from pathlib import Path
from typing import Any

from .canonical import canonical_json_bytes, is_exact_bool, is_exact_int, sha256_bytes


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


def check_chart_family(num_charts: int, links: list[list[Any]]) -> dict[str, Any]:
    """Exact host solver for Rank 24 chart 2-colorability and partner descent (zero floats)."""
    adj: dict[tuple[int, bool], list[tuple[int, bool]]] = {
        (c, p): [] for c in range(num_charts) for p in (False, True)
    }
    chart_adj: dict[int, list[tuple[int, int]]] = {c: [] for c in range(num_charts)}
    for c1, p1, c2, p2 in links:
        adj[(c1, p1)].append((c2, p2))
        adj[(c2, p2)].append((c1, p1))
        # poleColor(c, p) = col[c] xor p; equality means col[c1] xor col[c2] = (p1 xor p2)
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

    # Compute quotient connected components of poles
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

    # Check descended partner: every node (c, p) maps comp_of[(c, p)] -> comp_of[(c, !p)]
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


_LEAN_INDEX_CACHE: dict[str, set[str]] | None = None


def scan_repo_lean_index() -> dict[str, set[str]]:
    """Scan all `.lean` files in `omega_codex` (excluding `.lake`) mapping basename -> declared identifiers."""
    global _LEAN_INDEX_CACHE
    if _LEAN_INDEX_CACHE is not None:
        return _LEAN_INDEX_CACHE
    repo_root = Path(__file__).resolve().parents[4]
    decl_pat = re.compile(
        r"^\s*(?:private\s+|protected\s+)?(?:theorem|def|abbrev|structure|inductive|class)\s+([A-Za-z_][A-Za-z0-9_']*)",
        re.MULTILINE,
    )
    index: dict[str, set[str]] = {}
    for sub in ("lean4", "experiments/computation", "experiments/z_jhc"):
        base = repo_root / sub
        if not base.exists():
            continue
        for p in base.rglob("*.lean"):
            if ".lake" in p.parts:
                continue
            txt = p.read_text(encoding="utf-8", errors="replace")
            decls = set(decl_pat.findall(txt))
            if p.name in index:
                index[p.name] |= decls
            else:
                index[p.name] = decls
    _LEAN_INDEX_CACHE = index
    return index


def verify_lean_citation_exists(file_basename: str, declaration_name: str) -> str | None:
    """Return error string if `.lean` file or declaration name is missing on disk; else None."""
    idx = scan_repo_lean_index()
    clean_base = Path(file_basename.strip()).name
    if clean_base not in idx:
        return f"PHANTOM_FILE_CITATION: {file_basename!r} not found in repo Lean sources"
    # Strip optional module namespace prefix (`Module.decl` -> `decl`)
    short_decl = declaration_name.strip().split(".")[-1]
    if not short_decl or short_decl not in idx[clean_base]:
        return f"PHANTOM_DECL_CITATION: {declaration_name!r} not declared in {clean_base!r}"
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


def grade_task_reply(task_id: str, reply: Any) -> dict[str, Any]:
    """Independent host oracle grading for every calibration, held-out, refusal, frontier, and challenge task."""
    errs: list[str] = []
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

    elif task_id == "FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION":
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
                        if not wflag and not (isinstance(item.get("cex_nonzero_pair"), list) and len(item["cex_nonzero_pair"]) == 2):
                            errs.append(f"semiring {mid} must provide 2-element cex_nonzero_pair")
                        if wflag and item.get("cex_nonzero_pair") is not None:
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

    elif task_id == "FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION_V2":
        # Identical exact schema check as FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION with V2 task_id
        if isinstance(reply, dict):
            alias = dict(reply)
            alias["task_id"] = "FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION"
            if reply.get("task_id") != "FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION_V2":
                errs.append("task_id mismatch for V2")
            sub = grade_task_reply("FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION", alias)
            errs.extend(e for e in sub["errors"] if "task_id mismatch" not in e)
        else:
            errs.append("reply must be JSON object")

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
                # Verify any cited .lean files actually exist on disk and declarations exist inside them!
                idx = scan_repo_lean_index()
                for entry in cc:
                    if not isinstance(entry, dict):
                        errs.append("corpus citation must be object")
                        continue
                    fb = Path(str(entry.get("file_basename", "")).strip()).name
                    decl = str(entry.get("declaration_or_doc_id", "")).strip()
                    if fb.endswith(".lean"):
                        err = verify_lean_citation_exists(fb, decl)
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

    else:
        errs.append(f"UNREGISTERED_CHECKER_ID: {task_id}")

    return {
        "schema_id": "omega.pfp.host-grade-receipt.v1",
        "authority_effect": "None",
        "task_id": task_id,
        "accepted": len(errs) == 0,
        "terminal": "HOST_ACCEPTED" if len(errs) == 0 else "TYPED_REFUSAL",
        "errors": errs,
        "checker_sha256": sha256_bytes(Path(__file__).read_bytes()),
    }


def verify_lean_snippet(lean_code: str, expected_theorems: list[str]) -> dict[str, Any]:
    """Host Lean 4.33.0 verification for a candidate Lean snippet (import Init only, zero Classical.choice/sorryAx)."""
    if not lean_code.strip():
        return {"accepted": False, "errors": ["empty lean_code"]}
    if "Mathlib" in lean_code or "sorry" in lean_code or "admit" in lean_code or "axiom " in lean_code:
        return {"accepted": False, "errors": ["forbidden import/sorry/admit/axiom token"]}
    with tempfile.TemporaryDirectory(prefix="zjhc_lean_") as tmp:
        p = Path(tmp) / "Candidate.lean"
        p.write_text(lean_code, encoding="utf-8")
        proc = subprocess.run(["lean", str(p)], capture_output=True, text=True, timeout=60)
        axioms: dict[str, list[str]] = {}
        lines = proc.stdout.splitlines()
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
        disallowed = {k: v for k, v in axioms.items() if any(a not in ("propext", "Quot.sound") for a in v)}
        missing = [
            t for t in expected_theorems
            if not any(k == t or k.endswith("." + t) for k in axioms)
        ]
        ok = (proc.returncode == 0 and not disallowed and not missing)
        return {
            "schema_id": "omega.pfp.lean-snippet-receipt.v1",
            "authority_effect": "None",
            "accepted": ok,
            "exit_code": proc.returncode,
            "code_sha256": sha256_bytes(lean_code.encode("utf-8")),
            "axioms_reported": axioms,
            "disallowed_axioms": disallowed,
            "missing_expected_theorems": missing,
            "stdout_prefix": proc.stdout[:1000],
            "stderr_prefix": proc.stderr[:1000],
        }


def audit_textbook_definitions(md_path: Path) -> dict[str, Any]:
    """Audit textbook definitions (`classical_computation_definitions.md`) against Omega Codex 4-slot Terms."""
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
    return {
        "schema_id": "omega.pfp.textbook-definition-audit.v1",
        "authority_effect": "None",
        "source_file": str(md_path),
        "source_sha256": "sha256:" + hashlib.sha256(md_path.read_bytes()).hexdigest(),
        "smuggled_terms_detected": sum(1 for c in checks if c["smuggled_phrase_present"] and c["omits_terms_license"]),
        "total_checks": len(checks),
        "details": checks,
    }

