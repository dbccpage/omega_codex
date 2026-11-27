#!/usr/bin/env python3
"""Zero-float capstone contract, F02/F03 semantic-quantifier, and recertification gate.

Standard library only (int, bool, Fraction), deterministic, zero floating-point operations,
zero network calls. Verifies:
  1. Combined claim/term/adapter manifest (`experiments/chalmers/capstone_manifest.json`)
     62/62 parity with `experiments/chalmers/paper_claim_ledger.md` and `OWE-117` vs `OWE-11005`.
  2. Surgical `F02` (`SD-08B` `FlatBoard`) and `F03` (`SD-02A` 4-phase vs `SD-02B` 6-angle;
     `CH-03` fixed `twoBreidbartOp` vs analytic Helstrom ceiling) semantic-quantifier scopes,
     with negative-control mutation tests.
  3. Active-index synchronization across `experiments/chalmers/` and
     `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_ToE_Survival_and_GR_Salvage_Synthesis.md`
     (Slice 3 merged `PR #598`, flattened `code/rust/checks/`, updated `308`/`68` counts).
  4. Exact integer defeating-control replays (4-row classical proper-image table, direct-sum vs
     erased scalar residual, fixed-`w` central variations `(0, 0, 4)` of `action8`, and
     non-flat multiplicative curvature on a contractible chain).
  5. Claim Hygiene, Terms lexicon, LF line-ending, relative-link, and SHA-256 receipt custody.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

SCRIPT_PATH = Path(__file__).resolve()
CHALMERS_ROOT = SCRIPT_PATH.parents[2]
REPO_ROOT = SCRIPT_PATH.parents[4]
SURVIVAL_ROOT = REPO_ROOT / "experiments" / "chalmers_gr_sr_qm_qualia_review"

MANIFEST_RELPATH = "experiments/chalmers/capstone_manifest.json"
CONTRACT_RELPATH = "experiments/chalmers/docs/capstone_contract.md"
SYNTHESIS_RELPATH = (
    "experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_ToE_Survival_and_GR_Salvage_Synthesis.md"
)
DEFAULT_RECEIPT_PATH = (
    CHALMERS_ROOT / "evidence" / "capstone_recertification_receipt.json"
)

FORBIDDEN_CLAIM_HYGIENE_PATTERNS = (
    r"\bproves\b",
    r"\bprove\b",
    r"\bproved\b",
    r"\bproving\b",
    r"\bguarantees\b",
    r"\bmathematically\s+verifies\b",
    r"\bfundamentally\b",
    r"\btrue\s+intelligence\b",
    r"\bimpossible\b",
    r"\buniversal\b",
    r"\bflawless\b",
    r"\bperfectly\b",
    r"\bclearly\b",
    r"\bobviously\b",
    r"\bsimply\b",
    r"\bmerely\b",
    r"\bweaponized\b",
)

FORBIDDEN_TERMS_PATTERNS = (
    r"\badmission\b",
    r"\badmissions\b",
    r"\bpresupposition\b",
    r"\bpresuppositions\b",
    r"\bknown\s+condition\b",
    r"\bfirst\s+principles\b",
    r"\btranscendental\b",
)

TRACKED_RECERTIFICATION_FILES = (
    CONTRACT_RELPATH,
    MANIFEST_RELPATH,
    "experiments/chalmers/paper.md",
    "experiments/chalmers/paper_claim_ledger.md",
    "experiments/chalmers/paper_change_log.md",
    "experiments/chalmers/README.md",
    "experiments/chalmers/code/rust/README.md",
    "experiments/chalmers/lean4/README.md",
    "experiments/chalmers/reviews/README.md",
    "experiments/chalmers/docs/monograph_completion_plan.md",
    "experiments/chalmers/docs/sustained_witnessed_difference_program.md",
    "experiments/chalmers/docs/Chalmers_condensed.md",
    "experiments/chalmers/docs/qualia_three_way_verdict.md",
    "experiments/chalmers/code/python/verify_capstone_recertification.py",
    SYNTHESIS_RELPATH,
    "lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean",
    "lean4/WitnessedDifference/JointLorentzianCausalSpinor.lean",
    "experiments/chalmers_gr_sr_qm_qualia_review/lean4/JointConstraintResidual.lean",
    "experiments/chalmers_gr_sr_qm_qualia_review/lean4/CausalPresheafReadout.lean",
    "experiments/chalmers_gr_sr_qm_qualia_review/lean4/ForkCNonCircularIndependence.lean",
)

BOUND_EVIDENCE_RECEIPTS = (
    "experiments/chalmers/evidence/unified_package_receipt.json",
    "experiments/chalmers/evidence/unified_lean4_receipt.json",
    "experiments/chalmers_gr_sr_qm_qualia_review/evidence/survival_lean4_compilation_receipt.json",
    "dag/derivations/08_spine/evidence/lean_receipts/wdp_metric_induced_regge_holonomy_verification.json",
    "dag/derivations/08_spine/evidence/lean_receipts/wdp_joint_lorentzian_causal_spinor_verification.json",
)

ACTIVE_INDEX_RELPATHS = (
    "experiments/chalmers/README.md",
    "experiments/chalmers/reviews/README.md",
    "experiments/chalmers/docs/monograph_completion_plan.md",
    "experiments/chalmers/docs/sustained_witnessed_difference_program.md",
    "experiments/chalmers/docs/qualia_three_way_verdict.md",
    "experiments/chalmers/code/rust/README.md",
)

HYGIENE_SCANNED_FILES = (
    CONTRACT_RELPATH,
    MANIFEST_RELPATH,
    SYNTHESIS_RELPATH,
)


class RecertificationError(RuntimeError):
    """Raised when a recertification or semantic-quantifier check fails."""


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_ledger_rows(ledger_text: str) -> dict[str, dict[str, str]]:
    rows: dict[str, dict[str, str]] = {}
    pat = re.compile(
        r"^\|\s*([A-Z0-9-]+)\s+<a id=\"([^\"]+)\"></a>\s*\|\s*(.*?)\s*\|\s*([A-Z0-9_]+)\s*\|\s*(.*?)\s*\|\s*(.*?)\s*\|$"
    )
    for line in ledger_text.splitlines():
        m = pat.match(line)
        if not m:
            continue
        cid, anchor, stmt, status, evidence, defeater = m.groups()
        if cid in rows:
            raise RecertificationError(f"Duplicate claim ID in ledger: {cid}")
        rows[cid] = {
            "id": cid,
            "anchor": anchor,
            "statement": stmt,
            "status": status,
            "evidence": evidence,
            "defeater": defeater,
        }
    if len(rows) != 62:
        raise RecertificationError(f"Expected 62 ledger rows, found {len(rows)}")
    return rows


def check_f02_f03_texts(
    ledger_text: str,
    paper_text: str,
    lean_readme_text: str,
    sd_doc_text: str,
) -> dict[str, object]:
    rows = parse_ledger_rows(ledger_text)

    sd08b = rows["SD-08B"]
    if sd08b["status"] != "LEAN4_CHECKED":
        raise RecertificationError("SD-08B must remain LEAN4_CHECKED")
    if "FlatBoard" not in sd08b["statement"]:
        raise RecertificationError("F02 failed: SD-08B missing FlatBoard requirement")
    if "thomas_wigner_flat_holonomy_factors_as_pure_coboundary" not in (
        sd08b["statement"] + " " + sd08b["evidence"]
    ):
        raise RecertificationError(
            "F02 failed: SD-08B must cite thomas_wigner_flat_holonomy_factors_as_pure_coboundary"
        )
    if "FlatBoard" not in paper_text or "thomas_wigner_flat_holonomy_factors_as_pure_coboundary" not in paper_text:
        raise RecertificationError(
            "F02 failed: paper.md must include FlatBoard and thomas_wigner_flat_holonomy_factors_as_pure_coboundary"
        )
    if "FlatBoard" not in lean_readme_text:
        raise RecertificationError("F02 failed: lean4/README.md missing FlatBoard")

    sd02a = rows["SD-02A"]
    sd02b = rows["SD-02B"]
    if sd02a["status"] != "LEAN4_CHECKED" or sd02b["status"] != "EXACT_PY_CHECKED":
        raise RecertificationError("SD-02A/B statuses invalid")
    if "{1, -i, -1, i}" not in sd02a["statement"] or "clock_record_visibility_exact_angles" not in (
        sd02a["statement"] + " " + sd02a["evidence"]
    ):
        raise RecertificationError(
            "F03a failed: SD-02A must specify 4 phases {1, -i, -1, i} and clock_record_visibility_exact_angles"
        )
    if re.search(r"cos\^2\(w\*dt/2\)\s+at\s+`?6`?\s+exact\s+angles", sd02a["statement"], flags=re.IGNORECASE):
        raise RecertificationError(
            "F03a failed: SD-02A still claims Lean covers 6 exact angles"
        )
    if "6" not in sd02b["statement"] or "{0, pi/4, pi/3, pi/2, 2pi/3, pi}" not in sd02b["statement"]:
        raise RecertificationError(
            "F03a failed: SD-02B must carry the 6 exact angles scope"
        )
    if "{1, -i, -1, i}" not in paper_text or "{0, pi/4, pi/3, pi/2, 2pi/3, pi}" not in paper_text:
        raise RecertificationError(
            "F03a failed: paper.md must separate 4-phase Lean SD-02A from 6-angle Python SD-02B"
        )
    if "{1, -i, -1, i}" not in sd_doc_text or "{0, pi/4, pi/3, pi/2, 2pi/3, pi}" not in sd_doc_text:
        raise RecertificationError(
            "F03a failed: sustained_witnessed_difference_program.md must separate 4-phase Lean from 6-angle Python"
        )

    ch03 = rows["CH-03"]
    if ch03["status"] != "LEAN4_CHECKED":
        raise RecertificationError("CH-03 must remain LEAN4_CHECKED")
    if "twoBreidbartOp" not in ch03["statement"] or "analytic Helstrom" not in ch03["statement"]:
        raise RecertificationError(
            "F03b failed: CH-03 must distinguish fixed twoBreidbartOp attainment from analytic Helstrom optimality"
        )
    if "twoBreidbartOp" not in paper_text or "analytic Helstrom" not in paper_text:
        raise RecertificationError(
            "F03b failed: paper.md must distinguish fixed twoBreidbartOp attainment from analytic Helstrom"
        )
    if "twoBreidbartOp" not in lean_readme_text or "analytic Helstrom" not in lean_readme_text:
        raise RecertificationError(
            "F03b failed: lean4/README.md must distinguish fixed twoBreidbartOp attainment from analytic Helstrom"
        )

    return {
        "sd08b_flatboard": True,
        "sd02a_four_phases_vs_sd02b_six_angles": True,
        "ch03_fixed_breidbart_vs_analytic_helstrom": True,
    }


def check_synthesis_and_indexes(
    synthesis_text: str,
    active_index_texts: dict[str, str],
) -> dict[str, object]:
    if "Done in Worktree" in synthesis_text:
        raise RecertificationError(
            "Synthesis still calls Slice 3 'Done in Worktree' instead of Merged via PR #598"
        )
    if "code/rust/src/" in synthesis_text:
        raise RecertificationError("Synthesis contains stale code/rust/src/ path")
    if "PR #598" not in synthesis_text or "e62b83447" not in synthesis_text:
        raise RecertificationError("Synthesis must record Slice 3 merged via PR #598 (e62b83447)")
    if "OWE-11005" not in synthesis_text or "external_witness_selD" not in synthesis_text:
        raise RecertificationError(
            "Synthesis must map Fork C to OWE-11005 and keep OWE-117 on external_witness_selD"
        )

    bad_117 = (
        r"OWE-117[^\n]*(?:Fork\s*C|ForkCNonCircularIndependence|FirstPersonEncounterTerms\s*\)\s+contrast)",
        r"FirstPersonEncounterTerms\s*\(`?OWE-117`?\)",
        r"explicit\s+`?OWE-117`?\s+(?:`?FirstPersonEncounterTerms|first-person)",
    )
    for pat in bad_117:
        if re.search(pat, synthesis_text, flags=re.IGNORECASE):
            raise RecertificationError(
                f"Synthesis misattributes Fork C / FirstPersonEncounterTerms to OWE-117 ({pat})"
            )
    if "w = 3" not in synthesis_text or "central variation in `w` is `4`" not in synthesis_text:
        raise RecertificationError(
            "Synthesis must record that JointConstraintResidual.action8 holds w=3 fixed (w-variation 4)"
        )
    if "4-row classical table" not in synthesis_text:
        raise RecertificationError(
            "Synthesis must record that a 4-row classical table reproduces proper_image"
        )

    for rel, txt in active_index_texts.items():
        if "code/rust/src/" in txt:
            raise RecertificationError(f"Active index {rel} contains stale code/rust/src/ path")
        if re.search(r"\b292\b", txt):
            raise RecertificationError(f"Active index {rel} contains stale theorem count 292")
        if re.search(r"\b60\b(?:\s+failure|\s+antibod|\s+total|\s+IDs)", txt, flags=re.IGNORECASE):
            raise RecertificationError(f"Active index {rel} contains stale antibody count 60")

    return {
        "synthesis_slice3_merged": True,
        "synthesis_owe117_vs_owe11005_clean": True,
        "active_indexes_count": len(active_index_texts),
        "stale_rust_src_paths": 0,
        "stale_counts": 0,
    }


def check_manifest_integrity(manifest_obj: dict[str, object], ledger_text: str) -> dict[str, object]:
    if manifest_obj.get("AuthorityEffect") != "None":
        raise RecertificationError("manifest AuthorityEffect != 'None'")
    if manifest_obj.get("schema") != "omega_codex.chalmers.capstone_manifest.v1":
        raise RecertificationError("manifest schema mismatch")
    if manifest_obj.get("current_disposition") != "UNRESOLVED":
        raise RecertificationError("current_disposition must be UNRESOLVED")

    gates = manifest_obj.get("capstone_gates")
    if not isinstance(gates, list) or len(gates) != 8:
        raise RecertificationError("capstone_manifest.json must contain 8 gates G1..G8")

    promoted = manifest_obj.get("promoted_mainline_nodes")
    if not isinstance(promoted, list) or len(promoted) != 9:
        raise RecertificationError("capstone_manifest.json must contain 9 promoted mainline DER nodes")
    for entry in promoted:
        lean_p = REPO_ROOT / str(entry["lean_file"])
        rcpt_p = REPO_ROOT / str(entry["receipt"])
        if not lean_p.is_file():
            raise RecertificationError(f"Missing mainline Lean file: {entry['lean_file']}")
        if not rcpt_p.is_file():
            raise RecertificationError(f"Missing mainline receipt: {entry['receipt']}")
        rust_p = entry.get("rust_test")
        if rust_p is not None and not (REPO_ROOT / str(rust_p)).is_file():
            raise RecertificationError(f"Missing mainline Rust test: {rust_p}")

    disamb = manifest_obj.get("obligation_disambiguation")
    if not isinstance(disamb, dict):
        raise RecertificationError("Missing obligation_disambiguation in manifest")
    owe117 = disamb.get("OWE-117", {})
    if owe117.get("holds_on") != ["external_witness_selD"] or owe117.get("distinct_from_fork_c") is not True:
        raise RecertificationError("Manifest OWE-117 disambiguation invalid")
    if "OWE-11005" not in disamb or "OWE-10710" not in disamb or "OWE-10711" not in disamb:
        raise RecertificationError("Manifest missing OWE-11005, OWE-10710, or OWE-10711")

    rows = parse_ledger_rows(ledger_text)
    manifest_claims = manifest_obj.get("ledger_claims")
    if not isinstance(manifest_claims, list) or len(manifest_claims) != 62:
        raise RecertificationError("manifest ledger_claims must contain 62 rows")
    seen: set[str] = set()
    for mc in manifest_claims:
        cid = str(mc["id"])
        if cid in seen or cid not in rows:
            raise RecertificationError(f"Invalid/duplicate claim ID in manifest: {cid}")
        if mc.get("status") != rows[cid]["status"]:
            raise RecertificationError(f"Status mismatch for {cid} between manifest and ledger")
        seen.add(cid)

    return {
        "gate_count": len(gates),
        "promoted_mainline_nodes": len(promoted),
        "ledger_claims_matched": len(seen),
        "current_disposition": manifest_obj["current_disposition"],
    }


def check_hygiene_and_relative_links() -> dict[str, object]:
    for rel in HYGIENE_SCANNED_FILES:
        path = REPO_ROOT / rel
        raw = path.read_bytes()
        if b"\r" in raw:
            raise RecertificationError(f"CR byte detected in {rel}")
        txt = raw.decode("utf-8")
        for pat in FORBIDDEN_CLAIM_HYGIENE_PATTERNS:
            m = re.search(pat, txt, flags=re.IGNORECASE)
            if m:
                raise RecertificationError(f"Claim Hygiene violation {m.group(0)!r} in {rel}")
        for pat in FORBIDDEN_TERMS_PATTERNS:
            m = re.search(pat, txt, flags=re.IGNORECASE)
            if m:
                raise RecertificationError(f"Terms lexicon violation {m.group(0)!r} in {rel}")

    link_re = re.compile(r"(?<!!)\[[^\]]+\]\(([^)#]+)(?:#[^)]*)?\)")
    links_checked = 0
    for rel in (CONTRACT_RELPATH, SYNTHESIS_RELPATH):
        p = (REPO_ROOT / rel).resolve()
        txt = p.read_text(encoding="utf-8")
        for m in link_re.finditer(txt):
            tgt = m.group(1).strip()
            if tgt.startswith(("http://", "https://", "mailto:")):
                continue
            links_checked += 1
            if not (p.parent / tgt).resolve().exists():
                raise RecertificationError(f"Broken relative link in {rel}: {tgt}")

    return {"hygiene_files": len(HYGIENE_SCANNED_FILES), "relative_links": links_checked}


def run_defeating_control_replays() -> dict[str, object]:
    # 1. Classical 4-row table reproduces proper_image without dynamics
    rows = []
    sr_marg: set[int] = set()
    gr_marg: set[int] = set()
    qm_marg: set[int] = set()
    for b in (False, True):
        for l in (False, True):
            sr = 4 if l else 1
            gr = -1 if b else 1
            qm = 4 if b == l else 0
            sr_marg.add(sr)
            gr_marg.add(gr)
            qm_marg.add(qm)
            rows.append((sr, gr, qm))
    excluded = (1, -1, 4)
    if excluded[0] not in sr_marg or excluded[1] not in gr_marg or excluded[2] not in qm_marg:
        raise RecertificationError("Classical proper_image control failed marginal check")
    if excluded in rows:
        raise RecertificationError("Classical proper_image control failed exclusion check")

    # 2. Direct-sum vs erased residual on 2-edge directed loop (d0(a) = (a1 - a0, a0 - a1))
    # For p = (0, 0), H = (0, 1): a = (a0, a1) shifts p + d0 H -> 0 when d0(a - H) = 0,
    # whereas ||p - d0 a||_1 + ||H||_1 >= ||H||_1 = 1 (attained at a = (0, 0)).
    p = (0, 0)
    h = (0, 1)
    best_naive = min(abs((p[0] + (h[1] - h[0])) - (a1 - a0)) + abs((p[1] + (h[0] - h[1])) - (a0 - a1)) for a0 in (-2, -1, 0, 1, 2) for a1 in (-2, -1, 0, 1, 2))
    best_joint = min(abs(p[0] - (a1 - a0)) + abs(p[1] - (a0 - a1)) + abs(h[0]) + abs(h[1]) for a0 in (-2, -1, 0, 1, 2) for a1 in (-2, -1, 0, 1, 2))
    if best_naive != 0 or best_joint != 1:
        raise RecertificationError(f"Direct-sum control mismatch: naive={best_naive}, joint={best_joint}")

    # 3. Fixed-boundary action8(x, u, w) at (1, 2, 3): central diff is (0, 0, 4)
    def action8(x: int, u: int, w: int) -> int:
        return 2 * x * x + u * u + (w - u) * (w - u) - 2 * x * u

    dx = action8(2, 2, 3) - action8(0, 2, 3)
    du = action8(1, 3, 3) - action8(1, 1, 3)
    dw = action8(1, 2, 4) - action8(1, 2, 2)
    if (dx, du, dw) != (0, 0, 4):
        raise RecertificationError(f"action8 central differences expected (0,0,4), got {(dx, du, dw)}")

    # 4. Contractible chain 0 < 1 < 2 non-flat 2x2 matrix curvature vs zero additive coboundary
    def mat_add(a: tuple[tuple[int, int], tuple[int, int]], b: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
        return (
            (a[0][0] + b[0][0], a[0][1] + b[0][1]),
            (a[1][0] + b[1][0], a[1][1] + b[1][1]),
        )

    def mat_sub(a: tuple[tuple[int, int], tuple[int, int]], b: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
        return (
            (a[0][0] - b[0][0], a[0][1] - b[0][1]),
            (a[1][0] - b[1][0], a[1][1] - b[1][1]),
        )

    def mat_mul(a: tuple[tuple[int, int], tuple[int, int]], b: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
        return (
            (a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
            (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]),
        )

    ident = ((1, 0), (0, 1))
    e00 = ((1, 0), (0, 0))
    e01 = ((0, 1), (0, 0))
    e10 = ((0, 0), (1, 0))
    a01, a12 = e01, e10
    a02 = mat_add(e01, e10)
    if mat_sub(mat_add(a01, a12), a02) != ((0, 0), (0, 0)):
        raise RecertificationError("Additive coboundary on 0<1<2 failed to vanish")
    curv = mat_sub(mat_mul(mat_add(ident, a01), mat_add(ident, a12)), mat_add(ident, a02))
    if curv != e00:
        raise RecertificationError(f"Expected non-flat curvature E00, got {curv}")

    return {
        "classical_proper_image_rows": len(rows),
        "erased_vs_joint_loop_cost": [best_naive, best_joint],
        "action8_central_diff_123": [dx, du, dw],
        "contractible_chain_multiplicative_curvature_nonzero": True,
    }


def run_all_checks() -> dict[str, object]:
    ledger_text = (REPO_ROOT / "experiments/chalmers/paper_claim_ledger.md").read_text(encoding="utf-8")
    paper_text = (REPO_ROOT / "experiments/chalmers/paper.md").read_text(encoding="utf-8")
    lean_readme_text = (REPO_ROOT / "experiments/chalmers/lean4/README.md").read_text(encoding="utf-8")
    sd_doc_text = (
        REPO_ROOT / "experiments/chalmers/docs/sustained_witnessed_difference_program.md"
    ).read_text(encoding="utf-8")
    synthesis_text = (REPO_ROOT / SYNTHESIS_RELPATH).read_text(encoding="utf-8")
    manifest_obj = json.loads((REPO_ROOT / MANIFEST_RELPATH).read_text(encoding="utf-8"))
    active_index_texts = {
        rel: (REPO_ROOT / rel).read_text(encoding="utf-8") for rel in ACTIVE_INDEX_RELPATHS
    }

    return {
        "manifest_integrity": check_manifest_integrity(manifest_obj, ledger_text),
        "f02_f03_quantifier_scopes": check_f02_f03_texts(
            ledger_text, paper_text, lean_readme_text, sd_doc_text
        ),
        "synthesis_and_active_indexes": check_synthesis_and_indexes(
            synthesis_text, active_index_texts
        ),
        "hygiene_and_links": check_hygiene_and_relative_links(),
        "defeating_control_replays": run_defeating_control_replays(),
    }


def compute_digests() -> tuple[dict[str, str], dict[str, str]]:
    tracked: dict[str, str] = {}
    for rel in TRACKED_RECERTIFICATION_FILES:
        p = REPO_ROOT / rel
        if not p.is_file():
            raise RecertificationError(f"Missing tracked recertification file: {rel}")
        tracked[rel] = sha256_file(p)
    receipts: dict[str, str] = {}
    for rel in BOUND_EVIDENCE_RECEIPTS:
        p = REPO_ROOT / rel
        if not p.is_file():
            raise RecertificationError(f"Missing bound evidence receipt: {rel}")
        receipts[rel] = sha256_file(p)
    return tracked, receipts


def verify_receipt_file(receipt_path: Path) -> None:
    if not receipt_path.is_file():
        raise RecertificationError(f"Missing capstone recertification receipt: {receipt_path}")
    raw = receipt_path.read_bytes()
    if b"\r" in raw:
        raise RecertificationError(f"CR/CRLF detected in {receipt_path}")
    payload = json.loads(raw.decode("utf-8"))
    if (
        payload.get("AuthorityEffect") != "None"
        or payload.get("schema") != "omega_codex.chalmers.capstone_recertification_receipt.v1"
        or payload.get("status") != "PASS"
    ):
        raise RecertificationError("Invalid header/status in capstone_recertification_receipt.json")
    summary = run_all_checks()
    tracked, receipts = compute_digests()
    if payload.get("tracked_sha256") != tracked:
        raise RecertificationError("tracked_sha256 mismatch in capstone_recertification_receipt.json")
    if payload.get("bound_receipts_sha256") != receipts:
        raise RecertificationError("bound_receipts_sha256 mismatch in capstone_recertification_receipt.json")
    if payload.get("verification_summary") != json.loads(json.dumps(summary)):
        raise RecertificationError("verification_summary mismatch in capstone_recertification_receipt.json")


def write_receipt_atomic(receipt_path: Path) -> None:
    summary = run_all_checks()
    tracked, receipts = compute_digests()
    payload = {
        "AuthorityEffect": "None",
        "schema": "omega_codex.chalmers.capstone_recertification_receipt.v1",
        "status": "PASS",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "command_line": "py -3.12 experiments/chalmers/code/python/verify_capstone_recertification.py --write-receipt",
        "pinned_git_revision": "e62b834471eaa85453fb23fa0e4a9fc5ec48e070",
        "tracked_file_count": len(tracked),
        "tracked_sha256": tracked,
        "bound_receipts_sha256": receipts,
        "verification_summary": summary,
    }
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        newline="\n",
        dir=receipt_path.parent,
        prefix=f".{receipt_path.name}.",
        suffix=".tmp",
        delete=False,
    ) as tmp_f:
        tmp_f.write(json.dumps(payload, indent=2) + "\n")
        tmp_path = Path(tmp_f.name)
    try:
        verify_receipt_file(tmp_path)
        tmp_path.replace(receipt_path)
        verify_receipt_file(receipt_path)
    finally:
        tmp_path.unlink(missing_ok=True)


class CapstoneRecertificationTests(unittest.TestCase):
    def test_01_live_recertification_and_manifest(self) -> None:
        res = run_all_checks()
        self.assertEqual(res["manifest_integrity"]["ledger_claims_matched"], 62)

    def test_02_f02_f03_negative_control_mutants_rejected(self) -> None:
        ledger = (REPO_ROOT / "experiments/chalmers/paper_claim_ledger.md").read_text(encoding="utf-8")
        paper = (REPO_ROOT / "experiments/chalmers/paper.md").read_text(encoding="utf-8")
        lean_readme = (REPO_ROOT / "experiments/chalmers/lean4/README.md").read_text(encoding="utf-8")
        sd_doc = (
            REPO_ROOT / "experiments/chalmers/docs/sustained_witnessed_difference_program.md"
        ).read_text(encoding="utf-8")

        # Mutant A (F02): drop FlatBoard requirement from SD-08B
        m_ledger_f02 = ledger.replace("FlatBoard", "PlaneBoard")
        with self.assertRaises(RecertificationError):
            check_f02_f03_texts(m_ledger_f02, paper, lean_readme, sd_doc)

        # Mutant B (F03a): claim 6 exact angles inside SD-02A
        m_ledger_f03a = ledger.replace(
            "{1, -i, -1, i}", "BAD_PHASES"
        ).replace(
            "`4` exact Gaussian-integer phases", "V^2=cos^2(w*dt/2) at `6` exact angles"
        )
        with self.assertRaises(RecertificationError):
            check_f02_f03_texts(m_ledger_f03a, paper, lean_readme, sd_doc)

        # Mutant C (F03b): hide fixed twoBreidbartOp vs analytic Helstrom split in CH-03
        m_ledger_f03b = ledger.replace("twoBreidbartOp", "genericOperator")
        with self.assertRaises(RecertificationError):
            check_f02_f03_texts(m_ledger_f03b, paper, lean_readme, sd_doc)

    def test_03_synthesis_and_index_mutants_rejected(self) -> None:
        syn = (REPO_ROOT / SYNTHESIS_RELPATH).read_text(encoding="utf-8")
        idxs = {rel: (REPO_ROOT / rel).read_text(encoding="utf-8") for rel in ACTIVE_INDEX_RELPATHS}

        with self.assertRaises(RecertificationError):
            check_synthesis_and_indexes(syn.replace("PR #598", "Done in Worktree"), idxs)
        with self.assertRaises(RecertificationError):
            check_synthesis_and_indexes(
                syn + "\nexplicit `OWE-117` `FirstPersonEncounterTerms`\n", idxs
            )
        with self.assertRaises(RecertificationError):
            check_synthesis_and_indexes(syn, {**idxs, "experiments/chalmers/README.md": "code/rust/src/checks"})
        with self.assertRaises(RecertificationError):
            check_synthesis_and_indexes(syn, {**idxs, "experiments/chalmers/README.md": "292 theorems"})

    def test_04_defeating_control_replays(self) -> None:
        res = run_defeating_control_replays()
        self.assertEqual(res["classical_proper_image_rows"], 4)
        self.assertEqual(res["erased_vs_joint_loop_cost"], [0, 1])
        self.assertEqual(res["action8_central_diff_123"], [0, 0, 4])
        self.assertTrue(res["contractible_chain_multiplicative_curvature_nonzero"])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true", help="Write capstone_recertification_receipt.json")
    parser.add_argument("--verify-receipt", action="store_true", help="Verify capstone_recertification_receipt.json")
    parser.add_argument("--self-test", action="store_true", help="Run unittest suite including negative controls")
    args = parser.parse_args(argv)

    try:
        if args.write_receipt:
            write_receipt_atomic(DEFAULT_RECEIPT_PATH)
            print(f"WROTE {DEFAULT_RECEIPT_PATH.relative_to(REPO_ROOT).as_posix()}")

        if args.self_test:
            suite = unittest.defaultTestLoader.loadTestsFromTestCase(CapstoneRecertificationTests)
            runner = unittest.TextTestRunner(verbosity=2)
            res = runner.run(suite)
            if not res.wasSuccessful():
                return 1

        if args.verify_receipt or (not args.write_receipt and not args.self_test):
            verify_receipt_file(DEFAULT_RECEIPT_PATH)
            print("CAPSTONE_RECERTIFICATION_RECEIPT: PASS")
        elif not args.self_test:
            run_all_checks()

    except RecertificationError as exc:
        sys.stderr.write(f"CAPSTONE RECERTIFICATION FAILED: {exc}\n")
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
