#!/usr/bin/env python3
"""Zero-float capstone contract, F02/F03 semantic-quantifier, and recertification gate.

Standard library only (int, bool, Fraction), deterministic, zero floating-point operations,
zero network calls. Verifies:
  1. Combined claim/term/adapter manifest (`experiments/ana_000_to_chalmers/capstone_manifest.json`)
     62/62 parity with `experiments/ana_000_to_chalmers/paper_claim_ledger.md` and `OWE-117` vs `OWE-11005`.
  2. Surgical `F02` (`SD-08B` `FlatBoard`) and `F03` (`SD-02A` 4-phase vs `SD-02B` 6-angle;
     `CH-03` fixed `twoBreidbartOp` vs analytic Helstrom ceiling) semantic-quantifier scopes,
     with negative-control mutation tests.
  3. Active-index synchronization across `experiments/ana_000_to_chalmers/` and
     `experiments/ana_000_to_chalmers/reviews/Chalmers_ToE_Survival_and_GR_Salvage_Synthesis.md`
     (Slice 3 merged `PR #598`, flattened `code/rust/checks/`, updated `308`/`68` counts).
  4. Exact integer defeating-control replays (4-row classical proper-image table, direct-sum vs
     erased scalar residual, fixed-`w` central variations `(0, 0, 4)` of `action8`, and
     non-flat multiplicative curvature on a contractible chain).
  5. Claim Hygiene, Terms lexicon, LF line-ending, relative-link, and SHA-256 receipt custody.
"""

from __future__ import annotations

import argparse
import copy
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

SCRIPT_PATH = Path(__file__).resolve()
CHALMERS_ROOT = SCRIPT_PATH.parents[2]
REPO_ROOT = SCRIPT_PATH.parents[4]

MANIFEST_RELPATH = "experiments/ana_000_to_chalmers/capstone_manifest.json"
CONTRACT_RELPATH = "experiments/ana_000_to_chalmers/docs/capstone_contract.md"
SYNTHESIS_RELPATH = (
    "experiments/ana_000_to_chalmers/reviews/Chalmers_ToE_Survival_and_GR_Salvage_Synthesis.md"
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
    "experiments/ana_000_to_chalmers/paper.md",
    "experiments/ana_000_to_chalmers/paper_claim_ledger.md",
    "experiments/ana_000_to_chalmers/paper_change_log.md",
    "experiments/ana_000_to_chalmers/README.md",
    "experiments/ana_000_to_chalmers/code/rust/README.md",
    "experiments/ana_000_to_chalmers/lean4/README.md",
    "experiments/ana_000_to_chalmers/reviews/README.md",
    "experiments/ana_000_to_chalmers/docs/monograph_completion_plan.md",
    "experiments/ana_000_to_chalmers/docs/sustained_witnessed_difference_program.md",
    "experiments/ana_000_to_chalmers/docs/Chalmers_condensed.md",
    "experiments/ana_000_to_chalmers/docs/qualia_three_way_verdict.md",
    "experiments/ana_000_to_chalmers/code/python/verify_capstone_recertification.py",
    SYNTHESIS_RELPATH,
    "fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean",
    "fm/lean/Math/WitnessedDifference/JointLorentzianCausalSpinor.lean",
    "experiments/ana_000_to_chalmers/lean4/review/JointConstraintResidual.lean",
    "experiments/ana_000_to_chalmers/lean4/review/CausalPresheafReadout.lean",
    "experiments/ana_000_to_chalmers/lean4/review/ForkCNonCircularIndependence.lean",
)

BOUND_EVIDENCE_RECEIPTS = (
    "experiments/ana_000_to_chalmers/evidence/unified_package_receipt.json",
    "experiments/ana_000_to_chalmers/evidence/unified_lean4_receipt.json",
    "experiments/ana_000_to_chalmers/evidence/survival_lean4_compilation_receipt.json",
    "dag/derivations/08_spine/evidence/lean_receipts/wdp_metric_induced_regge_holonomy_verification.json",
    "dag/derivations/08_spine/evidence/lean_receipts/wdp_joint_lorentzian_causal_spinor_verification.json",
)

ACTIVE_INDEX_RELPATHS = (
    "experiments/ana_000_to_chalmers/README.md",
    "experiments/ana_000_to_chalmers/reviews/README.md",
    "experiments/ana_000_to_chalmers/docs/monograph_completion_plan.md",
    "experiments/ana_000_to_chalmers/docs/sustained_witnessed_difference_program.md",
    "experiments/ana_000_to_chalmers/docs/qualia_three_way_verdict.md",
    "experiments/ana_000_to_chalmers/code/rust/README.md",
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
    if re.search(
        r"`?2[x\u00d7]2`?\s+grids\s+factor\s+as\s+(?:pure\s+)?coboundaries",
        sd08b["statement"],
        flags=re.IGNORECASE,
    ):
        raise RecertificationError("F02 failed: SD-08B makes unguarded 2x2 coboundary claim without FlatBoard")
    if not re.search(
        r"`?2x2`?\s+grids\s+satisfying\s+`?FlatBoard`?\s*\([^)]*zero\s+plaquette\s+cell\s+holonomy[^)]*\)\s+factor\s+as\s+coboundaries",
        sd08b["statement"],
        flags=re.IGNORECASE,
    ):
        raise RecertificationError("F02 failed: SD-08B missing FlatBoard premise on 2x2 coboundary assertion")
    if "thomas_wigner_flat_holonomy_factors_as_pure_coboundary" not in (
        sd08b["statement"] + " " + sd08b["evidence"]
    ):
        raise RecertificationError(
            "F02 failed: SD-08B must cite thomas_wigner_flat_holonomy_factors_as_pure_coboundary"
        )
    if re.search(
        r"`?2[x\u00d7]2`?\s+(?:Wigner|Thomas-Wigner\s+)?(?:grids\s+)?factor\s+as\s+(?:pure\s+)?coboundaries",
        paper_text,
        flags=re.IGNORECASE,
    ) or not re.search(
        r"`?FlatBoard`?-conditional\s+`?2[x\u00d7]2`?\s+Wigner\s+coboundary",
        paper_text,
        flags=re.IGNORECASE,
    ) or "thomas_wigner_flat_holonomy_factors_as_pure_coboundary" not in paper_text:
        raise RecertificationError(
            "F02 failed: paper.md must state FlatBoard-conditional 2x2 Wigner coboundary and cite theorem"
        )
    if re.search(
        r"`?2[x\u00d7]2`?\s+grids\s+factor\s+as\s+(?:pure\s+)?coboundaries",
        lean_readme_text,
        flags=re.IGNORECASE,
    ) or not re.search(
        r"`?FlatBoard`?-conditional\s+`?2[x\u00d7]2`?\s+Thomas-Wigner\s+coboundary",
        lean_readme_text,
        flags=re.IGNORECASE,
    ):
        raise RecertificationError(
            "F02 failed: lean4/README.md must state FlatBoard-conditional 2x2 Thomas-Wigner coboundary"
        )

    sd02a = rows["SD-02A"]
    sd02b = rows["SD-02B"]
    if sd02a["status"] != "LEAN4_CHECKED" or sd02b["status"] != "EXACT_PY_CHECKED":
        raise RecertificationError("SD-02A/B statuses invalid")
    if not re.search(
        r"`?clockVisibilityNum4`?[^;\n]*at\s+the\s+`?4`?\s+exact\s+Gaussian-integer\s+phases\s+`?\{1,\s*-i,\s*-1,\s*i\}`?\s+via\s+`?clock_record_visibility_exact_angles`?",
        sd02a["statement"],
    ) or not re.search(
        r"`?6`?\s+exact\s+angles\s+belong\s+to\s+`?EXACT_PY_CHECKED`?\s+row\s+\[`?SD-02B`?\]",
        sd02a["statement"],
    ):
        raise RecertificationError(
            "F03a failed: SD-02A must restrict clock_record_visibility_exact_angles to 4 phases {1, -i, -1, i} and assign 6 exact angles to SD-02B"
        )
    if re.search(
        r"(?:cos\^2\(w\*dt/2\)|`?clock_record_visibility_exact_angles`?)[^;\n(]*?\bat\s+(?:all\s+)?`?6`?\s+exact\s+angles",
        sd02a["statement"],
        flags=re.IGNORECASE,
    ) or re.search(
        r"\bat\s+(?:all\s+)?`?6`?\s+exact\s+angles\s+(?:via|in)\s+`?clock_record_visibility_exact_angles`?",
        sd02a["statement"],
        flags=re.IGNORECASE,
    ):
        raise RecertificationError(
            "F03a failed: SD-02A pairs Lean clock_record_visibility_exact_angles / cos^2 directly with 6 exact angles"
        )
    if not re.search(
        r"all\s+`?6`?\s+exact\s+angles\s+`?\{0,\s*pi/4,\s*pi/3,\s*pi/2,\s*2pi/3,\s*pi\}`?",
        sd02b["statement"],
    ):
        raise RecertificationError(
            "F03a failed: SD-02B must carry the 6 exact angles scope"
        )
    if not re.search(
        r"`?SD-02A`?\s+Lean\s+`?clock_record_visibility_exact_angles`?[^;\n]*`?4`?\s+exact\s+Gaussian-integer\s+phases\s+`?\{1,\s*-i,\s*-1,\s*i\}`?",
        paper_text,
    ) or not re.search(
        r"`?SD-02B`?[^;\n]*at\s+all\s+`?6`?\s+exact\s+angles\s+`?\{0,\s*pi/4,\s*pi/3,\s*pi/2,\s*2pi/3,\s*pi\}`?",
        paper_text,
    ):
        raise RecertificationError(
            "F03a failed: paper.md must separate 4-phase Lean SD-02A from 6-angle Python SD-02B"
        )
    if not re.search(
        r"`?clock_record_visibility_exact_angles`?[^;\n]*at\s+the\s+`?4`?\s+Gaussian-integer\s+phases\s+`?\{1,\s*-i,\s*-1,\s*i\}`?",
        sd_doc_text,
    ) or not re.search(
        r"`?SD-02B`?\)?\s+checks[^;\n]*all\s+`?6`?\s+exact\s+angles\s+`?\{0,\s*pi/4,\s*pi/3,\s*pi/2,\s*2pi/3,\s*pi\}`?",
        sd_doc_text,
    ):
        raise RecertificationError(
            "F03a failed: sustained_witnessed_difference_program.md must separate 4-phase Lean from 6-angle Python"
        )

    ch03 = rows["CH-03"]
    if ch03["status"] != "LEAN4_CHECKED":
        raise RecertificationError("CH-03 must remain LEAN4_CHECKED")
    if not re.search(
        r"exact\s+attainment[^;\n]*by\s+fixed\s+`?twoBreidbartOp`?",
        ch03["statement"],
    ) or not re.search(
        r"general\s+cut-blind\s+POVM\s+upper\s+bound[^;\n]*separate\s+analytic\s+Helstrom\s+argument[^;\n]*rather\s+than\s+an\s+all-POVM\s+quantifier\s+inside\s+`?GhzBellSeparation\.lean`?",
        ch03["statement"],
    ):
        raise RecertificationError(
            "F03b failed: CH-03 must state fixed twoBreidbartOp attainment and separate analytic Helstrom bound outside GhzBellSeparation.lean"
        )
    if not re.search(
        r"fixed\s+`?twoBreidbartOp`?",
        paper_text,
    ) or not re.search(
        r"separate\s+analytic\s+Helstrom\s+argument[^;\n]*not\s+an\s+all-POVM\s+quantifier\s+inside\s+`?GhzBellSeparation\.lean`?",
        paper_text,
    ):
        raise RecertificationError(
            "F03b failed: paper.md must distinguish fixed twoBreidbartOp attainment from analytic Helstrom"
        )
    if not re.search(
        r"verified\s+in\s+Lean\s+for\s+`?twoBreidbartOp`?,\s+matching\s+the\s+separate\s+analytic\s+Helstrom",
        lean_readme_text,
    ):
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


EXPECTED_GATE_IDS = ("G1", "G2", "G3", "G4", "G5", "G6", "G7", "G8")
ALLOWED_GATE_STATUSES = frozenset(
    {
        "OPEN",
        "PARTIAL",
        "ESTABLISHED_PER_SECTOR",
        "OPEN_UNDERDETERMINATION_SCOPED",
        "REALIZED_ON_T",
        "OBSTRUCTED_ON_T",
    }
)
REQUIRED_ADAPTER_IDS = frozenset(
    {
        "ADAPTER-ENACTED-CARRIER",
        "ADAPTER-SPINOR-BACKREACTION",
        "ADAPTER-RESIDUAL-TO-4D-COMPLEX",
        "ADAPTER-PRESHEAF-TO-METRIC",
        "ADAPTER-FORKC-ENCOUNTER-TERMS",
    }
)


def _require_nonempty_str(obj: dict[str, object], key: str, ctx: str) -> str:
    val = obj.get(key)
    if not isinstance(val, str) or not val.strip():
        raise RecertificationError(f"{ctx} missing non-empty string field {key!r}")
    return val


def _validate_gate_ref_list(raw: object, ctx: str) -> list[str]:
    valid_set = frozenset(EXPECTED_GATE_IDS)
    if not isinstance(raw, list) or not raw:
        raise RecertificationError(f"{ctx} must have non-empty list of gate references")
    seen_refs: set[str] = set()
    out: list[str] = []
    for gid in raw:
        if not isinstance(gid, str) or gid not in valid_set:
            raise RecertificationError(f"{ctx} contains invalid gate reference {gid!r}")
        if gid in seen_refs:
            raise RecertificationError(f"{ctx} contains duplicate gate reference {gid!r}")
        seen_refs.add(gid)
        out.append(gid)
    return out


def check_manifest_integrity(manifest_obj: dict[str, object], ledger_text: str) -> dict[str, object]:
    if not isinstance(manifest_obj, dict):
        raise RecertificationError("manifest root must be a JSON object")
    if manifest_obj.get("AuthorityEffect") != "None":
        raise RecertificationError("manifest AuthorityEffect != 'None'")
    if manifest_obj.get("schema") != "omega_codex.chalmers.capstone_manifest.v1":
        raise RecertificationError("manifest schema mismatch")
    if manifest_obj.get("current_disposition") != "UNRESOLVED":
        raise RecertificationError("current_disposition must be UNRESOLVED")

    counts = manifest_obj.get("estate_counts")
    if not isinstance(counts, dict):
        raise RecertificationError("manifest missing estate_counts object")
    expected_counts = {
        "ledger_rows": 62,
        "standalone_lean_modules": 13,
        "standalone_lean_theorems": 308,
        "zero_float_python_verifiers": 16,
        "python_suites": 20,
        "live_human_or_hardware_trials": 0,
    }
    for ck, cv in expected_counts.items():
        actual = counts.get(ck)
        if isinstance(actual, bool) or actual != cv:
            raise RecertificationError(f"manifest estate_counts[{ck!r}] != {cv} (got {actual!r})")

    gates = manifest_obj.get("capstone_gates")
    if not isinstance(gates, list) or len(gates) != 8:
        raise RecertificationError("capstone_manifest.json must contain 8 gates G1..G8")
    seen_gate_ids: list[str] = []
    for idx, gate in enumerate(gates):
        if not isinstance(gate, dict):
            raise RecertificationError(f"capstone_gates[{idx}] must be an object, got {type(gate).__name__}")
        gid = _require_nonempty_str(gate, "id", f"capstone_gates[{idx}]")
        _require_nonempty_str(gate, "title", f"capstone_gates[{gid}]")
        gstatus = _require_nonempty_str(gate, "status", f"capstone_gates[{gid}]")
        if gstatus not in ALLOWED_GATE_STATUSES:
            raise RecertificationError(f"capstone_gates[{gid}] invalid status {gstatus!r}")
        _require_nonempty_str(gate, "required_evidence", f"capstone_gates[{gid}]")
        _require_nonempty_str(gate, "defeating_control", f"capstone_gates[{gid}]")
        if gid in seen_gate_ids:
            raise RecertificationError(f"Duplicate capstone gate ID: {gid}")
        seen_gate_ids.append(gid)
    if tuple(seen_gate_ids) != EXPECTED_GATE_IDS:
        raise RecertificationError(
            f"capstone_gates IDs must be {list(EXPECTED_GATE_IDS)}, got {seen_gate_ids}"
        )

    adapters = manifest_obj.get("missing_adapters")
    if not isinstance(adapters, list) or not adapters:
        raise RecertificationError("capstone_manifest.json must contain non-empty missing_adapters list")
    seen_adapters: set[str] = set()
    for idx, adapter in enumerate(adapters):
        if not isinstance(adapter, dict):
            raise RecertificationError(f"missing_adapters[{idx}] must be an object")
        aid = _require_nonempty_str(adapter, "id", f"missing_adapters[{idx}]")
        if aid in seen_adapters:
            raise RecertificationError(f"Duplicate missing_adapter ID: {aid}")
        seen_adapters.add(aid)
        _require_nonempty_str(adapter, "from", f"missing_adapters[{aid}]")
        _require_nonempty_str(adapter, "to", f"missing_adapters[{aid}]")
        _require_nonempty_str(adapter, "gap", f"missing_adapters[{aid}]")
        _validate_gate_ref_list(adapter.get("target_gates"), f"missing_adapters[{aid}].target_gates")
    missing_req_adapters = sorted(REQUIRED_ADAPTER_IDS - seen_adapters)
    if missing_req_adapters:
        raise RecertificationError(f"Missing required adapter records: {missing_req_adapters}")

    promoted = manifest_obj.get("promoted_mainline_nodes")
    if not isinstance(promoted, list) or len(promoted) != 9:
        raise RecertificationError("capstone_manifest.json must contain 9 promoted mainline DER nodes")
    seen_promoted: set[str] = set()
    for idx, entry in enumerate(promoted):
        if not isinstance(entry, dict):
            raise RecertificationError(f"promoted_mainline_nodes[{idx}] must be an object")
        nid = _require_nonempty_str(entry, "id", f"promoted_mainline_nodes[{idx}]")
        if nid in seen_promoted:
            raise RecertificationError(f"Duplicate promoted_mainline_nodes ID: {nid}")
        seen_promoted.add(nid)
        lean_rel = _require_nonempty_str(entry, "lean_file", f"promoted_mainline_nodes[{nid}]")
        rcpt_rel = _require_nonempty_str(entry, "receipt", f"promoted_mainline_nodes[{nid}]")
        if not (REPO_ROOT / lean_rel).is_file():
            raise RecertificationError(f"Missing mainline Lean file: {lean_rel}")
        if not (REPO_ROOT / rcpt_rel).is_file():
            raise RecertificationError(f"Missing mainline receipt: {rcpt_rel}")
        rust_p = entry.get("rust_test")
        if rust_p is not None:
            if not isinstance(rust_p, str) or not rust_p.strip() or not (REPO_ROOT / rust_p).is_file():
                raise RecertificationError(f"Missing mainline Rust test: {rust_p!r}")
        _validate_gate_ref_list(entry.get("capstone_gates"), f"promoted_mainline_nodes[{nid}].capstone_gates")

    disamb = manifest_obj.get("obligation_disambiguation")
    if not isinstance(disamb, dict):
        raise RecertificationError("Missing obligation_disambiguation in manifest")
    owe117 = disamb.get("OWE-117", {})
    if not isinstance(owe117, dict) or owe117.get("holds_on") != ["external_witness_selD"] or owe117.get("distinct_from_fork_c") is not True:
        raise RecertificationError("Manifest OWE-117 disambiguation invalid")
    if "OWE-11005" not in disamb or "OWE-10710" not in disamb or "OWE-10711" not in disamb:
        raise RecertificationError("Manifest missing OWE-11005, OWE-10710, or OWE-10711")

    rows = parse_ledger_rows(ledger_text)
    manifest_claims = manifest_obj.get("ledger_claims")
    if not isinstance(manifest_claims, list) or len(manifest_claims) != 62:
        raise RecertificationError("manifest ledger_claims must contain 62 rows")
    seen: set[str] = set()
    for idx, mc in enumerate(manifest_claims):
        if not isinstance(mc, dict):
            raise RecertificationError(f"ledger_claims[{idx}] must be an object")
        cid = _require_nonempty_str(mc, "id", f"ledger_claims[{idx}]")
        if cid in seen or cid not in rows:
            raise RecertificationError(f"Invalid/duplicate claim ID in manifest: {cid}")
        row = rows[cid]
        if mc.get("anchor") != row["anchor"]:
            raise RecertificationError(f"Anchor mismatch for {cid} between manifest and ledger")
        if mc.get("status") != row["status"]:
            raise RecertificationError(f"Status mismatch for {cid} between manifest and ledger")
        if mc.get("verification_tier") != row["status"]:
            raise RecertificationError(f"verification_tier mismatch for {cid} (expected {row['status']!r}, got {mc.get('verification_tier')!r})")
        ev = _require_nonempty_str(mc, "evidence", f"ledger_claims[{cid}]")
        if ev != row["evidence"]:
            raise RecertificationError(f"Evidence mismatch for {cid} between manifest and ledger")
        df = _require_nonempty_str(mc, "defeater", f"ledger_claims[{cid}]")
        if df != row["defeater"]:
            raise RecertificationError(f"Defeater mismatch for {cid} between manifest and ledger")
        if "statement_summary" in mc:
            raise RecertificationError(f"Deprecated truncated statement_summary present on {cid}")
        stmt = _require_nonempty_str(mc, "statement", f"ledger_claims[{cid}]")
        if stmt != row["statement"]:
            raise RecertificationError(f"Full statement mismatch/truncation for {cid} between manifest and ledger")
        _validate_gate_ref_list(mc.get("capstone_gates"), f"ledger_claims[{cid}].capstone_gates")
        seen.add(cid)

    return {
        "gate_count": len(gates),
        "adapter_count": len(adapters),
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
    ledger_text = (REPO_ROOT / "experiments/ana_000_to_chalmers/paper_claim_ledger.md").read_text(encoding="utf-8")
    paper_text = (REPO_ROOT / "experiments/ana_000_to_chalmers/paper.md").read_text(encoding="utf-8")
    lean_readme_text = (REPO_ROOT / "experiments/ana_000_to_chalmers/lean4/README.md").read_text(encoding="utf-8")
    sd_doc_text = (
        REPO_ROOT / "experiments/ana_000_to_chalmers/docs/sustained_witnessed_difference_program.md"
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


def compute_digests(repo_root: Path = REPO_ROOT) -> tuple[dict[str, str], dict[str, str]]:
    tracked: dict[str, str] = {}
    for rel in TRACKED_RECERTIFICATION_FILES:
        p = repo_root / rel
        if not p.is_file():
            raise RecertificationError(f"Missing tracked recertification file: {rel}")
        tracked[rel] = sha256_file(p)
    receipts: dict[str, str] = {}
    for rel in BOUND_EVIDENCE_RECEIPTS:
        p = repo_root / rel
        if not p.is_file():
            raise RecertificationError(f"Missing bound evidence receipt: {rel}")
        receipts[rel] = sha256_file(p)
    return tracked, receipts


def verify_receipt_payload_file(
    receipt_path: Path,
    expected_summary: dict[str, object],
    expected_tracked: dict[str, str],
    expected_receipts: dict[str, str],
) -> None:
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
    if payload.get("tracked_file_count") != len(expected_tracked):
        raise RecertificationError("tracked_file_count mismatch in capstone_recertification_receipt.json")
    if payload.get("tracked_sha256") != expected_tracked:
        raise RecertificationError("tracked_sha256 mismatch in capstone_recertification_receipt.json")
    if payload.get("bound_receipts_sha256") != expected_receipts:
        raise RecertificationError("bound_receipts_sha256 mismatch in capstone_recertification_receipt.json")
    if payload.get("verification_summary") != json.loads(json.dumps(expected_summary)):
        raise RecertificationError("verification_summary mismatch in capstone_recertification_receipt.json")


def verify_receipt_file(receipt_path: Path) -> None:
    summary = run_all_checks()
    tracked, receipts = compute_digests()
    verify_receipt_payload_file(receipt_path, summary, tracked, receipts)


def write_receipt_atomic(receipt_path: Path) -> None:
    raise RecertificationError(
        "Refusing to mint a PASS. "
        "evidence/capstone_recertification_receipt.json is the 2026-11-29 historical "
        "receipt for experiments/chalmers at e62b834471eaa85453fb23fa0e4a9fc5ec48e070. "
        "It is not current verification of experiments/ana_000_to_chalmers."
    )
    summary = run_all_checks()
    tracked, receipts = compute_digests()
    payload = {
        "AuthorityEffect": "None",
        "schema": "omega_codex.chalmers.capstone_recertification_receipt.v1",
        "status": "PASS",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "command_line": "py -3.12 experiments/ana_000_to_chalmers/code/python/verify_capstone_recertification.py --write-receipt",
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
        ledger = (REPO_ROOT / "experiments/ana_000_to_chalmers/paper_claim_ledger.md").read_text(encoding="utf-8")
        paper = (REPO_ROOT / "experiments/ana_000_to_chalmers/paper.md").read_text(encoding="utf-8")
        lean_readme = (REPO_ROOT / "experiments/ana_000_to_chalmers/lean4/README.md").read_text(encoding="utf-8")
        sd_doc = (
            REPO_ROOT / "experiments/ana_000_to_chalmers/docs/sustained_witnessed_difference_program.md"
        ).read_text(encoding="utf-8")

        # Mutant A (F02): drop FlatBoard premise from the coboundary assertion while keeping heading & theorem name intact
        m_ledger_f02 = ledger.replace(
            "`2x2` grids satisfying `FlatBoard` (zero plaquette cell holonomy across every cell) factor as coboundaries",
            "`2x2` grids factor as coboundaries",
        )
        self.assertNotEqual(m_ledger_f02, ledger)
        self.assertIn("FlatBoard", m_ledger_f02)
        with self.assertRaises(RecertificationError):
            check_f02_f03_texts(m_ledger_f02, paper, lean_readme, sd_doc)

        # Mutant B (F03a): weaken SD-02A to 6 exact angles via clock_record_visibility_exact_angles while keeping {1, -i, -1, i} in defeater
        m_ledger_f03a = ledger.replace(
            "at the `4` exact Gaussian-integer phases `{1, -i, -1, i}` via `clock_record_visibility_exact_angles`",
            "at `6` exact angles via `clock_record_visibility_exact_angles`",
        )
        self.assertNotEqual(m_ledger_f03a, ledger)
        with self.assertRaises(RecertificationError):
            check_f02_f03_texts(m_ledger_f03a, paper, lean_readme, sd_doc)

        # Mutant C (F03b): delete the negative all-POVM boundary clause in CH-03 while keeping both header tokens
        m_ledger_f03b = ledger.replace(
            "rather than an all-POVM quantifier inside `GhzBellSeparation.lean`",
            "inside `GhzBellSeparation.lean`",
        )
        self.assertNotEqual(m_ledger_f03b, ledger)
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
            check_synthesis_and_indexes(syn, {**idxs, "experiments/ana_000_to_chalmers/README.md": "code/rust/src/checks"})
        with self.assertRaises(RecertificationError):
            check_synthesis_and_indexes(syn, {**idxs, "experiments/ana_000_to_chalmers/README.md": "292 theorems"})

    def test_04_defeating_control_replays(self) -> None:
        res = run_defeating_control_replays()
        self.assertEqual(res["classical_proper_image_rows"], 4)
        self.assertEqual(res["erased_vs_joint_loop_cost"], [0, 1])
        self.assertEqual(res["action8_central_diff_123"], [0, 0, 4])
        self.assertTrue(res["contractible_chain_multiplicative_curvature_nonzero"])

    def test_05_manifest_schema_and_parity_mutants_rejected(self) -> None:
        ledger = (REPO_ROOT / "experiments/ana_000_to_chalmers/paper_claim_ledger.md").read_text(encoding="utf-8")
        base = json.loads((REPO_ROOT / MANIFEST_RELPATH).read_text(encoding="utf-8"))

        # 1. Null gates array
        m_null_gates = copy.deepcopy(base)
        m_null_gates["capstone_gates"] = [None] * 8
        with self.assertRaises(RecertificationError):
            check_manifest_integrity(m_null_gates, ledger)

        # 2. Duplicate G1 replacing G2
        m_dup_gate = copy.deepcopy(base)
        m_dup_gate["capstone_gates"][1]["id"] = "G1"
        with self.assertRaises(RecertificationError):
            check_manifest_integrity(m_dup_gate, ledger)

        # 3. Empty missing_adapters
        m_empty_adapters = copy.deepcopy(base)
        m_empty_adapters["missing_adapters"] = []
        with self.assertRaises(RecertificationError):
            check_manifest_integrity(m_empty_adapters, ledger)

        # 4. Individual claim parity and gate-reference corruptions on CH-01 and CH-03
        for mutator in (
            lambda c: c.update({"verification_tier": "LEAN4_CHECKED"}),
            lambda c: c.update({"evidence": ""}),
            lambda c: c.update({"defeater": ""}),
            lambda c: c.update({"capstone_gates": ["G99"]}),
            lambda c: c.update({"statement": c["statement"][:40]}),
        ):
            m_claim = copy.deepcopy(base)
            ch01 = next(item for item in m_claim["ledger_claims"] if item["id"] == "CH-01")
            mutator(ch01)
            with self.assertRaises(RecertificationError):
                check_manifest_integrity(m_claim, ledger)

        # 5. Promoted mainline node invalid gate reference
        m_node = copy.deepcopy(base)
        m_node["promoted_mainline_nodes"][0]["capstone_gates"] = ["G99"]
        with self.assertRaises(RecertificationError):
            check_manifest_integrity(m_node, ledger)

    def test_06_receipt_tamper_mutants_rejected(self) -> None:
        summary = {"synthetic_check": True, "gate_count": 8}
        synthetic_tracked = {
            rel: hashlib.sha256(f"tracked:{rel}".encode("utf-8")).hexdigest()
            for rel in TRACKED_RECERTIFICATION_FILES
        }
        synthetic_receipts = {
            rel: hashlib.sha256(f"receipt:{rel}".encode("utf-8")).hexdigest()
            for rel in BOUND_EVIDENCE_RECEIPTS
        }
        base_payload = {
            "AuthorityEffect": "None",
            "schema": "omega_codex.chalmers.capstone_recertification_receipt.v1",
            "status": "PASS",
            "generated_at_utc": "2026-11-27T00:00:00Z",
            "command_line": "py -3.12 experiments/ana_000_to_chalmers/code/python/verify_capstone_recertification.py --write-receipt",
            "pinned_git_revision": "e62b834471eaa85453fb23fa0e4a9fc5ec48e070",
            "tracked_file_count": len(synthetic_tracked),
            "tracked_sha256": synthetic_tracked,
            "bound_receipts_sha256": synthetic_receipts,
            "verification_summary": summary,
        }
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_root = Path(tmpdir)
            good_p = tmp_root / "good_receipt.json"
            good_p.write_text(json.dumps(base_payload, indent=2) + "\n", encoding="utf-8", newline="\n")
            verify_receipt_payload_file(good_p, summary, synthetic_tracked, synthetic_receipts)

            bad_status = copy.deepcopy(base_payload)
            bad_status["status"] = "FAIL"
            bad_status_p = tmp_root / "bad_status.json"
            bad_status_p.write_text(json.dumps(bad_status, indent=2) + "\n", encoding="utf-8", newline="\n")
            with self.assertRaises(RecertificationError):
                verify_receipt_payload_file(bad_status_p, summary, synthetic_tracked, synthetic_receipts)

            bad_hash = copy.deepcopy(base_payload)
            orig = bad_hash["tracked_sha256"]["fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean"]
            flipped = ("1" if orig[0] != "1" else "2") + orig[1:]
            bad_hash["tracked_sha256"]["fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean"] = flipped
            bad_hash_p = tmp_root / "bad_hash.json"
            bad_hash_p.write_text(json.dumps(bad_hash, indent=2) + "\n", encoding="utf-8", newline="\n")
            with self.assertRaises(RecertificationError):
                verify_receipt_payload_file(bad_hash_p, summary, synthetic_tracked, synthetic_receipts)

            bad_bound = copy.deepcopy(base_payload)
            orig_b = bad_bound["bound_receipts_sha256"]["experiments/ana_000_to_chalmers/evidence/unified_package_receipt.json"]
            flipped_b = ("1" if orig_b[0] != "1" else "2") + orig_b[1:]
            bad_bound["bound_receipts_sha256"]["experiments/ana_000_to_chalmers/evidence/unified_package_receipt.json"] = flipped_b
            bad_bound_p = tmp_root / "bad_bound.json"
            bad_bound_p.write_text(json.dumps(bad_bound, indent=2) + "\n", encoding="utf-8", newline="\n")
            with self.assertRaises(RecertificationError):
                verify_receipt_payload_file(bad_bound_p, summary, synthetic_tracked, synthetic_receipts)

            crlf_p = tmp_root / "crlf_receipt.json"
            crlf_p.write_bytes((json.dumps(base_payload, indent=2) + "\n").replace("\n", "\r\n").encode("utf-8"))
            with self.assertRaises(RecertificationError):
                verify_receipt_payload_file(crlf_p, summary, synthetic_tracked, synthetic_receipts)

    def test_07_initialization_regression_without_outer_package_receipt(self) -> None:
        self.assertNotIn("experiments/ana_000_to_chalmers/evidence/unified_package_receipt.json", TRACKED_RECERTIFICATION_FILES)
        self.assertNotIn("experiments/ana_000_to_chalmers/evidence/unified_package_receipt.json", HYGIENE_SCANNED_FILES)
        summary = run_all_checks()
        self.assertEqual(summary["manifest_integrity"]["gate_count"], 8)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_root = Path(tmpdir)
            for rel in TRACKED_RECERTIFICATION_FILES:
                p = tmp_root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("stub\n", encoding="utf-8", newline="\n")
            for rel in BOUND_EVIDENCE_RECEIPTS:
                if rel == "experiments/ana_000_to_chalmers/evidence/unified_package_receipt.json":
                    continue
                p = tmp_root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("{}\n", encoding="utf-8", newline="\n")
            with self.assertRaises(RecertificationError):
                compute_digests(repo_root=tmp_root)

            cup_path = SCRIPT_PATH.parent / "check_unified_package.py"
            spec = importlib.util.spec_from_file_location("_cup_init_test", cup_path)
            assert spec is not None and spec.loader is not None
            cup_mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(cup_mod)

            out_receipt = tmp_root / "fresh_dir" / "unified_package_receipt.json"
            self.assertFalse(out_receipt.exists())
            sample_tracked = {"experiments/ana_000_to_chalmers/paper.md": hashlib.sha256(b"paper").hexdigest()}
            sample_summary = {"python_suites_count": 20}
            sample_payload = {
                "AuthorityEffect": "None",
                "schema": "omega_codex.chalmers.unified_package_receipt.v1",
                "status": "PASS",
                "generated_at_utc": "2026-11-27T00:00:00Z",
                "command_line": "py -3.12 experiments/ana_000_to_chalmers/code/python/check_unified_package.py --write-receipt",
                "git_commit": "e62b834471eaa85453fb23fa0e4a9fc5ec48e070",
                "python_version": "3.12.0",
                "verify_history_checked": False,
                "tracked_file_count": len(sample_tracked),
                "tracked_sha256": sample_tracked,
                "verification_summary": sample_summary,
            }
            cup_mod.write_package_receipt_atomic(out_receipt, sample_payload, sample_tracked, sample_summary)
            self.assertTrue(out_receipt.is_file())
            cup_mod.verify_package_receipt_file(out_receipt, sample_tracked, sample_summary)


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

        if args.verify_receipt:
            raise RecertificationError(
                "The stored receipt is historical for experiments/chalmers at "
                "e62b834471eaa85453fb23fa0e4a9fc5ec48e070. It is not current "
                "verification of experiments/ana_000_to_chalmers."
            )
        if not args.write_receipt and not args.self_test:
            summary = run_all_checks()
            disposition = summary["manifest_integrity"]["current_disposition"]
            print(f"CAPSTONE_LIVE_CHECKS: {disposition}")
            print(
                "HISTORICAL_RECEIPT_NOT_CURRENT: "
                "evidence/capstone_recertification_receipt.json "
                "pinned e62b834471eaa85453fb23fa0e4a9fc5ec48e070"
            )

    except RecertificationError as exc:
        sys.stderr.write(f"CAPSTONE RECERTIFICATION FAILED: {exc}\n")
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
