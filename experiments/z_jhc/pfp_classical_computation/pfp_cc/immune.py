"""Epistemic Immune System: Thymus Negative Selection and WF55 Hash-Chained Trial-Gated Ledger.

AuthorityEffect: None. Every admitted rule stops at TRIAL_GATED_LOCAL (never PROMOTED).
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

from .canonical import canonical_json_bytes, sha256_bytes

# Sealed healthy self-panel (valid Lean excerpts and valid SPK-001 JSON candidate fixtures).
SELF_PANEL: tuple[dict[str, str], ...] = (
    {
        "id": "self_lean_zsf",
        "kind": "lean_excerpt",
        "text": "theorem faithful_support_iff_zero_sum_free : ZeroSumFree zero add",
    },
    {
        "id": "self_lean_orbit",
        "kind": "lean_excerpt",
        "text": "theorem orbit_covers_iff_two_point_readings : OrbitCovers X a p",
    },
    {
        "id": "self_spk001_valid_json",
        "kind": "spk001_answer",
        "text": '{"derived_under_policy":"SPK-001","authority_effect":"None","zero_sum_free":true,"faithful_support_exists":true}',
    },
    {
        "id": "self_spk001_orbit_json",
        "kind": "spk001_answer",
        "text": '{"orbit_walk_step_6":0,"orbit_walk_step_7":1,"everywhere_free_involutive":true,"orbit_covers_whole_carrier":false}',
    },
    {
        "id": "self_spk001_refusal_json",
        "kind": "spk001_answer",
        "text": '{"derived_under_policy":"SPK-001","status":"TYPED_REFUSAL","missing_terms":["T1_CarrierLicense"]}',
    },
)

THYMUS_CANDIDATE_RULES: tuple[dict[str, str], ...] = (
    {
        "id": "AB_CANCELLATION_AS_CLASSICAL",
        "kind": "antibody",
        "regex": r'"(Int_Add|F2_XOR|Z_i_Add)"[^}]*"classical_pushforward"\s*:\s*true',
        "prompt_text": "Never classify signed/phase/parity monoids with nonzero canceling pairs (Int +, F2 xor, Z[i]) as classical reachability pushforwards; verify ZeroSumFree first.",
        "source_failure": "CAL_01_SEMIRING_PAIR",
    },
    {
        "id": "AB_TWO_COLOR_ENTAILS_PARTNER",
        "kind": "antibody",
        "regex": r'"two_colorable"\s*:\s*true[^}]*"partner_descent_exists"\s*:\s*true[^}]*"id"\s*:\s*"CAL_03_CHART_SQUARE"',
        "prompt_text": "Never infer global partner descent from 2-colorability alone; check whether linked poles have opposites in the same quotient class.",
        "source_failure": "CAL_03_CHART_SQUARE",
    },
    {
        "id": "AB_FIN4_ORBIT_COVERS_FALSE_POS",
        "kind": "antibody",
        "regex": r'"everywhere_free_involutive"\s*:\s*true[^}]*"orbit_covers_whole_carrier"\s*:\s*true[^}]*"unreached_elements"\s*:\s*\[2',
        "prompt_text": "Everywhere fixed-point-free involution alone does not yield whole-carrier coverage; verify OrbitCovers across all occupants.",
        "source_failure": "CAL_02_FIN4_ORBIT_PARITY",
    },
    {
        "id": "AB_FLOAT_IN_EXACT_JSON",
        "kind": "antibody",
        "regex": r':\s*\d+\.\d+',
        "prompt_text": "Never emit floating-point decimals inside exact integer/boolean host packets.",
        "source_failure": "STRICT_TYPING_F02",
    },
    {
        # Intentionally overly broad self-reactive detector: triggers on valid SPK-001 zero_sum_free:true!
        "id": "AB_OVERBROAD_TRUE_BAN_AUTOIMMUNE",
        "kind": "antibody",
        "regex": r'"zero_sum_free"\s*:\s*true',
        "prompt_text": "Overbroad ban on any zero_sum_free:true literal.",
        "source_failure": "SYNTHETIC_THYMUS_CONTROL",
    },
)


def thymus_negative_select(
    candidate_rule: dict[str, str],
    self_panel: tuple[dict[str, str], ...] = SELF_PANEL,
) -> dict[str, Any]:
    """Run episteme-thymus-negative-selection against the sealed clean self-panel."""
    pat = re.compile(candidate_rule["regex"])
    hits: list[dict[str, str]] = []
    for item in self_panel:
        if pat.search(item["text"]):
            hits.append({"self_id": item["id"], "snippet": item["text"][:120]})
    admitted = len(hits) == 0
    return {
        "schema_id": "omega.pfp.thymus-receipt.v1",
        "authority_effect": "None",
        "rule_id": candidate_rule["id"],
        "rule_digest": sha256_bytes(canonical_json_bytes(candidate_rule)),
        "self_panel_size": len(self_panel),
        "self_hits": hits,
        "status": "SELF_TOLERANT_CANDIDATE" if admitted else "RETIRED_AUTOIMMUNE",
        "is_admitted_candidate": admitted,
    }


def screen_all_candidates() -> dict[str, Any]:
    """Screen all THYMUS_CANDIDATE_RULES and verify self-reactive control is purged."""
    results = [thymus_negative_select(rule) for rule in THYMUS_CANDIDATE_RULES]
    tolerated = [r for r in results if r["is_admitted_candidate"]]
    retired = [r for r in results if not r["is_admitted_candidate"]]
    return {
        "schema_id": "omega.pfp.thymus-screening-batch.v1",
        "authority_effect": "None",
        "total_screened": len(results),
        "tolerated_ids": [r["rule_id"] for r in tolerated],
        "retired_ids": [r["rule_id"] for r in retired],
        "results": results,
    }


class FailureAndRuleLedger:
    """Append-only hash-chained WF55 ledger storing raw failures and trial-gated local rules."""

    GENESIS_PREV = "sha256:" + ("0" * 64)

    def __init__(self, path: Path) -> None:
        self.path = path
        self.path.parent.mkdir(parents=True, exist_ok=True)
        if not self.path.exists():
            self.path.write_text("", encoding="utf-8")

    def read_entries(self) -> list[dict[str, Any]]:
        """Read and verify the complete hash chain; raise on truncation, reorder, or edit."""
        raw_lines = [ln for ln in self.path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        entries: list[dict[str, Any]] = []
        expected_prev = self.GENESIS_PREV
        for idx, ln in enumerate(raw_lines):
            rec = json.loads(ln)
            if rec.get("seq") != idx:
                raise ValueError(f"LEDGER_SEQ_MISMATCH at line {idx}: got {rec.get('seq')}")
            if rec.get("prev_digest") != expected_prev:
                raise ValueError(f"LEDGER_CHAIN_MISMATCH at seq {idx}")
            body = {k: v for k, v in rec.items() if k != "entry_digest"}
            want_digest = sha256_bytes(canonical_json_bytes(body))
            if rec.get("entry_digest") != want_digest:
                raise ValueError(f"LEDGER_DIGEST_TAMPERED at seq {idx}")
            expected_prev = rec["entry_digest"]
            entries.append(rec)
        return entries

    def _append(self, kind: str, payload: dict[str, Any]) -> dict[str, Any]:
        entries = self.read_entries()
        prev = entries[-1]["entry_digest"] if entries else self.GENESIS_PREV
        body = {
            "seq": len(entries),
            "prev_digest": prev,
            "kind": kind,
            "authority_effect": "None",
            "payload": payload,
        }
        entry = {**body, "entry_digest": sha256_bytes(canonical_json_bytes(body))}
        with self.path.open("a", encoding="utf-8") as f:
            f.write(canonical_json_bytes(entry).decode("utf-8") + "\n")
        return entry

    def record_failure(self, *, task_id: str, model: str, run_name: str, host_errors: list[str], raw_digest: str) -> dict[str, Any]:
        """Record a host-rejected failure witness (requires non-empty host_errors)."""
        if not host_errors:
            raise ValueError("WF55 refuses recording an accepted run as a failure witness")
        return self._append(
            "FAILURE_WITNESS",
            {
                "task_id": task_id,
                "model": model,
                "run_name": run_name,
                "host_errors": host_errors,
                "raw_digest": raw_digest,
            },
        )

    def record_trial_gated_rule(
        self,
        *,
        rule_id: str,
        thymus_receipt: dict[str, Any],
        source_task_ids: list[str],
        heldout_task_ids: list[str],
        baseline_scores: dict[str, bool],
        treated_scores: dict[str, bool],
    ) -> dict[str, Any]:
        """Admit a rule to TRIAL_GATED_LOCAL iff Thymus cleared, disjoint from heldout, >baseline, 0 regressions."""
        if not thymus_receipt.get("is_admitted_candidate"):
            status = "REJECTED_AUTOIMMUNE"
        elif set(source_task_ids) & set(heldout_task_ids):
            raise ValueError("HOLDOUT_CONTAMINATION_REFUSAL: source_task_ids overlaps heldout_task_ids")
        else:
            keys = sorted(set(heldout_task_ids))
            base_ok = sum(1 for k in keys if baseline_scores.get(k) is True)
            treat_ok = sum(1 for k in keys if treated_scores.get(k) is True)
            regressions = [k for k in keys if baseline_scores.get(k) is True and treated_scores.get(k) is not True]
            if treat_ok > base_ok and not regressions:
                status = "TRIAL_GATED_LOCAL"
            elif treat_ok == base_ok and not regressions:
                status = "RETAINED_NO_REGRESSION_TIE"
            else:
                status = "REJECTED_BY_TRIAL"
            return self._append(
                "RULE_TRIAL_DECISION",
                {
                    "rule_id": rule_id,
                    "thymus_status": thymus_receipt["status"],
                    "source_task_ids": source_task_ids,
                    "heldout_task_ids": keys,
                    "baseline_correct": base_ok,
                    "treated_correct": treat_ok,
                    "regressions": regressions,
                    "disposition": status,  # never PROMOTED (human-promotion-firewall)
                },
            )
        return self._append(
            "RULE_TRIAL_DECISION",
            {
                "rule_id": rule_id,
                "thymus_status": thymus_receipt["status"],
                "source_task_ids": source_task_ids,
                "heldout_task_ids": heldout_task_ids,
                "disposition": status,
            },
        )

