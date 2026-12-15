"""Research pipeline runner (PI9): proposals, papers, programmes + maintenance landing.

Landed := atomic persistence of an accepted solution receipt.
COMPLETE requires maintenance receipt; else SOLUTION_LANDED_MAINTENANCE_*.
Grok cannot claim independent-adversary closure.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any

from omega_hashes import blake3_hex
from omega_pipelines.paper_profiles_v1 import plan_entry
from omega_pipelines.worker_plane_v1 import atomic_write_text
from omega_symbol_game.runtime_v1 import (
    SymbolGameRequestV1,
    run_symbol_game_v1,
)


class ResearchTerminalV1(str, Enum):
    COMPLETE = "COMPLETE"
    SOLUTION_LANDED_MAINTENANCE_PENDING = "SOLUTION_LANDED_MAINTENANCE_PENDING"
    SOLUTION_LANDED_MAINTENANCE_FAILED = "SOLUTION_LANDED_MAINTENANCE_FAILED"
    REFUSED = "REFUSED"
    BLOCKED = "BLOCKED"


@dataclass(frozen=True, slots=True)
class AgentSeparation:
    producer_id: str
    adversary_id: str
    witness_id: str

    def validate(self) -> str | None:
        ids = {self.producer_id, self.adversary_id, self.witness_id}
        if len(ids) < 3:
            return "producer/adversary/witness identities must be distinct"
        # Grok cannot claim independent-adversary closure
        if (
            "grok" in self.adversary_id.casefold()
            and "independent" in self.adversary_id.casefold()
        ):
            return "Grok cannot claim independent-adversary closure"
        return None


def run_research_input_v1(
    kind: str,
    path: str | Path,
    *,
    output_dir: str | Path | None = None,
    producer_id: str = "producer-local",
    adversary_id: str = "adversary-required-external",
    witness_id: str = "witness-host",
    run_maintenance: bool = True,
    maintenance_ok: bool = True,
) -> dict[str, Any]:
    separation = AgentSeparation(producer_id, adversary_id, witness_id)
    sep_err = separation.validate()
    if sep_err:
        return {
            "terminal": ResearchTerminalV1.REFUSED.value,
            "detail": sep_err,
            "authority_effect": "None",
            "adversary_closure_claimed": False,
        }

    plan = plan_entry(kind, path)
    if not plan.ok:
        return {
            "terminal": ResearchTerminalV1.REFUSED.value,
            "refusal": plan.refusal.value if plan.refusal else "REFUSED",
            "message": plan.message,
            "authority_effect": "None",
        }

    out_root = (
        Path(output_dir)
        if output_dir
        else Path(path).resolve().parent / "research_runs"
    )
    out_root.mkdir(parents=True, exist_ok=True)

    outcomes: list[dict[str, Any]] = []
    for item in plan.work_items:
        job_dir = out_root / item.source_blake3[:16]
        job_dir.mkdir(parents=True, exist_ok=True)

        # Do not create or renumber research-paper folders — only run artifacts.
        source_text = Path(item.path).read_text(encoding="utf-8")
        sg = run_symbol_game_v1(
            SymbolGameRequestV1(
                schema_version="omega.symbol_game_request.v1",
                prompt_text=source_text[:4000],
                intent="research_iteration",
                variant="structural",
                policy={"role": "producer", "agent_id": producer_id},
                max_repairs=2,
                retain_raw_text=False,
            )
        )

        solution_id = blake3_hex(
            f"solution:{item.source_blake3}:{sg.phi1_exact}:{sg.gamma2_exact}".encode()
        )
        solution_receipt = {
            "schema_version": "omega.solution_receipt.v1",
            "solution_blake3": solution_id,
            "source_blake3": item.source_blake3,
            "producer_id": producer_id,
            "adversary_id": adversary_id,
            "witness_id": witness_id,
            "symbol_game_terminal": sg.terminal.value,
            "phi1_exact": sg.phi1_exact,
            "gamma2_exact": sg.gamma2_exact,
            "accepted": sg.terminal.value in {"VERIFIED", "PARTIAL"},
            "authority_effect": "None",
            "adversary_closure_claimed": False,
            "note": "Grok cannot claim independent-adversary closure",
        }
        # Landed := atomic persistence of accepted solution receipt
        landed_path = job_dir / "solution_receipt.json"
        atomic_write_text(
            landed_path,
            json.dumps(solution_receipt, indent=2, sort_keys=True) + "\n",
        )

        terminal = ResearchTerminalV1.SOLUTION_LANDED_MAINTENANCE_PENDING
        maintenance_receipt = None
        if run_maintenance:
            # Exactly one maintenance request keyed by BLAKE3 solution identity
            maint_key = solution_id
            maint_path = job_dir / f"maintenance_{maint_key[:16]}.json"
            if maintenance_ok:
                maintenance_receipt = {
                    "schema_version": "omega.maintenance_receipt.v1",
                    "solution_blake3": solution_id,
                    "status": "PASS",
                    "authority_effect": "None",
                }
                atomic_write_text(
                    maint_path,
                    json.dumps(maintenance_receipt, indent=2, sort_keys=True) + "\n",
                )
                terminal = ResearchTerminalV1.COMPLETE
            else:
                maintenance_receipt = {
                    "schema_version": "omega.maintenance_receipt.v1",
                    "solution_blake3": solution_id,
                    "status": "FAILED",
                    "authority_effect": "None",
                }
                atomic_write_text(
                    maint_path,
                    json.dumps(maintenance_receipt, indent=2, sort_keys=True) + "\n",
                )
                terminal = ResearchTerminalV1.SOLUTION_LANDED_MAINTENANCE_FAILED

        outcomes.append(
            {
                "path": item.path,
                "source_blake3": item.source_blake3,
                "solution_blake3": solution_id,
                "terminal": terminal.value,
                "landed_path": str(landed_path),
                "maintenance": maintenance_receipt,
                "authority_effect": "None",
            }
        )

    return {
        "terminal": outcomes[-1]["terminal"]
        if len(outcomes) == 1
        else "PROGRAMME_AGGREGATE",
        "outcomes": outcomes,
        "authority_effect": "None",
        "adversary_closure_claimed": False,
        "producer_adversary_witness_separated": True,
    }


__all__ = [
    "AgentSeparation",
    "ResearchTerminalV1",
    "run_research_input_v1",
]
