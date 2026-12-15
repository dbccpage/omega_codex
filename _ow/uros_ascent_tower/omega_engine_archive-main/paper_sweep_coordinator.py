"""Paper Sweep v1 coordinator — Constitutive Succession pilot.

Sole research input: 001_gtoc_time.md (bytes + SHA-256). Skills/schemas/Symbol
Game configs are policy inputs. Linked papers, ledgers, Lean, Rust, ENC, and web
sources are not admitted as evidence in this pilot.

Source paper is never modified. Candidate edits live only in the run bundle.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from typing import Any, Mapping, Optional, Union

import yaml

from omega_research_engine.paper_obstruction_trace import (
    TEST_PAPER_SHA256,
    build_constitutive_succession_trace,
)
from omega_research_engine.paper_replay import (
    build_replay_receipt,
    verify_repair_replay,
)
from .paper_replay_pipeline import emit_paper_dda_module
from omega_research_engine.paper_resolution import apply_log_integrity_repair
from omega_symbol_game.research_packets import canonical_bytes

from .corpus import freeze_corpus
from omega_solvers.general_solver import run_general_solver
from omega_research_engine.packetization import packetize_paper
from omega_research_engine.rip_papers_policy import (
    MAX_REPAIR_ATTEMPTS,
    policy_manifest,
    run_rip_papers_policy,
)
from omega_research_engine.symbol_game_flow import (
    freeze_spk002_config,
    run_spk002_offline,
)


# Pilot MVP carrier only. Not a claim-canonical published paper path.
# Published time paper: omega_engine/research/published/001_coda/gtoc/001_time/
PILOT_FIXTURE_REL_PATH = (
    "tests_mvp/fixtures/009_gtoc_ground_up_iteration/001_gtoc_time.md"
)
PILOT_FIXTURE_CORPUS_ROLE = "PILOT_FIXTURE"
# Backward-compatible alias (deprecated name; do not use for new receipts).
CANONICAL_REL_PATH = PILOT_FIXTURE_REL_PATH
PROGRAM_SLUG = "009_gtoc_ground_up_iteration"
PAPER_SLUG = "001_gtoc_time"


class PaperSweepError(RuntimeError):
    """Coordinator-level typed failure."""


@dataclass
class PaperSweepBundleReport:
    run_id: str
    bundle_dir: str
    source_sha256: str
    candidate_sha256: str
    workflow_state: str
    mathematical_terminal: str
    workflow_terminal: str
    authority_effect: str
    unbound_log_count: int
    selected_finding_id: str
    provider_calls: int
    artifact_count: int
    manifest_path: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "artifact_count": self.artifact_count,
            "authority_effect": self.authority_effect,
            "bundle_dir": self.bundle_dir,
            "candidate_sha256": self.candidate_sha256,
            "manifest_path": self.manifest_path,
            "mathematical_terminal": self.mathematical_terminal,
            "provider_calls": self.provider_calls,
            "run_id": self.run_id,
            "selected_finding_id": self.selected_finding_id,
            "source_sha256": self.source_sha256,
            "unbound_log_count": self.unbound_log_count,
            "workflow_state": self.workflow_state,
            "workflow_terminal": self.workflow_terminal,
        }


@dataclass
class PaperSweepCoordinator:
    """Orchestrates the full-protocol Paper Sweep for one paper file."""

    producer_id: str = "paper-sweep-producer"
    adversary_id: str = "paper-sweep-adversary-required"
    producer_model_id: str = "local-structural-producer"
    adversary_model_id: Optional[str] = None
    max_repairs: int = MAX_REPAIR_ATTEMPTS
    provisional_on_open_i3: bool = True
    output_root: Optional[Path] = None
    expected_sha256: Optional[str] = TEST_PAPER_SHA256
    _events: list[dict[str, Any]] = field(default_factory=list)

    def _event(self, kind: str, **payload: Any) -> None:
        self._events.append(
            {
                "kind": kind,
                "ts": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                **payload,
            }
        )

    def _write(
        self,
        path: Path,
        data: bytes | str,
        artifacts: dict[str, str],
        *,
        bundle: Path,
    ) -> str:
        path.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(data, str):
            encoded = data.encode("utf-8")
        else:
            encoded = data
        path.write_bytes(encoded)
        rel = path.relative_to(bundle).as_posix()
        artifacts[rel] = hashlib.sha256(encoded).hexdigest()
        return rel

    def _write_json(
        self,
        path: Path,
        payload: Mapping[str, Any],
        artifacts: dict[str, str],
        *,
        bundle: Path,
        pretty: bool = True,
    ) -> str:
        if pretty:
            text = (
                json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
            )
            return self._write(path, text, artifacts, bundle=bundle)
        return self._write(path, canonical_bytes(payload), artifacts, bundle=bundle)

    def _write_yaml(
        self,
        path: Path,
        payload: Mapping[str, Any],
        artifacts: dict[str, str],
        *,
        bundle: Path,
    ) -> str:
        text = yaml.safe_dump(
            dict(payload),
            sort_keys=True,
            allow_unicode=True,
            default_flow_style=False,
        )
        return self._write(path, text, artifacts, bundle=bundle)

    def run(
        self,
        paper_path: Union[str, Path],
        *,
        adversary_receipt: Optional[Mapping[str, Any]] = None,
        run_id: Optional[str] = None,
    ) -> PaperSweepBundleReport:
        paper = Path(paper_path).resolve()
        if not paper.is_file() or paper.suffix.casefold() != ".md":
            raise PaperSweepError("paper_path must be a single Markdown file")

        raw = paper.read_bytes()
        source_sha = hashlib.sha256(raw).hexdigest()
        if self.expected_sha256 and source_sha != self.expected_sha256:
            raise PaperSweepError(
                f"source hash mismatch: expected {self.expected_sha256}, got {source_sha}"
            )

        # Sole-input freeze: only this file.
        corpus = freeze_corpus(paper)
        if len(corpus.files) != 1:
            raise PaperSweepError(
                f"single-file freeze must bind exactly one file; got {len(corpus.files)}"
            )

        utc = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        rid = run_id or f"{utc}_{source_sha[:12]}"
        root = (
            Path(self.output_root)
            if self.output_root is not None
            else Path(__file__).resolve().parents[1]
            / "runs"
            / "paper_sweeps"
            / PROGRAM_SLUG
            / PAPER_SLUG
        )
        bundle = root / rid
        if bundle.exists():
            raise PaperSweepError(f"bundle already exists: {bundle}")
        bundle.mkdir(parents=True)
        artifacts: dict[str, str] = {}
        self._events.clear()
        self._event("run_start", run_id=rid, source_sha256=source_sha)

        # --- input/ ---
        self._write(bundle / "input" / "paper.md", raw, artifacts, bundle=bundle)
        self._write_json(
            bundle / "input" / "corpus.json",
            {
                "corpus_sha256": corpus.corpus_sha256,
                "files": [f.canonical_payload() for f in corpus.files],
                "source_root": paper.parent.as_posix(),
                "sole_input": True,
            },
            artifacts,
            bundle=bundle,
        )

        # --- config/ ---
        spk_config = freeze_spk002_config()
        self._write_json(
            bundle / "config" / "spk002.json",
            spk_config,
            artifacts,
            bundle=bundle,
        )
        self._write_json(
            bundle / "config" / "rip_papers_policy.json",
            policy_manifest(),
            artifacts,
            bundle=bundle,
        )
        self._write_json(
            bundle / "config" / "run_config.json",
            {
                "adversary_id": self.adversary_id,
                "expected_sha256": self.expected_sha256,
                "max_repairs": self.max_repairs,
                "producer_id": self.producer_id,
                "provisional_on_open_i3": self.provisional_on_open_i3,
                "authority_effect": "None",
            },
            artifacts,
            bundle=bundle,
        )

        # --- packetization/ ---
        pkt = packetize_paper(raw)
        self._write_json(
            bundle / "packetization" / "witness.json",
            pkt.witness.canonical_payload(),
            artifacts,
            bundle=bundle,
        )
        self._write_json(
            bundle / "packetization" / "output.json",
            pkt.canonical_payload(),
            artifacts,
            bundle=bundle,
        )
        self._event("packetization", witness_sha256=pkt.witness.witness_sha256)

        # --- detect + resolve ---
        trace = build_constitutive_succession_trace(raw)
        proposal, trace_after = apply_log_integrity_repair(raw, trace)
        verify_repair_replay(source_bytes=raw, proposal=proposal, trace=trace_after)
        self._event(
            "resolution",
            selected=proposal.selected_finding_id,
            before=proposal.finding_count_before,
            after=proposal.finding_count_after,
        )

        # --- solver/ ---
        solver_receipt = run_general_solver(trace=trace_after, proposal=proposal)
        if solver_receipt.crucible_invoked or solver_receipt.q_solvers_invoked:
            raise PaperSweepError("UNRESOLVED path must not invoke Crucible/Q solvers")
        if solver_receipt.obstruction_deletion_claimed:
            raise PaperSweepError("must not claim mathematical obstruction deletion")
        self._write_json(
            bundle / "solver" / "solver_receipt.json",
            solver_receipt.canonical_payload(),
            artifacts,
            bundle=bundle,
        )
        self._write_yaml(
            bundle / "solver" / "solver_receipt.yaml",
            solver_receipt.canonical_payload(),
            artifacts,
            bundle=bundle,
        )

        # --- dda/ ---
        self._write_json(
            bundle / "dda" / "trace.json",
            trace_after.canonical_payload(),
            artifacts,
            bundle=bundle,
        )
        self._write_json(
            bundle / "dda" / "proposal.json",
            proposal.canonical_payload(),
            artifacts,
            bundle=bundle,
        )
        # Emit the DDA module directly into the bundle (self-contained replay).
        module_path, module_rel = emit_paper_dda_module(
            modules_dir=bundle / "dda" / "modules",
            bundle_root=bundle,
            run_id=rid,
            step_index=1,
            proposal=proposal,
            trace=trace_after,
        )
        module_sha = hashlib.sha256(module_path.read_bytes()).hexdigest()
        artifacts[module_rel] = module_sha
        replay_receipt = build_replay_receipt(
            proposal=proposal,
            trace=trace_after,
            module_relpath=module_rel,
            module_sha256=module_sha,
        )
        self._write_json(
            bundle / "dda" / "replay_receipt.json",
            {
                **replay_receipt.canonical_payload(),
                "receipt_sha256": replay_receipt.receipt_sha256,
            },
            artifacts,
            bundle=bundle,
        )

        # --- symbol_game/ ---
        sg = run_spk002_offline(
            source_sha256=source_sha,
            source_path=PILOT_FIXTURE_REL_PATH,
            proposal_payload=proposal.canonical_payload(),
            packetization_witness={
                **pkt.witness.canonical_payload(),
                "witness_sha256": pkt.witness.witness_sha256,
            },
        )
        sg_base = bundle / "symbol_game"
        for stage in sg.stages:
            stage_dir = sg_base / stage.stage
            for name, payload in (
                ("request.json", stage.request),
                ("response.json", stage.response),
                ("packet.json", stage.packet),
                ("receipt.json", stage.receipt),
                (
                    "transition.json",
                    {
                        "stage": stage.stage,
                        "transition_sha256": stage.transition_sha256,
                    },
                ),
            ):
                self._write_json(
                    stage_dir / name,
                    payload,
                    artifacts,
                    bundle=bundle,
                )
        self._write_json(
            sg_base / "conductor_packets.json",
            {"packets": list(sg.conductor_packets)},
            artifacts,
            bundle=bundle,
        )
        self._write_json(
            sg_base / "run.json",
            sg.canonical_payload(),
            artifacts,
            bundle=bundle,
        )

        # --- rip_papers/ ---
        role_receipts, handoff = run_rip_papers_policy(
            producer_id=self.producer_id,
            adversary_id=self.adversary_id,
            producer_model_id=self.producer_model_id,
            adversary_model_id=self.adversary_model_id,
            adversary_receipt=adversary_receipt,
            frozen_carrier_sha256=source_sha,
            attempt=1,
        )
        for receipt in role_receipts:
            role_dir = bundle / "rip_papers" / receipt.role.value
            self._write_json(
                role_dir / "receipt.json",
                receipt.canonical_payload(),
                artifacts,
                bundle=bundle,
            )
            self._write_yaml(
                role_dir / "receipt.yaml",
                receipt.canonical_payload(),
                artifacts,
                bundle=bundle,
            )
        # Improver also stores candidate reference
        self._write(
            bundle / "rip_papers" / "improver" / "candidate_paper.md",
            proposal.candidate_bytes,
            artifacts,
            bundle=bundle,
        )

        # --- receipts/ ---
        self._write_json(
            bundle / "receipts" / "packetization_witness.json",
            {
                **pkt.witness.canonical_payload(),
                "witness_sha256": pkt.witness.witness_sha256,
            },
            artifacts,
            bundle=bundle,
        )
        self._write_json(
            bundle / "receipts" / "solver_receipt.json",
            {
                **solver_receipt.canonical_payload(),
                "receipt_sha256": solver_receipt.receipt_sha256,
            },
            artifacts,
            bundle=bundle,
        )
        self._write_json(
            bundle / "receipts" / "replay_receipt.json",
            {
                **replay_receipt.canonical_payload(),
                "receipt_sha256": replay_receipt.receipt_sha256,
            },
            artifacts,
            bundle=bundle,
        )
        self._write_json(
            bundle / "receipts" / "adversary_handoff.json",
            {
                **handoff.canonical_payload(),
                "packet_sha256": handoff.packet_sha256,
            },
            artifacts,
            bundle=bundle,
        )

        # --- output/ public surface ---
        findings_md = _render_findings_md(trace_after, proposal)
        next_md = _render_next_best_md(proposal, handoff)
        next_yaml = {
            "paper_hash": source_sha,
            "selected_finding": proposal.selected_finding_id,
            "action": proposal.action,
            "realization": proposal.realization,
            "residuals_preserved": list(proposal.residuals_preserved),
            "terminal_proposal": {
                "mathematical": proposal.mathematical_terminal,
                "workflow": proposal.workflow_terminal,
                "workflow_state": handoff.workflow_state,
            },
            "receipt_references": {
                "solver_receipt_sha256": solver_receipt.receipt_sha256,
                "replay_receipt_sha256": replay_receipt.receipt_sha256,
                "adversary_handoff_sha256": handoff.packet_sha256,
                "trace_sha256": trace_after.trace_sha256,
                "proposal_sha256": proposal.proposal_sha256,
            },
            "authority_effect": "None",
        }
        compliance = {
            "schema_version": "omega.paper_compliance_packet.v1",
            "source_sha256": source_sha,
            "cochain_realization": "UNRESOLVED",
            "object_level_fields": dict(solver_receipt.object_level_fields),
            "unbound_log_count": proposal.finding_count_before,
            "authority_effect": "None",
        }
        primitive = {
            "schema_version": "omega.primitive_packet.v1",
            "primitives": list(trace_after.primitives),
            "preserved_routes": list(proposal.preserved_routes),
            "preserved_obligations": list(proposal.preserved_obligations),
            "cochain_realization": "UNRESOLVED",
            "authority_effect": "None",
        }

        out = bundle / "output"
        self._write(out / "FINDINGS.md", findings_md, artifacts, bundle=bundle)
        self._write(out / "NEXT_BEST_UPDATE.md", next_md, artifacts, bundle=bundle)
        self._write_yaml(
            out / "next_best_update.yaml", next_yaml, artifacts, bundle=bundle
        )
        self._write(
            out / "proposed_update.patch",
            proposal.patch_text,
            artifacts,
            bundle=bundle,
        )
        self._write(
            out / "candidate_paper.md",
            proposal.candidate_bytes,
            artifacts,
            bundle=bundle,
        )
        self._write_yaml(
            out / "adversary_handoff_packet.yaml",
            {
                **handoff.canonical_payload(),
                "packet_sha256": handoff.packet_sha256,
            },
            artifacts,
            bundle=bundle,
        )
        self._write_yaml(
            out / "paper_compliance_packet.yaml",
            compliance,
            artifacts,
            bundle=bundle,
        )
        self._write_yaml(
            out / "primitive_packet.yaml",
            primitive,
            artifacts,
            bundle=bundle,
        )
        self._write_yaml(
            out / "solver_receipt.yaml",
            {
                **solver_receipt.canonical_payload(),
                "receipt_sha256": solver_receipt.receipt_sha256,
            },
            artifacts,
            bundle=bundle,
        )
        self._write_json(
            out / "dda_references.json",
            {
                "trace_sha256": trace_after.trace_sha256,
                "module_relpath": module_rel,
                "module_sha256": module_sha,
                "replay_receipt_sha256": replay_receipt.receipt_sha256,
                "bundle_contained": True,
            },
            artifacts,
            bundle=bundle,
        )

        # events.jsonl
        events_path = bundle / "events.jsonl"
        event_lines = [json.dumps(e, sort_keys=True) for e in self._events]
        self._write(
            events_path,
            "\n".join(event_lines) + ("\n" if event_lines else ""),
            artifacts,
            bundle=bundle,
        )

        # RUN_REPORT.md
        report_md = _render_run_report(
            rid=rid,
            source_sha=source_sha,
            proposal=proposal,
            handoff=handoff,
            solver_receipt=solver_receipt,
            artifact_count=len(artifacts),
        )
        self._write(bundle / "RUN_REPORT.md", report_md, artifacts, bundle=bundle)

        # Final manifest (not self-hashed)
        manifest = {
            "schema_version": "omega.paper_sweep.bundle_manifest.v1",
            "run_id": rid,
            "source_path": PILOT_FIXTURE_REL_PATH,
            "corpus_role": PILOT_FIXTURE_CORPUS_ROLE,
            "source_sha256": source_sha,
            "candidate_sha256": proposal.candidate_sha256,
            "patch_sha256": proposal.patch_sha256,
            "corpus_sha256": corpus.corpus_sha256,
            "workflow_state": handoff.workflow_state,
            "mathematical_terminal": handoff.mathematical_terminal,
            "workflow_terminal": handoff.workflow_terminal,
            "authority_effect": "None",
            "provider_calls": 0,
            "unbound_log_count": proposal.finding_count_before,
            "selected_finding_id": proposal.selected_finding_id,
            "artifacts": dict(sorted(artifacts.items())),
            "artifact_count": len(artifacts),
        }
        manifest_path = bundle / "manifest.json"
        manifest_path.write_text(
            json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )

        # Source immutability
        if paper.read_bytes() != raw:
            raise PaperSweepError("source paper changed during sweep")

        return PaperSweepBundleReport(
            run_id=rid,
            bundle_dir=str(bundle.resolve()),
            source_sha256=source_sha,
            candidate_sha256=proposal.candidate_sha256,
            workflow_state=handoff.workflow_state,
            mathematical_terminal=handoff.mathematical_terminal,
            workflow_terminal=handoff.workflow_terminal,
            authority_effect="None",
            unbound_log_count=proposal.finding_count_before,
            selected_finding_id=proposal.selected_finding_id,
            provider_calls=0,
            artifact_count=len(artifacts),
            manifest_path=str(manifest_path.resolve()),
        )


def _render_findings_md(trace, proposal) -> str:
    lines = [
        "# Paper Sweep Findings",
        "",
        f"Source SHA-256: `{trace.source_sha256}`",
        f"Cochain realization: `{trace.cochain_realization.value}`",
        f"Unbound log entries: **{proposal.finding_count_before}**",
        "Authority effect: `None`",
        "",
        "Object-level C⁰/C¹/C², d₀/d₁, Q¹, Φ₁, Γ₂ remain **NOT_CONSTRUCTED**.",
        "This sweep does not claim the paper mathematics has been proved.",
        "",
        "| ID | Severity | Route | Blocking | Span | Evidence |",
        "|---|---|---|---|---|---|",
    ]
    for f in trace.findings:
        lines.append(
            f"| `{f.finding_id}` | {f.severity.value} | {f.route.value} | "
            f"{f.blocking} | `{f.start_byte}:{f.end_byte}` | `{f.evidence_sha256[:12]}…` |"
        )
    lines.extend(
        [
            "",
            "## Details",
            "",
        ]
    )
    for f in trace.findings:
        lines.extend(
            [
                f"### {f.finding_id}",
                "",
                f"- **Severity:** {f.severity.value}",
                f"- **Route:** {f.route.value}",
                f"- **Claim IDs:** {', '.join(f.claim_ids)}",
                f"- **Source span:** `{f.start_byte}:{f.end_byte}`",
                f"- **Evidence hash:** `{f.evidence_sha256}`",
                f"- **Blocking:** {f.blocking}",
                f"- **Summary:** {f.summary}",
                "",
            ]
        )
    return "\n".join(lines) + "\n"


def _render_next_best_md(proposal, handoff) -> str:
    return f"""# Next Best Update

**Selected finding:** `{proposal.selected_finding_id}`

**Action:** {proposal.action}

**Realization:** {proposal.realization}

Replace the unsupported `GTOC/GTLA Iteration Log` (84 unbound
`DELETED OBSTRUCTION` entries with nonexistent DDA artifact references)
with a short provenance note stating that no verified DDA receipt is bound
to this paper. Do **not** invent a cochain; cochain realization remains
`UNRESOLVED`.

**Residuals preserved:** {", ".join(proposal.residuals_preserved)}

The next substantive residual should identify **TypeDetectorAdequacy / PL-GTOC-34**
rather than claiming K6 or detector adequacy solved.

**Mathematical terminal:** `{proposal.mathematical_terminal}`  
**Workflow terminal:** `{handoff.workflow_terminal}`  
**Workflow state:** `{handoff.workflow_state}`  
**Authority effect:** `None`

This is a provisional recommendation under open I3 adversary requirements.
"""


def _render_run_report(
    rid, source_sha, proposal, handoff, solver_receipt, artifact_count
) -> str:
    return f"""# Paper Sweep Run Report

- **Run ID:** `{rid}`
- **Source SHA-256:** `{source_sha}`
- **Candidate SHA-256:** `{proposal.candidate_sha256}`
- **Unbound log entries:** {proposal.finding_count_before} → {proposal.finding_count_after}
- **Selected update:** `{proposal.selected_finding_id}` / `{proposal.action}`
- **Cochain realization:** `UNRESOLVED`
- **Solver mode:** `{solver_receipt.mode.value}` (Crucible={solver_receipt.crucible_invoked}, Q={solver_receipt.q_solvers_invoked})
- **Workflow state:** `{handoff.workflow_state}`
- **Mathematical terminal:** `{handoff.mathematical_terminal}`
- **Workflow terminal:** `{handoff.workflow_terminal}`
- **Authority effect:** `None`
- **Provider calls:** `0`
- **Artifacts hashed:** {artifact_count}

Neither `OpenObstruction` nor `OracleNeeded` is approval or promotion.
"""


__all__ = [
    "CANONICAL_REL_PATH",  # deprecated alias of PILOT_FIXTURE_REL_PATH
    "PILOT_FIXTURE_CORPUS_ROLE",
    "PILOT_FIXTURE_REL_PATH",
    "PaperSweepBundleReport",
    "PaperSweepCoordinator",
    "PaperSweepError",
    "TEST_PAPER_SHA256",
]
