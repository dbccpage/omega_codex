"""Unified CLI for Omega Research Papers Swarm Engine.

AuthorityEffect: None.

Canonical CLI providing research paper generation, claim auditing, adversarial red-teaming,
Stage Ω 52-point Zenodo republication gate refereeing, anti-skills catalog, and deposit packaging.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

from ..domain.coda.dual_witness import DualWitnessCertificate
from ..domain.coda.halt_guards import SevenHaltGuards
from ..domain.ddc.alphabet import DDCRune
from ..domain.ddc.trace import DDCTrace, StepReceipt, TransitionStep
from ..domain.models.anti_skills import (
    ACTIVE_ANTI_SKILLS,
    get_anti_skill_by_id,
    get_anti_skill_by_number,
    total_anti_skills_count,
)
from ..domain.models.claim_ledger import ClaimLedger
from ..domain.models.paper_spec import EADCAddress, PaperSpecification
from ..infrastructure.persistence.deposit_envelope_builder import DepositEnvelopeBuilder
from ..use_cases.atlas_reconciliation import AtlasReconciliationUseCase
from ..use_cases.channel_e_verification import ChannelEVerificationUseCase
from ..use_cases.claim_hygiene_auditor import ClaimHygieneAuditor
from ..use_cases.deposit_packaging import DepositPackagingService
from ..use_cases.hand_waving_lint import HandWavingLint
from ..use_cases.paper_generation_pipeline import PaperGenerationPipeline
from ..use_cases.verification_52_gate import Verification52Gate, resolve_paper_paths
from .report_presenter import ReportPresenter


def _configure_console_utf8() -> None:
    """Configure console output for pure UTF-8 without crashing on Windows."""
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            try:
                reconfigure(encoding="utf-8")
            except (OSError, ValueError):
                pass


def main() -> None:
    _configure_console_utf8()
    parser = argparse.ArgumentParser(
        prog="omega_engine_research_papers",
        description="Omega Engine Research Papers Swarm CLI (AuthorityEffect: None)",
    )
    subparsers = parser.add_subparsers(dest="subcommand", required=True)

    spine_p = subparsers.add_parser("spine", help="Canonical math spine, format checks, and typed ingestion.")
    spine_p.add_argument("spine_args", nargs=argparse.REMAINDER)

    # 1. generate
    gen_p = subparsers.add_parser("generate", help="Scaffold a new research paper monograph.")
    gen_p.add_argument("--id", default="P001", help="Paper ID (e.g. P001)")
    gen_p.add_argument("--title", required=True, help="Paper title")
    gen_p.add_argument("--eadc", required=True, help="EADC address (e.g. EA:005.coda.001)")
    gen_p.add_argument("--author", action="append", default=[], help="Author name (can be repeated)")
    gen_p.add_argument("--abstract", default="Mathematical monograph evaluating discrete obstruction descent and formal proofs.", help="Monograph abstract")
    gen_p.add_argument("--output-dir", required=True, help="Output directory to scaffold paper into")

    # 2. audit-claims
    audit_p = subparsers.add_parser("audit-claims", help="Audit monograph text for claim hygiene and hype words.")
    audit_p.add_argument("--file", required=True, help="Path to markdown file to audit")

    # 3. red-team
    red_p = subparsers.add_parser("red-team", help="Run Old Man ChatGPT adversarial red team.")
    red_p.add_argument("--file", required=True, help="Path to markdown file to audit")

    # 4. gate52 (synthetic / domain object evaluation)
    gate_p = subparsers.add_parser("gate52", help="Run the domain model 52-point gate evaluation.")
    gate_p.add_argument("--title", default="Evaluated Research Paper", help="Title")
    gate_p.add_argument("--eadc", default="EA:005.coda.001", help="EADC address")
    gate_p.add_argument("--file", help="Path to markdown monograph file")

    # 5. republication-gate (Stage Ω Canonical Severe Zenodo Republication Referee Gate)
    repub_p = subparsers.add_parser(
        "republication-gate",
        help="Stage Ω: Canonical Severe Zenodo Republication Gate (52-point checklist)",
    )
    repub_p.add_argument("--paper-path", required=True, help="Path to paper directory or monograph markdown")
    repub_p.add_argument("--output", help="Path to write receipt JSON")
    repub_p.add_argument("--evidence", help="Optional hash-bound evidence bundle")
    repub_p.add_argument("--pretty", action="store_true", help="Print human-readable report instead of raw JSON")

    # 6. anti-skills
    as_p = subparsers.add_parser("anti-skills", help="Inspect active research paper anti-skills register.")
    as_p.add_argument("--list", action="store_true", help="List all 79 active anti-skills")
    as_p.add_argument("--id", help="Look up anti-skill by ID (e.g. ANTI-NOTEBOOK-OUTPUT-DRIFT)")
    as_p.add_argument("--number", type=int, help="Look up anti-skill by number (1-79)")

    # 7. run-swarm
    swarm_p = subparsers.add_parser("run-swarm", help="Run multi-perspective swarm review bout.")
    swarm_p.add_argument("--id", default="P001", help="Paper ID")
    swarm_p.add_argument("--title", default="Evaluated Research Paper", help="Title")
    swarm_p.add_argument("--eadc", default="EA:005.coda.001", help="EADC address")
    swarm_p.add_argument("--file", help="Path to markdown file")
    swarm_p.add_argument("--paper-path", help="Path to paper package directory")
    swarm_p.add_argument("--ledger", help="Path to claim ledger file")
    swarm_p.add_argument(
        "--review-obligations",
        action="store_true",
        help="Audit mathematical and semantic review obligations (B01-B06, D02, D04)",
    )
    swarm_p.add_argument("--output", help="Path to write deliberation receipt JSON")
    swarm_p.add_argument("--emit-witnesses-dir", help="Directory to emit individual witness records")
    swarm_p.add_argument("--json", action="store_true", help="Emit machine-readable JSON output")

    # 8. package
    pkg_p = subparsers.add_parser("package", help="Create hermetic Zenodo deposit package.")
    pkg_p.add_argument("--id", default="P001", help="Paper ID")
    pkg_p.add_argument("--title", default="Evaluated Research Paper", help="Title")
    pkg_p.add_argument("--source-dir", required=True, help="Source paper directory")
    pkg_p.add_argument("--output-zip", required=True, help="Target zip file path")

    # 9. reconcile (coda-research-atlas-reconcile diagnostic loop)
    rec_p = subparsers.add_parser(
        "reconcile",
        help="Diagnostic reconciliation loop across atlas assets (AuthorityEffect: None).",
    )
    rec_p.add_argument(
        "mode",
        nargs="?",
        default="status",
        help="Reconciliation mode: status, stale, next, or asset identifier/slug (default: status)",
    )
    rec_p.add_argument(
        "target",
        nargs="?",
        default=None,
        help="Optional secondary target asset if mode is 'asset'",
    )
    rec_p.add_argument(
        "--asset",
        "-a",
        dest="asset_flag",
        help="Target asset identifier (EADC, slug, or directory path)",
    )
    rec_p.add_argument(
        "--atlas-root",
        help="Path override to atlas root",
    )
    rec_p.add_argument(
        "--check-lake",
        action="store_true",
        help="Run Lean 4 Lake totality sync guard during atlas reconciliation",
    )
    rec_p.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON output",
    )

    # 10. lake-totality (coda-atlas-lake-totality-sync-guard)
    lake_p = subparsers.add_parser(
        "lake-totality",
        help="Run Lean 4 Lake totality sync guard on book proof artifacts (coda-atlas-lake-totality-sync-guard).",
    )
    lake_p.add_argument(
        "--book",
        "-b",
        required=True,
        help="Target book directory, EADC, ID, or slug",
    )
    lake_p.add_argument(
        "--lake-root",
        help="Optional path to Lake package root containing lakefile.lean",
    )
    lake_p.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON output",
    )

    # 10. verify-channel-e
    che_p = subparsers.add_parser(
        "verify-channel-e",
        help="Isolated verification of Channel E runtime checks (E04 malformed inputs, E05 tamper resistance).",
    )
    che_p.add_argument("--paper-path", required=True, help="Path to paper package directory")
    che_p.add_argument("--id", default="coda_q", help="Paper ID (default: coda_q)")
    che_p.add_argument("--emit-evidence-dir", help="Directory to emit certified receipts")
    che_p.add_argument(
        "--update-bundle",
        action="store_true",
        default=True,
        help="Update bundle.json in evidence dir with E04 and E05 records",
    )
    che_p.add_argument(
        "--no-update-bundle",
        action="store_false",
        dest="update_bundle",
        help="Do not update bundle.json",
    )
    che_p.add_argument(
        "--pretty",
        action="store_true",
        help="Print human-readable report instead of raw JSON",
    )
    # 11. preflight
    pf_p = subparsers.add_parser(
        "preflight",
        help="Preflight verification gate for research paper deposits.",
    )
    pf_p.add_argument("--paper-path", help="Path to research paper directory to evaluate.")
    pf_p.add_argument("--json", action="store_true", default=True, help="Emit machine-readable JSON output")
    pf_p.add_argument("--markdown", action="store_true", help="Emit markdown output instead of JSON")

    # 12. edition
    edition_p = subparsers.add_parser(
        "edition",
        help="Harmonize, rebuild, scaffold, and align research paper packages.",
    )
    edition_p.add_argument("edition_args", nargs=argparse.REMAINDER, help="Arguments passed to paper edition CLI")

    # 13. gates
    gate_runner_p = subparsers.add_parser(
        "gates",
        help="Execute deterministic unskippable Python gate engine rules across paper packages.",
    )
    gate_runner_p.add_argument("directories", nargs="*", type=Path, help="Explicit paper directories to test")
    gate_runner_p.add_argument("--repo-root", type=Path, default=Path("."), help="Repository root path")
    gate_runner_p.add_argument("--rule", type=str, default=None, help="Filter evaluation to a specific rule ID")
    gate_runner_p.add_argument("--verbose", "-v", action="store_true", help="Print detailed findings")

    # 14. compile-from-dag (F5)
    compile_dag_p = subparsers.add_parser(
        "compile-from-dag",
        help="Compile a verified DAG v2 subgraph into a 6-section manuscript and 52-gate deposit package.",
    )
    compile_dag_p.add_argument("--dag-ids", required=True, help="Comma-separated DAG node IDs to compile")
    compile_dag_p.add_argument("--out", required=True, help="Output directory for compiled paper package")
    compile_dag_p.add_argument("--allow-conditional", action="store_true", help="Allow CONDITIONAL claims on OWED nodes")
    compile_dag_p.add_argument(
        "--include-imagined",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Include or exclude IMAGINED nodes",
    )
    compile_dag_p.add_argument("--no-imagined", action="store_false", dest="include_imagined", help="Exclude IMAGINED nodes")
    compile_dag_p.add_argument("--paper-id", help="Optional paper ID override")
    compile_dag_p.add_argument("--title", help="Optional monograph title override")
    compile_dag_p.add_argument("--eadc", default="EA:005.coda.001", help="EADC address")
    compile_dag_p.add_argument("--workspace-root", help="Optional OMEGA_CODEX_ROOT override")
    compile_dag_p.add_argument("--json", action="store_true", help="Emit JSON output")

    # 15. ingest-source (F6)
    ingest_p = subparsers.add_parser(
        "ingest-source",
        help="Ingest an external paper, Lean module, or Rust check into CAS and stage a quarantined proposal.",
    )
    ingest_p.add_argument("--source", required=True, help="Path to source file to ingest")
    ingest_p.add_argument("--attach-to", required=True, help="Existing DAG node ID to attach candidate edge from")
    ingest_p.add_argument("--scheme", help="Source scheme (arxiv, zenodo, doi, url, local_file)")
    ingest_p.add_argument("--identifier", help="External identifier (arXiv ID, DOI, etc.)")
    ingest_p.add_argument("--uri", help="Canonical source URI")
    ingest_p.add_argument("--snapshot-revision", help="Expected DAG snapshot revision")
    ingest_p.add_argument("--workspace-root", help="Optional OMEGA_CODEX_ROOT override")
    ingest_p.add_argument("--json", action="store_true", help="Emit JSON output")

    args = parser.parse_args()

    builder = DepositEnvelopeBuilder()

    if args.subcommand == "generate":
        authors = tuple(args.author) if args.author else ("Omega Swarm Contributor",)
        pipeline = PaperGenerationPipeline(builder)
        res = pipeline.scaffold_paper(
            paper_id=args.id,
            title=args.title,
            eadc_raw=args.eadc,
            authors=authors,
            abstract=args.abstract,
            output_dir=args.output_dir,
        )
        print(f"[SUCCESS] Paper scaffolded in {res.target_directory}")
        print(f"Monograph: {Path(res.target_directory) / 'monograph.md'}")

    elif args.subcommand == "audit-claims":
        content = Path(args.file).read_text(encoding="utf-8")
        report = ClaimHygieneAuditor.audit_text(content)
        print(ReportPresenter.render_claim_hygiene(report))
        if not report.passed:
            sys.exit(1)

    elif args.subcommand == "red-team":
        content = Path(args.file).read_text(encoding="utf-8")
        red_report = HandWavingLint.scan(content)
        for f in red_report.findings:
            print(f"[{f.severity}] Line {f.line_number}: {f.objection}")
        if not red_report.passed:
            print(f"[FAIL] {red_report.blocking_count} blocking hand-waving objections found.")
            sys.exit(1)
        else:
            print("[PASS] Zero hand-waving objections found.")

    elif args.subcommand == "gate52":
        content = Path(args.file).read_text(encoding="utf-8") if args.file else "Sample text"
        eadc = EADCAddress.parse(args.eadc)
        paper = PaperSpecification(
            paper_id="P_EVAL",
            title=args.title,
            eadc_address=eadc,
            authors=("Lead Author",),
            abstract="Sample evaluated abstract for 52-point republication gate verification check.",
        )
        dw = DualWitnessCertificate(
            primal_potential=(Fraction(0, 1),),
            dual_flow=(Fraction(0, 1),),
            primal_cost=Fraction(0, 1),
            dual_value=Fraction(0, 1),
            duality_gap=Fraction(0, 1),
            is_optimal=True,
            authority_effect="None",
        )
        hg = SevenHaltGuards.evaluate(
            carrier_id="carrier_001",
            evidence_cochain_size=2,
            has_dual_witness=True,
            loss_ledger_audited=True,
            has_licensed_lift=True,
            remaining_budget=Fraction(10, 1),
            proposer_id="agent_proposer",
            authorizer_id="agent_authorizer",
        )
        step_receipt = StepReceipt(
            step_index=0,
            rune=DDCRune.T,
            input_digest="hash0",
            output_digest="hash1",
            carrier_id="c0",
            witness_digest="w0",
            authority_effect="None",
        )
        step = TransitionStep(
            index=0,
            rune=DDCRune.T,
            pre_phi1=Fraction(0, 1),
            pre_gamma2=Fraction(0, 1),
            post_phi1=Fraction(0, 1),
            post_gamma2=Fraction(0, 1),
            receipt=step_receipt,
        )
        trace = DDCTrace(steps=(step,))
        ledger = ClaimLedger(paper_id="P_EVAL", claims=())

        rep = Verification52Gate.evaluate(
            paper=paper,
            claim_ledger=ledger,
            ddc_trace=trace,
            dual_witness=dw,
            halt_guards=hg,
            markdown_content=content,
        )
        print(ReportPresenter.render_gate52(rep))
        if not rep.passed:
            sys.exit(1)

    elif args.subcommand == "republication-gate":
        try:
            paper_dir, monograph = resolve_paper_paths(args.paper_path)
            output_p = Path(args.output).resolve() if args.output else None
            if output_p is not None and output_p.is_relative_to(paper_dir):
                raise ValueError("Write the gate receipt outside the immutable paper package")
            if output_p is not None and output_p.exists():
                raise ValueError("Choose a new receipt path; existing files are never overwritten")

            receipt = Verification52Gate.audit_paper_package(
                paper_dir=paper_dir,
                monograph_path=monograph,
                evidence_path=args.evidence,
            )
            rendered_json = json.dumps(receipt.to_dict(), indent=2)
            if output_p is not None:
                output_p.parent.mkdir(parents=True, exist_ok=True)
                with output_p.open("x", encoding="utf-8", newline="\n") as s:
                    s.write(rendered_json + "\n")

            if getattr(args, "pretty", False):
                print(ReportPresenter.render_republication_receipt(receipt))
            else:
                print(rendered_json)

            sys.exit(0 if receipt.status == "PASS" else 1)
        except (OSError, ValueError) as err:
            parser.error(str(err))

    elif args.subcommand == "anti-skills":
        if args.id:
            sk = get_anti_skill_by_id(args.id)
            if not sk:
                print(f"[ERROR] Anti-skill '{args.id}' not found.")
                sys.exit(1)
            print(f"#{sk.number:02d} [{sk.severity}] {sk.id}: {sk.name}")
            print(f"Description: {sk.description}")
        elif args.number:
            sk = get_anti_skill_by_number(args.number)
            if not sk:
                print(f"[ERROR] Anti-skill #{args.number} not found.")
                sys.exit(1)
            print(f"#{sk.number:02d} [{sk.severity}] {sk.id}: {sk.name}")
            print(f"Description: {sk.description}")
        else:
            print(f"Active Research Paper Anti-Skills Register ({total_anti_skills_count()} items):")
            for sk in ACTIVE_ANTI_SKILLS:
                print(f"  #{sk.number:02d} [{sk.severity:<7}] {sk.id}: {sk.name}")

    elif args.subcommand == "run-swarm":
        from omega_engine_woland.runtime import build_woland_swarm
        from omega_engine_woland.use_cases.base_swarm.specializations import (
            OmegaEnginePaperReviewSwarm,
        )

        from ..use_cases.swarm_orchestrator import SwarmOrchestrator

        orchestrator = SwarmOrchestrator(build_woland_swarm(OmegaEnginePaperReviewSwarm))
        if getattr(args, "review_obligations", False) or getattr(args, "paper_path", None):
            paper_target = args.paper_path or args.file
            if not paper_target:
                parser.error("Specify --paper-path or --file")
            paper_dir, monograph = resolve_paper_paths(paper_target)
            ledger_p = Path(args.ledger) if args.ledger else None
            emit_dir = Path(args.emit_witnesses_dir) if args.emit_witnesses_dir else None

            bout = orchestrator.audit_review_obligations(
                paper_dir=paper_dir,
                monograph_path=monograph,
                claim_ledger_path=ledger_p,
                paper_id=args.id,
                emit_witnesses_dir=emit_dir,
            )
        else:
            if not args.file:
                parser.error("Either --paper-path or --file must be specified for run-swarm")
            content = Path(args.file).read_text(encoding="utf-8")
            eadc = EADCAddress.parse(args.eadc)
            paper = PaperSpecification(
                paper_id=args.id,
                title=args.title,
                eadc_address=eadc,
                authors=("Lead Author",),
                abstract="Sample evaluated abstract for swarm deliberation review bout.",
            )
            bout = orchestrator.run_review_bout(paper, None, content)

        if args.output:
            out_p = Path(args.output).resolve()
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(json.dumps(bout.to_dict(), indent=2), encoding="utf-8")
            print(f"[SUCCESS] Deliberation receipt written to {out_p}")

        if args.json:
            print(json.dumps(bout.to_dict(), indent=2))
        else:
            print(ReportPresenter.render_deliberation(bout))

    elif args.subcommand == "package":
        service = DepositPackagingService(builder)
        paper = PaperSpecification(
            paper_id=args.id,
            title=args.title,
            eadc_address=EADCAddress.parse("EA:005.coda.001"),
            authors=("Lead Author",),
            abstract="Packaged research paper.",
        )
        pkg_receipt = service.package(paper, args.source_dir, args.output_zip)
        print(f"[SUCCESS] Packaged {pkg_receipt.manifest_file_count} files into {pkg_receipt.target_zip}")
        print(f"Zip SHA256: {pkg_receipt.zip_sha256}")

    elif args.subcommand == "reconcile":
        atlas_root = Path(args.atlas_root) if args.atlas_root else None
        reconciler = AtlasReconciliationUseCase(atlas_root=atlas_root)
        mode = args.mode.lower() if args.mode else "status"

        if mode == "status":
            status_rep = reconciler.status(check_lake=getattr(args, "check_lake", False))
            if args.json:
                print(json.dumps(status_rep.to_dict(), indent=2))
            else:
                print(ReportPresenter.render_atlas_status(status_rep))
            sys.exit(0)

        elif mode == "stale":
            stale_items = reconciler.stale(check_lake=getattr(args, "check_lake", False))
            if args.json:
                print(json.dumps([item.to_dict() for item in stale_items], indent=2))
            else:
                print("=" * 70)
                print(f"  CODA RESEARCH ATLAS STALE ASSETS ({len(stale_items)} items):")
                print("=" * 70)
                for item in stale_items:
                    mark = "[PASS]" if item.passed else "[DEFECT]"
                    print(f"  {mark} {item.eadc} ({item.lifecycle_state}): {item.title}")
                    if item.missing_sections:
                        print(f"       Missing sections: {list(item.missing_sections)}")
                    for diff in item.findings:
                        print(f"       ! [{diff.severity}] {diff.code}: {diff.message}")
                print("=" * 70)
            sys.exit(0)

        elif mode == "next":
            nxt = reconciler.next(check_lake=getattr(args, "check_lake", False))
            if nxt is None:
                print("[OK] No incomplete or scaffold assets pending reconciliation.")
                sys.exit(0)
            if args.json:
                print(json.dumps(nxt.to_dict(), indent=2))
            else:
                print(ReportPresenter.render_atlas_asset(nxt))
            sys.exit(0)

        else:
            asset_target = args.target or args.asset_flag
            if mode != "asset":
                asset_target = args.mode
            if not asset_target:
                parser.error(
                    "Specify an asset identifier to reconcile (e.g. 'reconcile asset coda_gtla' or 'reconcile coda_gtla')"
                )

            try:
                diag = reconciler.reconcile_asset(asset_target, check_lake=getattr(args, "check_lake", False))
                if args.json:
                    print(json.dumps(diag.to_dict(), indent=2))
                else:
                    print(ReportPresenter.render_atlas_asset(diag))
                sys.exit(0 if diag.passed else 1)
            except KeyError as err:
                print(f"[ERROR] {err}")
                sys.exit(1)

    elif args.subcommand == "lake-totality":
        from ..use_cases.lake_totality_guard import LakeTotalitySyncGuardUseCase

        book_target = args.book
        reconciler = AtlasReconciliationUseCase()
        chapter_dir = None
        eadc = "EA:000.000.000"
        book_id = book_target

        try:
            asset_rep = reconciler.reconcile_asset(book_target)
            if asset_rep.chapter_path:
                chapter_dir = Path(asset_rep.chapter_path)
            eadc = asset_rep.eadc
            book_id = asset_rep.book_id
        except Exception:
            p = Path(book_target)
            if p.exists():
                chapter_dir = p
                book_id = p.name

        if not chapter_dir:
            chapter_dir = Path(book_target)

        lake_guard = LakeTotalitySyncGuardUseCase()
        lake_root = Path(args.lake_root) if args.lake_root else None
        receipt = lake_guard.audit_book_lean(
            book_dir=chapter_dir,
            eadc=eadc,
            book_id=book_id,
            lake_root=lake_root,
        )

        if args.json:
            print(json.dumps(receipt.to_dict(), indent=2))
        else:
            print(ReportPresenter.render_lake_totality(receipt))
        sys.exit(0 if receipt.passed else 1)

    elif args.subcommand == "verify-channel-e":
        try:
            paper_dir, _ = resolve_paper_paths(args.paper_path)
            emit_evidence_dir = Path(args.emit_evidence_dir).resolve() if args.emit_evidence_dir else None

            e04, e05 = ChannelEVerificationUseCase.verify_channel_e(
                paper_dir=paper_dir,
                emit_evidence_dir=emit_evidence_dir,
                paper_id=args.id,
                update_bundle=args.update_bundle,
            )

            if getattr(args, "pretty", False):
                print(ReportPresenter.render_channel_e_receipts(e04, e05))
            else:
                combined = {
                    "e04_adversarial_refusal": e04.to_dict(),
                    "e05_tamper_rejection": e05.to_dict(),
                }
                print(json.dumps(combined, indent=2))

            both_passed = (e04.status == "PASS" and e05.status == "PASS")
            sys.exit(0 if both_passed else 1)
        except (OSError, ValueError) as err:
            parser.error(str(err))

    elif args.subcommand == "preflight":
        from ..use_cases.deposit_preflight import (
            check_paper_deposit_preflight,
            check_self_consistency,
        )
        if args.paper_path is not None:
            receipt = check_paper_deposit_preflight(Path(args.paper_path))
            if getattr(args, "markdown", False):
                print(receipt.to_markdown())
            else:
                print(json.dumps(receipt.to_dict(), indent=2))
            sys.exit(0 if receipt.status == "PASS" else 1)
        else:
            ok, findings = check_self_consistency()
            if not ok:
                print("[FAIL] Self-consistency check failed:", file=sys.stderr)
                for f in findings:
                    print(f"  - {f}", file=sys.stderr)
                sys.exit(1)
            print("[PASS] deposit-preflight: Self-consistency verified (<0.1s).")
            sys.exit(0)

    elif args.subcommand == "spine":
        from ..use_cases.paper_spine import main as spine_main
        sys.exit(spine_main(args.spine_args))

    elif args.subcommand == "edition":
        from ..use_cases.paper_edition.cli import main as edition_main
        sys.argv = ["edition"] + args.edition_args
        sys.exit(edition_main())

    elif args.subcommand == "gates":
        from ..use_cases.paper_gate import discover_active_paper_deposits, run_paper_gate
        if args.directories:
            targets = [d.resolve() for d in args.directories]
        else:
            targets = discover_active_paper_deposits(args.repo_root.resolve())
        if not targets:
            print("No active paper deposit directories found.")
            sys.exit(0)
        sys.exit(run_paper_gate(targets, rule_id_filter=args.rule, verbose=args.verbose))

    elif args.subcommand == "compile-from-dag":
        from ..domain.models.dag_compile import PaperCompileRequest
        from ..infrastructure.persistence.dag_v2_fs_reader import DagV2FsReader
        from ..use_cases.paper_from_dag_compiler import PaperFromDagCompiler

        raw_ids = [item.strip() for item in args.dag_ids.split(",") if item.strip()]
        reader = DagV2FsReader(workspace_root=args.workspace_root)
        compiler = PaperFromDagCompiler(reader=reader, export_port=builder)
        res = compiler.compile(
            PaperCompileRequest(
                dag_ids=tuple(raw_ids),
                out_dir=args.out,
                allow_conditional=bool(args.allow_conditional),
                include_imagined=bool(args.include_imagined),
                paper_id=args.paper_id,
                title=args.title,
                eadc=args.eadc,
                workspace_root=args.workspace_root,
            )
        )
        if res.is_err:
            err = res.unwrap_err()
            print(json.dumps({"error": err.code, "message": err.message, "details": err.details}, indent=2), file=sys.stderr)
            sys.exit(1)
        payload = res.unwrap().to_dict()
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        sys.exit(0)

    elif args.subcommand == "ingest-source":
        from ..domain.models.external_ingest import IngestSourceRequest
        from ..infrastructure.persistence.cas_ingest_store import CasIngestStore
        from ..infrastructure.persistence.dag_v2_fs_reader import DagV2FsReader
        from ..infrastructure.persistence.source_parsers import DeterministicSourceParser
        from ..use_cases.external_ingestion_pipeline import ExternalIngestionPipeline

        reader = DagV2FsReader(workspace_root=args.workspace_root)
        cas_store = CasIngestStore(workspace_root=args.workspace_root)
        parser_adapter = DeterministicSourceParser()
        pipeline = ExternalIngestionPipeline(reader=reader, cas_store=cas_store, parser=parser_adapter)
        res = pipeline.ingest(
            IngestSourceRequest(
                attach_to=args.attach_to,
                source_path=args.source,
                scheme=args.scheme,
                identifier=args.identifier,
                uri=args.uri,
                snapshot_revision=args.snapshot_revision,
                workspace_root=args.workspace_root,
            )
        )
        if res.is_err:
            err = res.unwrap_err()
            print(json.dumps({"error": err.code, "message": err.message, "details": err.details}, indent=2), file=sys.stderr)
            sys.exit(1)
        payload = res.unwrap().to_dict()
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        sys.exit(0)


if __name__ == "__main__":
    main()
