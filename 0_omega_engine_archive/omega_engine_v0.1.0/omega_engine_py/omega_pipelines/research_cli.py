"""Command-line intake for the evidence-only Omega research loop."""

from __future__ import annotations

import argparse
import json
from collections.abc import Sequence
from pathlib import Path

from omega_symbol_game import ResearchMode
from omega_symbol_game.research_packets import (
    ClaimKind,
    ResearchClaim,
    ResearchProposal,
    ResearchSeedPacket,
    FrozenCorpus,
    CorpusFileRef,
    EvidenceCeiling,
)
from omega_contract_core.kinds import AuthorityEffect
from omega_research_engine.evaluation import GateReceipt, GateVerdict, ResearchGate

from .corpus import freeze_corpus
from .research_pipeline import OmegaResearchPipeline
from .research_iteration import (
    AgentIdentity,
    AgentRole,
    OmegaResearchIterationPipeline,
    ProposalEnvelope,
    RefusalCode,
)
from .paper_sweep_coordinator import PaperSweepCoordinator, TEST_PAPER_SHA256
from .proof_obligation_pipeline import compile_proof_obligation_artifact
from omega_research_engine import proof_obligation_bridge as pob
from omega_runtimes import run_corpus_receipt as rcr


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python -m omega_pipelines",
        description=(
            "Omega research intake: freeze, start, iterate (proposal/paper/program), "
            "or run Paper Sweep."
        ),
    )
    commands = parser.add_subparsers(dest="command", required=True)

    freeze = commands.add_parser("freeze", help="emit a deterministic corpus manifest")
    freeze.add_argument("source")

    start = commands.add_parser("start", help="emit a typed proposal request packet")
    start.add_argument("source")
    start.add_argument("--objective", required=True)
    start.add_argument("--proposer", required=True)
    start.add_argument(
        "--mode", choices=[mode.value for mode in ResearchMode], default="fast"
    )
    start.add_argument("--budget", type=int, default=8)
    start.add_argument("--protect", action="append", default=[])

    diagnose_prompt = commands.add_parser(
        "diagnose-prompt",
        help="diagnose a prompt file into a hash-bound receipt (no text on CLI)",
    )
    diagnose_prompt.add_argument("--prompt-file", type=Path, required=True)
    diagnose_prompt.add_argument(
        "--receipt", type=Path, required=True, help="output JSON path"
    )
    diagnose_prompt.add_argument(
        "--include-text",
        action="store_true",
        help="explicit local full-text disclosure in receipt (exportable=false)",
    )

    improve_prompt = commands.add_parser(
        "improve-prompt",
        help="diagnose+improve a prompt file; write receipt under --receipt",
    )
    improve_prompt.add_argument("--prompt-file", type=Path, required=True)
    improve_prompt.add_argument("--receipt", type=Path, required=True)
    improve_prompt.add_argument("--include-text", action="store_true")
    improve_prompt.add_argument(
        "--receipt-dir",
        type=Path,
        default=None,
        help="optional durable store root for atomic JSON/YAML copies",
    )

    resume_cmd = commands.add_parser(
        "resume",
        help="load durable resume index from a prior run receipt root",
    )
    resume_cmd.add_argument("--run-receipt", type=Path, required=True)

    iterate = commands.add_parser(
        "iterate",
        help=(
            "canonical OmegaResearchIterationPipeline intake "
            "(mutually exclusive: --proposal-bundle | --paper | --program)"
        ),
    )
    iterate_group = iterate.add_mutually_exclusive_group(required=True)
    iterate_group.add_argument(
        "--proposal-bundle",
        type=Path,
        help="JSON envelope: seed + proposal + evaluator (not bare orphan proposals)",
    )
    iterate_group.add_argument(
        "--paper",
        type=Path,
        help="single Markdown paper path",
    )
    iterate_group.add_argument(
        "--program",
        type=Path,
        help="programme directory or ordered manifest file",
    )
    iterate.add_argument(
        "--manifest",
        type=Path,
        default=None,
        help="optional ordered paper manifest when --program is a directory",
    )
    iterate.add_argument(
        "--output-root",
        type=Path,
        default=None,
        help="evidence / candidate bundle root",
    )
    iterate.add_argument(
        "--full-protocol",
        action="store_true",
        help="use FULL_PROTOCOL paper path (single paper only until Step 2)",
    )
    iterate.add_argument(
        "--max-repairs",
        type=int,
        default=3,
    )

    sweep = commands.add_parser(
        "sweep",
        help="run Paper Sweep v1 FULL_PROTOCOL for one paper (evidence-only)",
    )
    sweep.add_argument("paper", help="path to a single Markdown paper")
    sweep.add_argument(
        "--producer-id",
        default="paper-sweep-producer",
        help="explicit producer identity",
    )
    sweep.add_argument(
        "--adversary-id",
        default="paper-sweep-adversary-required",
        help="explicit adversary identity (must differ from producer)",
    )
    sweep.add_argument(
        "--producer-model-id",
        default="local-structural-producer",
    )
    sweep.add_argument(
        "--adversary-model-id",
        default=None,
        help="optional adversary model id (required for I3 eligibility)",
    )
    sweep.add_argument(
        "--max-repairs",
        type=int,
        default=3,
        help="three-repair maximum (default 3)",
    )
    sweep.add_argument(
        "--output-root",
        default=None,
        help="configurable output root (default: runs/paper_sweeps/...)",
    )
    sweep.add_argument(
        "--expected-sha256",
        default=TEST_PAPER_SHA256,
        help="optional source hash pin (default: Constitutive Succession pilot hash)",
    )
    sweep.add_argument(
        "--run-id",
        default=None,
        help="optional explicit run id (default: <UTC>_<paper-hash12>)",
    )

    compact = commands.add_parser(
        "compact-runs",
        help="build a content-addressed run-corpus receipt package",
    )
    compact.add_argument(
        "--source-root",
        action="append",
        required=True,
        help="run root to inventory (repeatable)",
    )
    compact.add_argument(
        "--output-dir",
        required=True,
        help="empty/new directory for corpus package",
    )
    compact.add_argument(
        "--repo-root",
        default=".",
        help="git repo root for base commit pin",
    )
    compact.add_argument(
        "--no-archive",
        action="store_true",
        help="skip ZIP of raw source bytes",
    )
    compact.add_argument(
        "--prune-source",
        action="store_true",
        help="after successful verify, delete inventoried source files",
    )
    compact.add_argument(
        "--confirm-prune",
        action="store_true",
        help="required together with --prune-source",
    )

    verify_corpus = commands.add_parser(
        "verify-run-corpus",
        help="recompute hashes and denominators for a corpus package",
    )
    verify_corpus.add_argument("package_dir")

    compile_po = commands.add_parser(
        "compile-proof-obligation",
        help="compile typed paper finding into successor handoff (no proofer invoke)",
    )
    compile_po.add_argument(
        "--finding-json",
        required=True,
        help="path to typed finding JSON",
    )
    compile_po.add_argument("--parent-sweep-run-id", required=True)
    compile_po.add_argument("--verified-bundle-hash", required=True)
    compile_po.add_argument("--base-git-commit", required=True)
    compile_po.add_argument("--candidate-sha256", required=True)
    compile_po.add_argument("--carrier-sha256", required=True)
    compile_po.add_argument("--producer-id", required=True)
    compile_po.add_argument("--producer-provider-id", required=True)
    compile_po.add_argument("--required-evaluator-id", required=True)
    compile_po.add_argument(
        "--forbidden-provider-id",
        action="append",
        default=[],
    )
    compile_po.add_argument("--output", required=True)

    verify_return = commands.add_parser(
        "verify-proof-return",
        help="verify a proof candidate return receipt (evidence only)",
    )
    verify_return.add_argument("--handoff-json", required=True)
    verify_return.add_argument("--return-json", required=True)

    lit = commands.add_parser(
        "lib-literature-lookup",
        help="retrieve literature under omega.literature_receipt.v1 (AuthorityEffect None)",
    )
    lit.add_argument("--query", default="", help="free-text query")
    lit.add_argument("--doi", default=None)
    lit.add_argument("--arxiv-id", default=None)
    lit.add_argument(
        "--sources", default="arxiv,openalex,crossref", help="comma-separated sources"
    )
    lit.add_argument("--max-hits", type=int, default=20)
    lit.add_argument("--year-min", type=int, default=None)
    lit.add_argument("--year-max", type=int, default=None)
    lit.add_argument("--require-doi", action="store_true")
    lit.add_argument("--output", default=None, help="optional receipt JSON path")

    ht_create = commands.add_parser(
        "lib-hypothesis-tree-create", help="create omega.hypothesis_tree.v1 state file"
    )
    ht_create.add_argument("--path", required=True)
    ht_create.add_argument("--tree-id", required=True)
    ht_create.add_argument("--artifact", action="append", required=True)
    ht_create.add_argument("--base-git-rev", required=True)
    ht_create.add_argument("--objective-name", required=True)
    ht_create.add_argument(
        "--objective-direction", choices=["maximize", "minimize"], required=True
    )
    ht_create.add_argument("--objective-description", default="")
    ht_create.add_argument(
        "--dev-command", required=True, help="dev evaluator shell command"
    )
    ht_create.add_argument(
        "--held-out-command", required=True, help="held-out evaluator shell command"
    )
    ht_create.add_argument("--max-nodes", type=int, default=32)

    ht_propose = commands.add_parser(
        "lib-hypothesis-tree-propose", help="add a pending child node"
    )
    ht_propose.add_argument("--path", required=True)
    ht_propose.add_argument("--parent-id", required=True)
    ht_propose.add_argument("--hypothesis", required=True)
    ht_propose.add_argument("--node-id", default=None)

    ht_score = commands.add_parser(
        "lib-hypothesis-tree-score", help="record scores for a node"
    )
    ht_score.add_argument("--path", required=True)
    ht_score.add_argument("--node-id", required=True)
    ht_score.add_argument("--dev-score", type=float, default=None)
    ht_score.add_argument("--held-out-score", type=float, default=None)
    ht_score.add_argument("--evidence", action="append", default=[])
    ht_score.add_argument("--insight", default="")
    ht_score.add_argument("--score-failed", action="store_true")

    ht_merge = commands.add_parser(
        "lib-hypothesis-tree-merge", help="held-out merge gate for a scored node"
    )
    ht_merge.add_argument("--path", required=True)
    ht_merge.add_argument("--node-id", required=True)

    ht_sum = commands.add_parser(
        "lib-hypothesis-tree-summary", help="summarize a hypothesis tree"
    )
    ht_sum.add_argument("--path", required=True)

    admit = commands.add_parser(
        "skill-admission-scan",
        help="scan a skill directory (diagnostic; does not admit)",
    )
    admit.add_argument("skill_dir")

    coda = commands.add_parser(
        "coda-census",
        help=(
            "structural census of omega_engine/research/published/001_coda "
            "(AuthorityEffect None)"
        ),
    )
    coda.add_argument("--repo-root", default=".", help="repository root")
    coda.add_argument(
        "--estate", default=None, help="optional override path to 001_coda estate root"
    )
    coda.add_argument("--output", default=None, help="optional census JSON path")

    coda_paper = commands.add_parser(
        "coda-check-paper",
        help=(
            "mandatory CODA paper audit: identity/primitives/links + "
            "primdiff + lean4 + encyclopedia (AuthorityEffect None)"
        ),
    )
    coda_paper.add_argument(
        "--paper", required=True, help="path to publish-facing paper Markdown"
    )
    coda_paper.add_argument("--repo-root", default=".", help="repository root")
    coda_paper.add_argument(
        "--json",
        dest="json_out",
        default=None,
        help="optional JSON report path",
    )
    coda_paper.add_argument(
        "--refresh-encyclopedia",
        action="store_true",
        help="best-effort encyclopedia regen before library paper audit",
    )
    coda_paper.add_argument(
        "--local-gates-only",
        action="store_true",
        help="run only identity/primitives/link gates (skip external skill scripts)",
    )

    coda_estate = commands.add_parser(
        "coda-estate-paper-report",
        help=(
            "diagnostic estate sweep of CODA papers without rewriting them "
            "(AuthorityEffect None)"
        ),
    )
    coda_estate.add_argument("--repo-root", default=".", help="repository root")
    coda_estate.add_argument(
        "--estate", default=None, help="optional override path to 001_coda"
    )
    coda_estate.add_argument("--output", default=None, help="optional JSON report path")
    coda_estate.add_argument(
        "--with-external-gates",
        action="store_true",
        help="also run primdiff/lean/encyclopedia gates (slower)",
    )
    coda_estate.add_argument(
        "--limit", type=int, default=None, help="optional paper cap"
    )

    return parser


def _load_proposal_bundle(path: Path) -> ProposalEnvelope:
    """Load a bound proposal envelope. Refuses orphan proposals without a seed."""
    raw = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError(
            f"{RefusalCode.ORPHAN_PROPOSAL.value}: bundle must be a JSON object"
        )
    if "seed" not in raw or "proposal" not in raw:
        raise ValueError(
            f"{RefusalCode.ORPHAN_PROPOSAL.value}: "
            "bundle requires bound 'seed' and 'proposal' objects "
            "(do not pass bare proposal JSON)"
        )
    seed_obj = raw["seed"]
    proposal_obj = raw["proposal"]
    evaluator_obj = raw.get("evaluator") or {}
    if not evaluator_obj:
        raise ValueError("proposal bundle requires evaluator identity")

    # Prefer reconstructing via OmegaResearchPipeline.start when source_root present.
    corpus_payload = seed_obj.get("corpus") or {}
    files = tuple(
        CorpusFileRef(
            path=item["path"],
            sha256=item["sha256"],
            byte_count=int(item["byte_count"]),
        )
        for item in corpus_payload.get("files", ())
    )
    corpus = FrozenCorpus(
        source_root=str(seed_obj.get("source_root") or raw.get("source_root") or "."),
        files=files,
        corpus_sha256=seed_obj["corpus_sha256"],
    )
    mode = ResearchMode(seed_obj.get("mode", "fast"))
    ceiling = (
        EvidenceCeiling.BOUNDARY_CHECKED
        if mode is ResearchMode.STRICT
        else EvidenceCeiling.EXPLORATORY_ONLY
    )
    seed = ResearchSeedPacket(
        corpus=corpus,
        objective=seed_obj["objective"],
        proposer_id=seed_obj["proposer_id"],
        mode=mode,
        round_index=int(seed_obj.get("round_index", 1)),
        proposal_budget=int(seed_obj.get("proposal_budget", 8)),
        protected_paths=tuple(seed_obj.get("protected_paths") or ()),
        focus_codes=tuple(seed_obj.get("focus_codes") or ()),
        parent_ledger_sha256=seed_obj.get("parent_ledger_sha256"),
        evidence_ceiling=ceiling,
        authority_effect=AuthorityEffect.None_,
    )
    claims = tuple(
        ResearchClaim(
            claim_id=claim["claim_id"],
            text=claim["text"],
            kind=ClaimKind(claim["kind"]),
            hypotheses=tuple(claim.get("hypotheses") or ()),
            evidence_refs=tuple(claim.get("evidence_refs") or ()),
            falsifier=claim.get("falsifier") or "",
        )
        for claim in proposal_obj["claims"]
    )
    proposal = ResearchProposal(
        proposal_id=proposal_obj["proposal_id"],
        seed_sha256=proposal_obj["seed_sha256"],
        model_id=proposal_obj["model_id"],
        target_path=proposal_obj["target_path"],
        summary=proposal_obj["summary"],
        proposed_change=proposal_obj["proposed_change"],
        claims=claims,
        proof_obligations=tuple(proposal_obj.get("proof_obligations") or ()),
        cochain_problem=proposal_obj.get("cochain_problem"),
        declared_cochain_verdict=proposal_obj.get("declared_cochain_verdict"),
        requested_terminal=proposal_obj.get("requested_terminal", "human_review"),
        authority_effect=AuthorityEffect.None_,
    )
    role_raw = str(evaluator_obj.get("role", "evaluator")).casefold()
    role = {
        "evaluator": AgentRole.EVALUATOR,
        "adversary": AgentRole.ADVERSARY,
        "host": AgentRole.HOST,
    }.get(role_raw, AgentRole.EVALUATOR)
    evaluator = AgentIdentity(
        provider_id=str(evaluator_obj.get("provider_id") or "host"),
        model_id=str(evaluator_obj.get("model_id") or "host-evaluator"),
        agent_id=str(evaluator_obj.get("agent_id") or "host-evaluator"),
        role=role,
    )
    receipts: list[GateReceipt] = []
    for item in raw.get("external_receipts") or ():
        gate = ResearchGate(item["gate"])
        verdict = GateVerdict(item.get("verdict", "pass"))
        receipts.append(
            GateReceipt(
                gate=gate,
                verdict=verdict,
                reason_code=item.get("reason_code", "EXTERNALLY_CHECKED"),
                evaluator_id=item.get("evaluator_id", evaluator.agent_id),
                evidence_sha256=item.get("evidence_sha256"),
            )
        )
    if proposal.seed_sha256 != seed.packet_sha256:
        raise ValueError(
            f"{RefusalCode.SEED_MISMATCH.value}: proposal.seed_sha256 does not bind seed"
        )
    return ProposalEnvelope(
        seed=seed,
        proposal=proposal,
        evaluator=evaluator,
        external_receipts=tuple(receipts),
    )


def main(argv: Sequence[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    if args.command == "freeze":
        corpus = freeze_corpus(args.source)
        payload = {
            "source_root": corpus.source_root,
            "corpus_sha256": corpus.corpus_sha256,
            **corpus.hash_payload(),
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "start":
        engine = OmegaResearchPipeline()
        packet = engine.start(
            source=args.source,
            objective=args.objective,
            proposer_id=args.proposer,
            mode=ResearchMode(args.mode),
            proposal_budget=args.budget,
            protected_paths=args.protect,
        )
        print(engine.render_model_packet(packet), end="")
        return 0

    if args.command == "diagnose-prompt":
        from omega_pipelines.prompt_improvement import PromptImprovementPipeline
        from omega_runtimes.prompt_receipt_store import write_receipt_json

        text = Path(args.prompt_file).read_text(encoding="utf-8")
        pipe = PromptImprovementPipeline()
        # Diagnose-only: improve path with no-change still emits full diagnostic blocks
        receipt = pipe.improve(text, include_text=args.include_text)
        # Force terminal note for diagnose command
        payload = dict(receipt.payload)
        payload["command"] = "diagnose-prompt"
        Path(args.receipt).parent.mkdir(parents=True, exist_ok=True)
        write_receipt_json(Path(args.receipt).parent, receipt.receipt_sha256, payload)
        # Also write the exact requested path
        Path(args.receipt).write_text(
            json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
        print(
            json.dumps(
                {
                    "receipt_sha256": receipt.receipt_sha256,
                    "contains_raw_text": receipt.contains_raw_text,
                    "exportable": False,
                    "authority_effect": "None",
                },
                indent=2,
                sort_keys=True,
            )
        )
        return 0

    if args.command == "improve-prompt":
        from omega_pipelines.prompt_improvement import PromptImprovementPipeline
        from omega_runtimes.prompt_receipt_store import (
            write_receipt_json,
            write_receipt_yaml,
        )

        text = Path(args.prompt_file).read_text(encoding="utf-8")
        pipe = PromptImprovementPipeline()
        receipt = pipe.improve(text, include_text=args.include_text)
        Path(args.receipt).parent.mkdir(parents=True, exist_ok=True)
        Path(args.receipt).write_text(
            json.dumps(receipt.payload, ensure_ascii=False, indent=2, sort_keys=True)
            + "\n",
            encoding="utf-8",
        )
        if args.receipt_dir is not None:
            write_receipt_json(
                args.receipt_dir, receipt.receipt_sha256, receipt.payload
            )
            try:
                write_receipt_yaml(
                    args.receipt_dir, receipt.receipt_sha256, receipt.payload
                )
            except Exception as error:  # noqa: BLE001
                print(json.dumps({"yaml_warning": str(error)}))
        print(
            json.dumps(
                {
                    "receipt_sha256": receipt.receipt_sha256,
                    "terminal": receipt.payload.get("terminal", {}),
                    "contains_raw_text": receipt.contains_raw_text,
                    "exportable": False,
                    "authority_effect": "None",
                },
                indent=2,
                sort_keys=True,
            )
        )
        return 0

    if args.command == "resume":
        from omega_runtimes.durable_resume_store import DurableResumeStore

        store = DurableResumeStore(args.run_receipt)
        print(
            json.dumps(
                {
                    "root": str(Path(args.run_receipt).resolve()),
                    "entries": len(store._data),
                    "authority_effect": "None",
                },
                indent=2,
                sort_keys=True,
            )
        )
        return 0

    if args.command == "iterate":
        pipeline = OmegaResearchIterationPipeline()
        if args.proposal_bundle is not None:
            try:
                envelope = _load_proposal_bundle(Path(args.proposal_bundle))
            except (ValueError, KeyError, TypeError, json.JSONDecodeError) as error:
                print(
                    json.dumps(
                        {
                            "state": "refused",
                            "refusal_code": (
                                RefusalCode.ORPHAN_PROPOSAL.value
                                if "orphan" in str(error).casefold()
                                or "seed" in str(error).casefold()
                                else RefusalCode.UNSUPPORTED.value
                            ),
                            "refusal_message": str(error),
                            "authority_effect": "None",
                        },
                        ensure_ascii=False,
                        indent=2,
                        sort_keys=True,
                    )
                )
                return 2
            outcome = pipeline.run_proposal(envelope)
        elif args.paper is not None:
            outcome = pipeline.run_paper(
                args.paper,
                output_root=args.output_root,
                max_repairs=args.max_repairs,
                use_full_protocol=args.full_protocol,
                expected_sha256=None if not args.full_protocol else None,
            )
        else:
            outcome = pipeline.run_program(
                args.program,
                manifest=args.manifest,
                output_root=args.output_root,
                max_repairs=args.max_repairs,
                use_full_protocol=args.full_protocol,
            )
        print(
            json.dumps(
                outcome.summary_dict(), ensure_ascii=False, indent=2, sort_keys=True
            )
        )
        return 0 if outcome.refusal_code is None else 2

    if args.command == "sweep":
        coordinator = PaperSweepCoordinator(
            producer_id=args.producer_id,
            adversary_id=args.adversary_id,
            producer_model_id=args.producer_model_id,
            adversary_model_id=args.adversary_model_id,
            max_repairs=args.max_repairs,
            provisional_on_open_i3=True,
            output_root=Path(args.output_root) if args.output_root else None,
            expected_sha256=args.expected_sha256 or None,
        )
        report = coordinator.run(args.paper, run_id=args.run_id)
        print(
            json.dumps(report.to_dict(), ensure_ascii=False, indent=2, sort_keys=True)
        )
        return 0

    if args.command == "compact-runs":
        result = rcr.compact_runs(
            source_roots=args.source_root,
            output_dir=args.output_dir,
            repo_root=args.repo_root,
            include_archive=not args.no_archive,
        )
        if args.prune_source or args.confirm_prune:
            prune = rcr.prune_sources_after_verify(
                package_dir=result.output_dir,
                source_roots=args.source_root,
                confirm_prune=args.confirm_prune,
                prune_source=args.prune_source,
            )
            payload = {
                "compact": {
                    "output_dir": str(result.output_dir),
                    "root_hash": result.root_hash,
                    "archive_sha256": result.archive_sha256,
                },
                "prune": prune,
            }
        else:
            payload = {
                "output_dir": str(result.output_dir),
                "root_hash": result.root_hash,
                "archive_sha256": result.archive_sha256,
                "authority_effect": "None",
            }
        print(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "verify-run-corpus":
        report = rcr.verify_run_corpus(args.package_dir)
        print(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "compile-proof-obligation":
        finding = json.loads(Path(args.finding_json).read_text(encoding="utf-8"))
        result = compile_proof_obligation_artifact(
            output_path=args.output,
            finding=finding,
            parent_sweep_run_id=args.parent_sweep_run_id,
            verified_bundle_hash=args.verified_bundle_hash,
            base_git_commit=args.base_git_commit,
            candidate_sha256=args.candidate_sha256,
            carrier_sha256=args.carrier_sha256,
            producer_id=args.producer_id,
            producer_provider_id=args.producer_provider_id,
            required_evaluator_id=args.required_evaluator_id,
            forbidden_provider_ids=args.forbidden_provider_id,
        )
        print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "verify-proof-return":
        handoff_doc = json.loads(Path(args.handoff_json).read_text(encoding="utf-8"))
        # accept either nested or bare handoff
        handoff = (
            handoff_doc.get("handoff") if "handoff" in handoff_doc else handoff_doc
        )
        ret = json.loads(Path(args.return_json).read_text(encoding="utf-8"))
        report = pob.verify_proof_return(handoff=handoff, return_receipt=ret)
        print(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "lib-literature-lookup":
        from omega_runtimes import literature_lookup as lit

        sources = [s.strip() for s in args.sources.split(",") if s.strip()]
        receipt = lit.lookup_from_mapping(
            {
                "query": args.query,
                "doi": args.doi,
                "arxiv_id": args.arxiv_id,
                "sources": sources,
                "max_hits": args.max_hits,
                "year_min": args.year_min,
                "year_max": args.year_max,
                "require_doi": args.require_doi,
            }
        )
        if args.output:
            lit.write_receipt(args.output, receipt)
        print(json.dumps(receipt, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "lib-hypothesis-tree-create":
        from . import hypothesis_tree as ht

        tree = ht.create_tree(
            Path(args.path),
            tree_id=args.tree_id,
            artifact_paths=args.artifact,
            base_git_rev=args.base_git_rev,
            objective_name=args.objective_name,
            objective_direction=args.objective_direction,
            objective_description=args.objective_description,
            dev_evaluator={"kind": "command", "spec": args.dev_command},
            held_out_evaluator={"kind": "command", "spec": args.held_out_command},
            max_nodes=args.max_nodes,
        )
        print(json.dumps(tree, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "lib-hypothesis-tree-propose":
        from . import hypothesis_tree as ht

        tree = ht.propose_child(
            Path(args.path),
            parent_id=args.parent_id,
            hypothesis=args.hypothesis,
            node_id=args.node_id,
        )
        print(json.dumps(tree, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "lib-hypothesis-tree-score":
        from . import hypothesis_tree as ht

        tree = ht.record_scores(
            Path(args.path),
            node_id=args.node_id,
            dev_score=args.dev_score,
            held_out_score=args.held_out_score,
            evidence_paths=args.evidence,
            insight=args.insight,
            score_failed=args.score_failed,
        )
        print(json.dumps(tree, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "lib-hypothesis-tree-merge":
        from . import hypothesis_tree as ht

        tree = ht.try_merge(Path(args.path), node_id=args.node_id)
        print(json.dumps(tree, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "lib-hypothesis-tree-summary":
        from . import hypothesis_tree as ht

        summary = ht.summarize(Path(args.path))
        print(json.dumps(summary, ensure_ascii=False, indent=2, sort_keys=True))
        return 0

    if args.command == "skill-admission-scan":
        from . import skill_admission as sa

        report = sa.scan_skill_directory(Path(args.skill_dir))
        print(
            json.dumps(report.to_dict(), ensure_ascii=False, indent=2, sort_keys=True)
        )
        return 0 if report.scan_clean else 1

    if args.command == "coda-census":
        from . import coda_librarian as cl

        census = cl.census_estate(
            Path(args.repo_root), estate=Path(args.estate) if args.estate else None
        )
        if args.output:
            cl.write_census(Path(args.output), census)
        print(json.dumps(census, ensure_ascii=False, indent=2, sort_keys=True))
        return 1 if census.get("blocking_count", 0) else 0

    if args.command == "coda-check-paper":
        from . import coda_librarian as cl

        report = cl.check_paper(
            Path(args.repo_root),
            Path(args.paper),
            json_out=Path(args.json_out) if args.json_out else None,
            refresh_encyclopedia=bool(args.refresh_encyclopedia),
            run_external_gates=not bool(args.local_gates_only),
        )
        print(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True))
        print(report.get("marker", f"CODA_LIBRARIAN: {report.get('verdict')}"))
        verdict = report.get("verdict")
        if verdict == cl.PASS:
            return 0
        if verdict == cl.REPAIRABLE:
            return 1
        return 2

    if args.command == "coda-estate-paper-report":
        from . import coda_librarian as cl

        report = cl.estate_paper_report(
            Path(args.repo_root),
            estate=Path(args.estate) if args.estate else None,
            run_external_gates=bool(args.with_external_gates),
            limit=args.limit,
        )
        if args.output:
            out = Path(args.output)
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(
                json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
                encoding="utf-8",
            )
        print(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True))
        blocked = int(report.get("counts", {}).get(cl.BLOCKED, 0))
        repairable = int(report.get("counts", {}).get(cl.REPAIRABLE, 0))
        if blocked:
            return 2
        if repairable:
            return 1
        return 0

    raise SystemExit(f"unknown command: {args.command}")


if __name__ == "__main__":
    raise SystemExit(main())
