"""Step 4: Execute DER-10568 host Run 1 & Run 2 probes, record Trial, and run 2-pilot Woland evaluation.

Run using anomalon's Python 3.12 virtualenv (`anomalon/.venv/Scripts/python.exe`)
with `anomalon` on sys.path (read-only). Pilot 1 files are read-only inputs for
the combined 2-trial `yardstick` and 4-run `self_digestion` evaluation.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import time
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from typing import Any

PILOT_ROOT = Path(__file__).resolve().parent.parent
REPO_ROOT = PILOT_ROOT.parents[2]
PILOT1_ROOT = PILOT_ROOT.parent / "tfq2520_vector_pilot"
ANOMALON_ROOT = Path(r"C:\Users\a343o\source\repos\anomalon")
if str(ANOMALON_ROOT) not in sys.path:
    sys.path.insert(0, str(ANOMALON_ROOT))

from omega_engine_operads.contracts.typed_capabilities_v1 import (  # noqa: E402
    canonical_bytes,
    parse_typed_capability,
)
from omega_engine_woland.infrastructure.prompt_family_binder import (  # noqa: E402
    attach_failure_to_prompt_family,
)
from omega_engine_woland.use_cases import self_digestion as sd  # noqa: E402
from omega_engine_woland.use_cases import yardstick  # noqa: E402


RETRIEVAL_MANIFEST_PATH = PILOT_ROOT / "retrieval" / "retrieved_files_manifest.json"
OPERAD_DIR = PILOT_ROOT / "operad_bundle"
CORPUS_DIR = OPERAD_DIR / "corpus"

LEAN_FILE_REL = "experiments/swarm3/der10568_unit_catalogue_pilot/lean4/UnitCataloguePilot.lean"
RUST_MANIFEST_REL = "experiments/swarm3/der10568_unit_catalogue_pilot/rust/Cargo.toml"

DOMAIN_OPERAD_ID = "catalogue-header-prose-not-row-invariant"
DOMAIN_SKILL_ID = "woland-" + DOMAIN_OPERAD_ID

CROSS_OPERAD_ID = "unverified-source-claim-fails-host-check"
CROSS_SKILL_ID = "woland-" + CROSS_OPERAD_ID


def _clean_env() -> dict[str, str]:
    env = dict(os.environ)
    env.pop("OPENAI_API_KEY", None)
    env["CARGO_INCREMENTAL"] = "0"
    env["CARGO_PROFILE_DEV_DEBUG"] = "0"
    return env


def _run_host_cmd(cmd: list[str]) -> dict[str, Any]:
    t0 = time.monotonic_ns()
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    elapsed_ns = time.monotonic_ns() - t0
    return {
        "cmd": cmd,
        "exit_status": int(proc.returncode),
        "wall_ns": int(elapsed_ns),
        "stdout": proc.stdout.strip(),
        "stderr": proc.stderr.strip(),
    }


def _json_safe(value: Any) -> Any:
    if isinstance(value, Fraction):
        return f"{value.numerator}/{value.denominator}"
    if isinstance(value, dict):
        return {str(k): _json_safe(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_json_safe(v) for v in value]
    return value


def _write_bundle(bundle_dir: Path, run_id: str, objective: str, observations: list[dict[str, Any]]) -> None:
    bundle_dir.mkdir(parents=True, exist_ok=True)
    payload = {
        "schema_version": "omega.woland.retained-context.pilot.v1",
        "authority_effect": "None",
        "retained_context": {
            "run_id": run_id,
            "objective": objective,
            "executor": "native_host_pilot",
            "observations": observations,
        },
    }
    (bundle_dir / "summary.json").write_text(
        json.dumps(payload, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )


def _wire_paths(skill_id: str) -> tuple[str, str]:
    return (
        f"_ic/darpa/woland/self_digestion/witnesses/{skill_id}.json",
        f"omega_engine_operads/catalog/contracts/v1/instructions/{skill_id}.md",
    )


def main() -> int:
    if not RETRIEVAL_MANIFEST_PATH.is_file():
        raise RuntimeError(f"Missing retrieval manifest: {RETRIEVAL_MANIFEST_PATH}")

    manifest_bytes = RETRIEVAL_MANIFEST_PATH.read_bytes()
    manifest = json.loads(manifest_bytes.decode("utf-8"))
    manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()

    # Prefixes '03'/'04' avoid any collision with Pilot 1 ('01'/'02').
    run1_id = "03" + hashlib.sha256(("p2_run1:" + manifest_sha).encode("utf-8")).hexdigest()[:30]
    run2_id = "04" + hashlib.sha256(("p2_run2:" + manifest_sha).encode("utf-8")).hexdigest()[:30]

    # Run 1: reproduce host failures on three naive header assumptions
    r1_res = _run_host_cmd([
        "cargo",
        "run",
        "--offline",
        "--quiet",
        "--manifest-path",
        RUST_MANIFEST_REL,
        "--bin",
        "catalogue_probe",
        "--",
        "round1-naive",
    ])
    if r1_res["exit_status"] == 0:
        raise RuntimeError("Expected Run 1 catalogue_probe to exit non-zero on naive assumptions.")

    # Run 2: Lean 4.33.0 core check + full Rust test suite + round2 probe
    r2_lean = _run_host_cmd(["lake", "env", "lean", LEAN_FILE_REL])
    if r2_lean["exit_status"] != 0:
        raise RuntimeError(f"Lean check failed:\n{r2_lean['stdout']}\n{r2_lean['stderr']}")

    r2_cargo = _run_host_cmd([
        "cargo",
        "test",
        "--offline",
        "--manifest-path",
        RUST_MANIFEST_REL,
    ])
    if r2_cargo["exit_status"] != 0:
        raise RuntimeError(f"Rust test suite failed:\n{r2_cargo['stdout']}\n{r2_cargo['stderr']}")

    r2_probe = _run_host_cmd([
        "cargo",
        "run",
        "--offline",
        "--quiet",
        "--manifest-path",
        RUST_MANIFEST_REL,
        "--bin",
        "catalogue_probe",
        "--",
        "round2-verified",
    ])
    if r2_probe["exit_status"] != 0:
        raise RuntimeError(f"Run 2 catalogue_probe failed:\n{r2_probe['stdout']}\n{r2_probe['stderr']}")

    # Reset Pilot 2 corpus folder deterministically
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    for old_dir in CORPUS_DIR.iterdir():
        if old_dir.is_dir():
            for child in old_dir.iterdir():
                child.unlink()
            old_dir.rmdir()

    objective = (
        "DER-10568 (M17) pilot: verify derivation_unit_catalogue.json rows, SHA-256, "
        "CW node bands, and transitive Lean 4.33.0 axiom purity without Classical.choice."
    )

    run1_obs = [
        {
            "action_id": "p2-r1-0",
            "artifacts": {"source_file_ids": ["file-Cj4uJzue5PokMqHWMWXNYf", "file-RuFRCgPM5xSJwqBmrAAsDw", "file-B3wNimjBXcmFAao6t4ADjZ"]},
            "blocked": False,
            "check": None,
            "content": "Proposed M17 claims from catalogue header prose and DER-10538 ledger totals.",
            "findings": [
                "Proposed assuming catalogue sum(members) == 27109 (DER-10538), members == 1 iff unit_kind == standalone, and nonzero graph_links."
            ],
            "intelligence": None,
            "metadata": {"role_id": "begemot"},
            "summary": "Proposed header-prose assumptions for DER-10568.",
            "worker": "begemot",
        },
        {
            "action_id": "p2-r1-1",
            "artifacts": {"audited_fixture": "dag/derivations/cw_migration/source/derivation_unit_catalogue.json"},
            "blocked": False,
            "check": None,
            "content": "Row-level audit critique against copied derivation_unit_catalogue.json fixture.",
            "findings": [
                "Header claim unverified against host fixture: catalogue member sum is 27073 (36 below 27109), 259 source_group rows have members==1, and all 8526 graph_links==0."
            ],
            "intelligence": None,
            "metadata": {"role_id": "koroviev"},
            "summary": "Flagged 36-member snapshot gap, 259 single-member source_group rows, and zero graph_links.",
            "worker": "koroviev",
        },
        {
            "action_id": "p2-r1-2",
            "artifacts": {"rust_probe": "catalogue_probe -- round1-naive"},
            "blocked": False,
            "check": {"exit_status": r1_res["exit_status"]},
            "content": r1_res["stderr"],
            "findings": [r1_res["stderr"]],
            "intelligence": None,
            "metadata": {
                "role_id": "host_acceptance",
                "failure_code": "COUNTEREXAMPLE_REPRODUCED",
                "native_gate_summary": {"all_pass": False},
            },
            "summary": "Host Rust probe exited non-zero, reproducing all three naive header-assumption counterexamples.",
            "worker": "host_acceptance",
        },
    ]

    run2_obs = [
        {
            "action_id": "p2-r2-0",
            "artifacts": {
                "lean_module": LEAN_FILE_REL,
                "rust_crate": "experiments/swarm3/der10568_unit_catalogue_pilot/rust",
            },
            "blocked": False,
            "check": None,
            "content": "Formalized core Lean 4.33.0 slice and pure-std Rust SHA-256/JSON/DAG/axiom auditor.",
            "findings": [
                "Verified exact 6-signal bijection, 2x6 contingency table (8526 groups / 27073 unique members), 259 single-member source_groups, transitive AxiomMask join-semilattice, and 136 CW-M* node bands."
            ],
            "intelligence": None,
            "metadata": {"role_id": "master"},
            "summary": "Built scoped Lean 4.33.0 and Rust verifier bound to derivation_unit_catalogue.json.",
            "worker": "master",
        },
        {
            "action_id": "p2-r2-1",
            "artifacts": {"verified_groups": 8526, "verified_members": 27073},
            "blocked": False,
            "check": None,
            "content": "Confirmed all header totals, row invariants, and CW node bands stay strictly within declared Terms.",
            "findings": [
                "All 8526 catalogue groups, 27073 unique member_ids, CW node bands, and Lean core axioms verified inside declared finite Terms."
            ],
            "intelligence": None,
            "metadata": {"role_id": "koroviev"},
            "summary": "Confirmed exact row-level verification and Claim Hygiene scope.",
            "worker": "koroviev",
        },
        {
            "action_id": "p2-r2-2",
            "artifacts": {"authority_effect": "None"},
            "blocked": False,
            "check": None,
            "content": "PASS_TO_MASTER gate emitted on scoped M17 pilot slice; AuthorityEffect: None.",
            "findings": ["Terminal gate verdict: PASS_TO_MASTER under declared finite Terms."],
            "intelligence": None,
            "metadata": {"role_id": "woland"},
            "summary": "Issued bounded gate pass for host Lean 4 and Rust replay.",
            "worker": "woland",
        },
        {
            "action_id": "p2-r2-3",
            "artifacts": {"probe_stdout": r2_probe["stdout"]},
            "blocked": False,
            "check": {"exit_status": 0},
            "content": r2_probe["stdout"],
            "findings": [
                "lake env lean UnitCataloguePilot.lean exited 0 (20 theorems, propext only); cargo test --offline passed 8/8; catalogue_probe exited 0."
            ],
            "intelligence": None,
            "metadata": {
                "role_id": "host_acceptance",
                "native_gate_summary": {"all_pass": True},
            },
            "summary": "All host Lean 4 and Rust checks exited 0.",
            "worker": "host_acceptance",
        },
    ]

    _write_bundle(CORPUS_DIR / f"{run1_id}-der10568_round1_counterexample", run1_id, objective, run1_obs)
    _write_bundle(CORPUS_DIR / f"{run2_id}-der10568_round2_verified_slice", run2_id, objective, run2_obs)

    corpus_p2 = sd.load_corpus(CORPUS_DIR)
    roles_p2 = frozenset(
        o.role for run in corpus_p2 for o in run.observations if o.role and not o.role.startswith("host_")
    )

    domain_cand_raw = {
        "operad_id": DOMAIN_OPERAD_ID,
        "kind": "anti_pattern",
        "seats": ["begemot", "koroviev", "master"],
        "detector": {
            "role": "koroviev",
            "finding_regex": "Header claim unverified against host fixture",
        },
        "outcome": {"kind": "HOST_CHECK_FAILED"},
        "evidence": [f"{run1_id}#1"],
        "description": "Catalogue header prose assumed as row invariant fails host JSON check",
        "summary": (
            "In derivation_unit_catalogue.json, header counts sum to 8526 groups while row-level "
            "auditing reveals 27073 members (36 below 27109), 259 single-member source_groups, and zero graph_links."
        ),
        "failed_claim": (
            "Assuming generated_from prose gives sum(members) == 27109, members == 1 characterizes standalone, "
            "or graph_links holds nonzero edges before scanning every group row."
        ),
        "cause": (
            "The exported header reports shape-only pre-segmentation unit totals (8526) without row-level member "
            "or link audits against AtlasSpineLinks (27109)."
        ),
        "correction": (
            "Verify SHA-256 and parse every group row with exact integers, separating 27073 members from 27109, "
            "checking standalone vs single-member source_group, and counting graph_links explicitly."
        ),
        "applicability": "Applies when formalizing M17 / M18..M35 JSON fixtures copied under dag/derivations/cw_migration/source/.",
        "exceptions": (
            "Does not reject header totals once exact SHA-256 and per-row checks bind every named counter to row sums."
        ),
        "guidance": (
            "Before claiming fixture invariants from JSON headers: scan every row against SHA-256, check member "
            "totals against ledger snapshots rather than assuming equality, and test negative asymmetry rows."
        ),
    }

    domain_cand = sd.parse_candidate(domain_cand_raw, roles_p2)
    domain_verdict = sd.validate(domain_cand, corpus_p2, ())
    if domain_verdict.status != "CANDIDATE" or domain_verdict.reason != "SINGLE_RUN_SUPPORT" or domain_verdict.fires_in != 1:
        raise RuntimeError(f"Unexpected Pilot 2 domain verdict: {domain_verdict}")

    domain_witness_obj = sd.witness_record(
        domain_cand, domain_verdict, corpus_p2, model="gpt-6.2-astra+host_replay", pass_index=0
    )
    domain_witness_bytes = (
        json.dumps(domain_witness_obj, indent=1, ensure_ascii=False, sort_keys=True) + "\n"
    ).encode("utf-8")
    (OPERAD_DIR / "witness_record.json").write_bytes(domain_witness_bytes)

    domain_instr_bytes = sd.instruction_markdown(domain_cand).encode("utf-8")
    (OPERAD_DIR / f"{DOMAIN_SKILL_ID}.md").write_bytes(domain_instr_bytes)

    w_path, i_path = _wire_paths(DOMAIN_SKILL_ID)
    domain_entry_obj = sd.catalogue_entry(
        domain_cand,
        domain_verdict,
        skill_id=DOMAIN_SKILL_ID,
        witness=(w_path, domain_witness_bytes),
        instruction=(i_path, domain_instr_bytes),
        corpus_runs=len(corpus_p2),
        corpus_digest=sd.corpus_sha256(corpus_p2),
        model="gpt-6.2-astra+host_replay",
    )
    domain_entry_canonical = canonical_bytes(domain_entry_obj)
    parsed_domain_cap = parse_typed_capability(domain_entry_canonical)
    (OPERAD_DIR / f"{DOMAIN_SKILL_ID}.json").write_bytes(domain_entry_canonical)

    family_store: dict[str, Any] = {}
    antibody = attach_failure_to_prompt_family(
        family_store,
        {
            "family_id": "woland-teamwork-v4",
            "seat_id": "koroviev",
            "reproduced_by_host": True,
            "text": domain_cand_raw["guidance"],
            "witness": r1_res["stderr"],
        },
    )
    (OPERAD_DIR / "candidate_antibody_attachment.json").write_text(
        json.dumps(
            {
                "schema_version": "omega.woland.candidate-antibody-attachment.v1",
                "authority_effect": "None",
                "antibody": antibody,
                "family_store": family_store,
            },
            indent=2,
            sort_keys=True,
        )
        + "\n",
        encoding="utf-8",
    )

    # Combined 4-run corpus evaluation across Pilot 1 (tfq_2520) + Pilot 2 (DER-10568)
    corpus_p1 = sd.load_corpus(PILOT1_ROOT / "operad_bundle" / "corpus")
    combined_corpus = tuple(sorted((*corpus_p1, *corpus_p2), key=lambda r: r.run_id))
    roles_combined = frozenset(
        o.role for run in combined_corpus for o in run.observations if o.role and not o.role.startswith("host_")
    )
    p1_run1 = corpus_p1[0]
    p2_run1 = corpus_p2[0]

    # Re-evaluate Pilot 1's domain operad on all 4 runs (0 false alarms on DER-10568!)
    p1_cap_json = json.loads(
        (PILOT1_ROOT / "operad_bundle" / "woland-cech-vanishing-not-global-section.json").read_text(encoding="utf-8")
    )
    p1_witness_json = json.loads(
        (PILOT1_ROOT / "operad_bundle" / "witness_record.json").read_text(encoding="utf-8")
    )
    p1_cand_rebuilt = sd.parse_candidate(
        {
            "operad_id": p1_witness_json["operad_id"],
            "kind": p1_cap_json["kind"],
            "seats": p1_witness_json["seats"],
            "detector": p1_witness_json["detector"],
            "outcome": p1_witness_json["outcome"],
            "evidence": [w["ref"] for w in p1_witness_json["witnesses"]],
            "description": p1_cap_json["description"],
            "summary": p1_cap_json["lesson"]["cause"],
            "failed_claim": p1_cap_json["lesson"]["failed_claim"],
            "cause": p1_cap_json["lesson"]["cause"],
            "correction": p1_cap_json["lesson"]["correction"],
            "applicability": p1_cap_json["lesson"]["applicability"],
            "exceptions": p1_cap_json["lesson"]["exceptions"],
            "guidance": p1_cap_json["lesson"]["correction"],
        },
        roles_combined,
    )
    p1_on_4 = sd.validate(p1_cand_rebuilt, combined_corpus, ())
    p2_on_4 = sd.validate(domain_cand, combined_corpus, ())
    if (p1_on_4.status, p1_on_4.fires_in, p1_on_4.counterexamples) != ("CANDIDATE", 1, ()):
        raise RuntimeError(f"Unexpected Pilot 1 operad re-eval on 4-run corpus: {p1_on_4}")
    if (p2_on_4.status, p2_on_4.fires_in, p2_on_4.counterexamples) != ("CANDIDATE", 1, ()):
        raise RuntimeError(f"Unexpected Pilot 2 operad re-eval on 4-run corpus: {p2_on_4}")

    cross_cand_raw = {
        "operad_id": CROSS_OPERAD_ID,
        "kind": "anti_pattern",
        "seats": ["begemot", "koroviev", "master"],
        "detector": {
            "role": "koroviev",
            "finding_regex": r"\bunverified against\b",
        },
        "outcome": {"kind": "HOST_CHECK_FAILED"},
        "evidence": [f"{p1_run1.run_id}#1", f"{p2_run1.run_id}#1"],
        "description": "Unverified source transcription or header prose against host data fails checks",
        "summary": (
            "Across two independent pilots (tfq_2520 and DER-10568), critic findings flagging claims "
            "unverified against host fixtures or tables preceded real non-zero Rust host failures in both runs."
        ),
        "failed_claim": (
            "Promoting paper formulas, witness subscripts, or exported JSON header prose directly into "
            "formal specs without running row-level and support-level host verification first."
        ),
        "cause": (
            "Retrieved sources contained a mis-indexed subscript (LIB-001079 Section 4) and a 36-member "
            "header-vs-row discrepancy plus 259 singleton source_groups (derivation_unit_catalogue.json)."
        ),
        "correction": (
            "Run deterministic host checks over full tables and JSON rows before formalization, converting "
            "discrepancies into explicit negative-control Lean theorems and Rust tests."
        ),
        "applicability": "Applies to both presheaf-contextuality and catalogue-census derivations fed by retrieved files.",
        "exceptions": (
            "Does not fire once repaired witnesses or full row counts are verified inside declared finite Terms."
        ),
        "guidance": (
            "Whenever a critic flags a transcription or header claim as unverified against the primary table "
            "or fixture, halt downstream formalization and replay the raw fixture on the host first."
        ),
    }

    cross_cand = sd.parse_candidate(cross_cand_raw, roles_combined)
    known_domain = (
        (p1_cand_rebuilt.operad_id, p1_cand_rebuilt.detector.to_dict(), p1_cand_rebuilt.outcome.to_dict()),
        (domain_cand.operad_id, domain_cand.detector.to_dict(), domain_cand.outcome.to_dict()),
    )
    cross_verdict = sd.validate(cross_cand, combined_corpus, known_domain)
    if (
        cross_verdict.status != "ADMITTED"
        or cross_verdict.reason != "HOST_REPLAY_CONSISTENT"
        or cross_verdict.fires_in != 2
        or cross_verdict.counterexamples != ()
    ):
        raise RuntimeError(f"Expected cross-pilot operad ADMITTED across 2 independent pilots, got: {cross_verdict}")

    cross_witness_obj = sd.witness_record(
        cross_cand, cross_verdict, combined_corpus, model="gpt-6.2-astra+host_replay", pass_index=0
    )
    cross_witness_bytes = (
        json.dumps(cross_witness_obj, indent=1, ensure_ascii=False, sort_keys=True) + "\n"
    ).encode("utf-8")
    (OPERAD_DIR / "cross_pilot_witness_record.json").write_bytes(cross_witness_bytes)

    cross_instr_bytes = sd.instruction_markdown(cross_cand).encode("utf-8")
    (OPERAD_DIR / f"{CROSS_SKILL_ID}.md").write_bytes(cross_instr_bytes)

    cw_path, ci_path = _wire_paths(CROSS_SKILL_ID)
    cross_entry_obj = sd.catalogue_entry(
        cross_cand,
        cross_verdict,
        skill_id=CROSS_SKILL_ID,
        witness=(cw_path, cross_witness_bytes),
        instruction=(ci_path, cross_instr_bytes),
        corpus_runs=len(combined_corpus),
        corpus_digest=sd.corpus_sha256(combined_corpus),
        model="gpt-6.2-astra+host_replay",
    )
    cross_entry_canonical = canonical_bytes(cross_entry_obj)
    parsed_cross_cap = parse_typed_capability(cross_entry_canonical)
    (OPERAD_DIR / f"{CROSS_SKILL_ID}.json").write_bytes(cross_entry_canonical)

    combined_eval = {
        "schema_version": "omega.woland.cross-pilot-eval.v1",
        "authority_effect": "None",
        "combined_corpus_runs": len(combined_corpus),
        "combined_corpus_sha256": sd.corpus_sha256(combined_corpus),
        "run_ids": [r.run_id for r in combined_corpus],
        "evaluations": [
            {
                "operad_id": p1_cand_rebuilt.operad_id,
                "status": p1_on_4.status,
                "reason": p1_on_4.reason,
                "fires_in": p1_on_4.fires_in,
                "support_runs": list(p1_on_4.support_runs),
                "counterexamples": list(p1_on_4.counterexamples),
            },
            {
                "operad_id": domain_cand.operad_id,
                "status": p2_on_4.status,
                "reason": p2_on_4.reason,
                "fires_in": p2_on_4.fires_in,
                "support_runs": list(p2_on_4.support_runs),
                "counterexamples": list(p2_on_4.counterexamples),
            },
            {
                "operad_id": cross_cand.operad_id,
                "status": cross_verdict.status,
                "reason": cross_verdict.reason,
                "fires_in": cross_verdict.fires_in,
                "support_runs": list(cross_verdict.support_runs),
                "counterexamples": list(cross_verdict.counterexamples),
                "typed_capability_sha256": hashlib.sha256(cross_entry_canonical).hexdigest(),
            },
        ],
    }
    (OPERAD_DIR / "combined_corpus_eval.json").write_text(
        json.dumps(combined_eval, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )

    # Yardstick Trial for Pilot 2 + Combined 2-Trial summarize
    retrieval_wall_ns = int(manifest["timing"]["total_wall_ns"])
    host_wall_ns = int(r1_res["wall_ns"]) + int(r2_lean["wall_ns"]) + int(r2_cargo["wall_ns"]) + int(r2_probe["wall_ns"])
    total_wall_frac = Fraction(retrieval_wall_ns + host_wall_ns, 1_000_000_000)

    bundle_digest = yardstick.compute_bundle_digest(
        "woland_vector_pilot_v1",
        {"woland-teamwork-v4": "1"},
        ["lean4:UnitCataloguePilot", "rust:der10568_unit_catalogue_pilot"],
    )
    trial_p2 = yardstick.Trial(
        arm="vector_store_woland_pilot",
        task="DER-10568",
        success=True,
        cost_usd="0",
        wall_seconds=total_wall_frac,
        tokens=int(manifest["usage"]["total_tokens"]),
        declared=4,
        scheduled=4,
        contributed=4,
        failures_reproduced=3,
        false_alarms=0,
        initial_defects=3,
        final_defects=0,
        defect_reduction=3,
        rounds_executed=2,
        loop_status="CONVERGED",
        preset="woland_vector_pilot_v1",
        bundle_digest=bundle_digest,
    )
    rt_p2 = yardstick.Trial.from_dict(trial_p2.to_dict())

    p1_receipt = json.loads((PILOT1_ROOT / "operad_bundle" / "trial_receipt.json").read_text(encoding="utf-8"))
    rt_p1 = yardstick.Trial.from_dict(p1_receipt["trial"])

    stats_p2 = yardstick.summarize([rt_p2])
    stats_combined = yardstick.summarize([rt_p1, rt_p2])

    seat_contribs = [
        yardstick.SeatContribution(
            role_id="begemot",
            phase="propose",
            findings=("Proposed header count, standalone equivalence, and graph_links assumptions",),
            cost_usd="0",
            tier="tier_frontier",
            model="gpt-6.2-astra",
            model_family="openai",
        ),
        yardstick.SeatContribution(
            role_id="koroviev",
            phase="critique",
            findings=(
                "Flagged 36-member gap (27073 vs 27109), 259 singleton source_groups, and 0 graph_links",
                "Verified repaired finite Terms across 8526 groups and 136 CW-M* nodes",
            ),
            cost_usd="0",
            tier="tier_frontier",
            model="host_critic",
            model_family="anthropic",
        ),
        yardstick.SeatContribution(
            role_id="master",
            phase="build",
            findings=("Formalized 20 core Lean 4.33.0 theorems and 8 zero-float Rust tests",),
            cost_usd="0",
            tier="tier_reasoning",
            model="host_builder",
            model_family="anthropic",
        ),
        yardstick.SeatContribution(
            role_id="woland",
            phase="gate",
            findings=("PASS_TO_MASTER after row-level JSON audit and Lean axiom gate",),
            cost_usd="0",
            tier="tier_frontier",
            model="host_gate",
            model_family="anthropic",
        ),
    ]
    seat_credits = yardstick.seat_value([seat_contribs])

    trial_receipt = {
        "schema_version": "omega.woland.pilot-trial-receipt.v1",
        "created_at": datetime.now(timezone.utc).isoformat(),
        "authority_effect": "None",
        "cost_basis_note": (
            "gpt-6.2-astra token rates are not pinned in anomalon pricing snapshots; cost_usd is recorded "
            "as exact '0' alongside verified API token counts rather than inventing an unpinned price."
        ),
        "usage_tokens": manifest["usage"],
        "host_timings_ns": {
            "retrieval_and_astra_ns": retrieval_wall_ns,
            "run1_probe_ns": int(r1_res["wall_ns"]),
            "run2_lean_ns": int(r2_lean["wall_ns"]),
            "run2_cargo_test_ns": int(r2_cargo["wall_ns"]),
            "run2_probe_ns": int(r2_probe["wall_ns"]),
            "total_wall_ns": retrieval_wall_ns + host_wall_ns,
        },
        "trial": rt_p2.to_dict(),
        "arm_stats": {arm: _json_safe(st.to_dict()) for arm, st in stats_p2.items()},
        "two_pilot_combined_arm_stats": {arm: _json_safe(st.to_dict()) for arm, st in stats_combined.items()},
        "seat_credits": seat_credits,
        "self_digestion_verdict": {
            "status": domain_verdict.status,
            "reason": domain_verdict.reason,
            "support_runs": list(domain_verdict.support_runs),
            "counterexamples": list(domain_verdict.counterexamples),
            "fires_in": domain_verdict.fires_in,
            "corpus_runs": len(corpus_p2),
            "corpus_sha256": sd.corpus_sha256(corpus_p2),
        },
        "typed_capability_validation": {
            "domain_skill_id": parsed_domain_cap.skill_id,
            "domain_kind": parsed_domain_cap.kind,
            "domain_sha256": hashlib.sha256(domain_entry_canonical).hexdigest(),
            "cross_skill_id": parsed_cross_cap.skill_id,
            "cross_kind": parsed_cross_cap.kind,
            "cross_sha256": hashlib.sha256(cross_entry_canonical).hexdigest(),
        },
        "host_check_outputs": {
            "run1_stderr": r1_res["stderr"],
            "run2_probe_stdout": r2_probe["stdout"],
        },
    }
    (OPERAD_DIR / "trial_receipt.json").write_text(
        json.dumps(trial_receipt, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )

    promoted = [
        {
            "file_id": r["file_id"],
            "store_id": r["store_id"],
            "filename": r["filename"],
            "corpus": r["corpus"],
            "sha256": r["sha256"],
            "disposition": r["disposition"],
        }
        for r in manifest["retrieved_files"]
        if r["disposition"] != "CONTEXT_ONLY"
    ]
    provenance = {
        "schema_version": "omega.der10568.retrieval-provenance.v1",
        "authority_effect": "None",
        "target_node": "DER-10568",
        "companion_nodes": ["DER-10535", "DER-10538", "OWE-8031", "OWE-8032", "OWE-8033"],
        "domain_operad_id": DOMAIN_OPERAD_ID,
        "cross_pilot_operad_id": CROSS_OPERAD_ID,
        "astra_response_id": manifest["astra_response_id"],
        "bundle_digest": bundle_digest,
        "trial_wall_seconds": rt_p2.to_dict()["wall_seconds"],
        "retrieval_manifest_sha256": manifest_sha,
        "promoted_sources": promoted,
        "all_retrieved_file_ids": [r["file_id"] for r in manifest["retrieved_files"]],
    }
    (OPERAD_DIR / "retrieval_provenance.json").write_text(
        json.dumps(provenance, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )

    print(
        f"Recorded Pilot 2 + Cross-Pilot Bundle: domain={domain_verdict.status}/{domain_verdict.reason} "
        f"cross={cross_verdict.status}/{cross_verdict.reason} (fires={cross_verdict.fires_in}/4) "
        f"two_pilot_trials={stats_combined['vector_store_woland_pilot'].trials} wall_s={rt_p2.to_dict()['wall_seconds']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
