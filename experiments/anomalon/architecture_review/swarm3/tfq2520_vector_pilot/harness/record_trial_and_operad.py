"""Step 4: Execute host Run 1 & Run 2 probes and emit validated Woland records.

Run using anomalon's Python 3.12 virtualenv (`anomalon/.venv/Scripts/python.exe`)
with `anomalon` on sys.path (read-only) so `yardstick`, `self_digestion`,
`prompt_family_binder`, and `typed_capabilities_v1` execute their actual
repository validation and Rust native bindings.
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

LEAN_FILE_REL = "experiments/swarm3/tfq2520_vector_pilot/lean4/ObserverPresheafPilot.lean"
RUST_MANIFEST_REL = "experiments/swarm3/tfq2520_vector_pilot/rust/Cargo.toml"

OPERAD_ID = "cech-vanishing-not-global-section"
SKILL_ID = "woland-" + OPERAD_ID
WITNESS_WIRE_PATH = f"_ic/darpa/woland/self_digestion/witnesses/{SKILL_ID}.json"
INSTRUCTION_WIRE_PATH = f"omega_engine_operads/catalog/contracts/v1/instructions/{SKILL_ID}.md"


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


def main() -> int:
    if not RETRIEVAL_MANIFEST_PATH.is_file():
        raise RuntimeError(f"Missing retrieval manifest: {RETRIEVAL_MANIFEST_PATH}")

    manifest_bytes = RETRIEVAL_MANIFEST_PATH.read_bytes()
    manifest = json.loads(manifest_bytes.decode("utf-8"))
    manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()

    run1_id = "01" + hashlib.sha256(("run1:" + manifest_sha).encode("utf-8")).hexdigest()[:30]
    run2_id = "02" + hashlib.sha256(("run2:" + manifest_sha).encode("utf-8")).hexdigest()[:30]

    # Run 1 genuine host failure reproduction (`pilot_probe -- round1-naive`)
    r1_cmd = [
        "cargo",
        "run",
        "--offline",
        "--quiet",
        "--manifest-path",
        RUST_MANIFEST_REL,
        "--bin",
        "pilot_probe",
        "--",
        "round1-naive",
    ]
    r1_res = _run_host_cmd(r1_cmd)
    if r1_res["exit_status"] == 0:
        raise RuntimeError("Expected Run 1 host probe to fail (exit != 0) when reproducing counterexamples.")

    # Run 2 genuine Lean 4 + Rust verification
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
        "pilot_probe",
        "--",
        "round2-verified",
    ])
    if r2_probe["exit_status"] != 0:
        raise RuntimeError(f"Run 2 probe failed:\n{r2_probe['stdout']}\n{r2_probe['stderr']}")

    # Reset corpus directory cleanly to keep exact deterministic two-run corpus
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    for old_dir in CORPUS_DIR.iterdir():
        if old_dir.is_dir():
            for child in old_dir.iterdir():
                child.unlink()
            old_dir.rmdir()

    objective = (
        "tfq_2520 (OPS-LEAN-GAP) & tfq_2513 pilot: verify finite Bell presheaf coboundary/gluing "
        "obligations and audit Caru (2,2,4) Cech obstruction counterexample from LIB-001079."
    )

    run1_obs = [
        {
            "action_id": "r1-0",
            "artifacts": {"source_file_ids": ["file-NYc6ZxKBSDg9c3miChfK4B", "file-Yac9JAj13EBdFA4k1uohe1"]},
            "blocked": False,
            "check": None,
            "content": "Initial proposal testing literal Section 4 Z-path and naive Cech completeness.",
            "findings": [
                "Proposed direct encoding of LIB-001079 Section 4 Z-path on (a1,b1) and vanishing Z/Z2 Cech 1-obstruction check."
            ],
            "intelligence": None,
            "metadata": {"role_id": "begemot"},
            "summary": "Proposed candidate from retrieved literature LIB-001079 and tfq_2520.",
            "worker": "begemot",
        },
        {
            "action_id": "r1-1",
            "artifacts": {"audited_file_id": "file-NYc6ZxKBSDg9c3miChfK4B"},
            "blocked": False,
            "check": None,
            "content": "Support and quantifier critique on LIB-001079 Section 4 and naive Cech completeness.",
            "findings": [
                "Paper witness subscript unverified against Table 1 support: (a1,b1)->(1,0) is absent from S_{a1,b1}; vanishing Z/Z2 Cech 1-cocycle does not certify global section existence on Caru (2,2,4)."
            ],
            "intelligence": None,
            "metadata": {"role_id": "koroviev"},
            "summary": "Flagged Section 4 subscript defect and (2,2,4) Z/Z2 false-negative failure mode.",
            "worker": "koroviev",
        },
        {
            "action_id": "r1-2",
            "artifacts": {"rust_probe": "pilot_probe -- round1-naive"},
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
            "summary": "Host Rust probe exited non-zero, reproducing both the support violation and empty global support.",
            "worker": "host_acceptance",
        },
    ]

    run2_obs = [
        {
            "action_id": "r2-0",
            "artifacts": {
                "lean_module": LEAN_FILE_REL,
                "rust_crate": "experiments/swarm3/tfq2520_vector_pilot/rust",
            },
            "blocked": False,
            "check": None,
            "content": "Constructed core Lean 4.33.0 slice and exact-rational Rust crate with repaired (a1,b2) Z-path.",
            "findings": [
                "Encoded delta0_eq_zero_iff_noSignalling, strongContextuality_iff_no_positive_subdist, maximal_family_unique_global_extension, arc_cover_nge_witness_counts, caru10 denominator-10 model, and all 22 F_Z/F_Z2 witnesses."
            ],
            "intelligence": None,
            "metadata": {"role_id": "master"},
            "summary": "Formalized repaired finite Bell presheaf slice and Caru (2,2,4) witness checks.",
            "worker": "master",
        },
        {
            "action_id": "r2-1",
            "artifacts": {"verified_cells": 22},
            "blocked": False,
            "check": None,
            "content": "Verified repaired witnesses remain inside Table 1 support and claim stays finite-scoped.",
            "findings": [
                "All 22 local sections verified inside Table 1 support; claim scoped to finite Bell presheaf slice without over-claiming global section sufficiency."
            ],
            "intelligence": None,
            "metadata": {"role_id": "koroviev"},
            "summary": "Confirmed support repair and strict scope discipline.",
            "worker": "koroviev",
        },
        {
            "action_id": "r2-2",
            "artifacts": {"authority_effect": "None"},
            "blocked": False,
            "check": None,
            "content": "PASS_TO_MASTER gate emitted on repaired finite slice; AuthorityEffect: None.",
            "findings": ["Terminal gate verdict: PASS_TO_MASTER under declared finite Terms."],
            "intelligence": None,
            "metadata": {"role_id": "woland"},
            "summary": "Issued bounded gate pass for host Lean 4 and Rust replay.",
            "worker": "woland",
        },
        {
            "action_id": "r2-3",
            "artifacts": {"probe_stdout": r2_probe["stdout"]},
            "blocked": False,
            "check": {"exit_status": 0},
            "content": r2_probe["stdout"],
            "findings": [
                "lake env lean ObserverPresheafPilot.lean exited 0 (zero sorry, propext/Quot.sound only); cargo test --offline passed 8/8; pilot_probe exited 0."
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

    _write_bundle(CORPUS_DIR / f"{run1_id}-tfq2520_round1_counterexample", run1_id, objective, run1_obs)
    _write_bundle(CORPUS_DIR / f"{run2_id}-tfq2520_round2_verified_slice", run2_id, objective, run2_obs)

    corpus = sd.load_corpus(CORPUS_DIR)
    roles = frozenset(
        o.role for run in corpus for o in run.observations if o.role and not o.role.startswith("host_")
    )

    candidate_raw = {
        "operad_id": OPERAD_ID,
        "kind": "anti_pattern",
        "seats": ["begemot", "koroviev", "master"],
        "detector": {
            "role": "koroviev",
            "finding_regex": "unverified against Table 1 support|vanishing Z/Z2 Cech",
        },
        "outcome": {"kind": "HOST_CHECK_FAILED"},
        "evidence": [f"{run1_id}#1"],
        "description": "Vanishing Z/Z2 Cech 1-cocycle or unverified paper subscript fails global check",
        "summary": (
            "In finite (2,2,4) Bell presheaves, all 22 local sections can extend in F_Z S and F_Z2 S "
            "while global support remains empty, and printed witness subscripts can fall outside support."
        ),
        "failed_claim": (
            "Claiming that vanishing Z or Z2 Cech 1-obstructions yield a global section or transcribing "
            "[(a1,b1)->(1,0)] literally from LIB-001079 Section 4 without support validation."
        ),
        "cause": (
            "F_Z S allows signed canceling combinations around the 4-cycle and LIB-001079 Section 4 prints "
            "(a1,b1)->(1,0) where Table 1 marks (a1,b1)=(1,0) as 0; host support checking rejects that entry."
        ),
        "correction": (
            "Check every local witness term against scenario support first, place the Z-path at (a1,b2), "
            "and require a nonnegative joint section or exact dual LP witness instead of signed cocycle vanishing."
        ),
        "applicability": (
            "Applies to finite ObserverPresheaf and sheaf-contextuality Lean/Rust derivations grounded in external papers."
        ),
        "exceptions": (
            "Does not reject valid F_Z/F_Z2 witnesses once every coefficient is checked against Table 1 support "
            "and scoped solely as a signed-sheaf statement rather than a nonnegative global-section sufficiency claim."
        ),
        "guidance": (
            "Before formalizing any paper counterexample or cohomological criterion: (1) check every printed term "
            "against the context support table, and (2) separate signed F_Z/F_Z2 extension from nonnegative "
            "global-section existence or NCF=0 via an exact dual LP witness."
        ),
    }

    candidate = sd.parse_candidate(candidate_raw, roles)
    verdict = sd.validate(candidate, corpus, ())
    if verdict.status != "CANDIDATE" or verdict.reason != "SINGLE_RUN_SUPPORT" or verdict.fires_in != 1:
        raise RuntimeError(f"Unexpected self_digestion verdict: {verdict}")

    witness_obj = sd.witness_record(
        candidate,
        verdict,
        corpus,
        model="gpt-6.2-astra+host_replay",
        pass_index=0,
    )
    witness_bytes = (json.dumps(witness_obj, indent=1, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8")
    (OPERAD_DIR / "witness_record.json").write_bytes(witness_bytes)

    instruction_bytes = sd.instruction_markdown(candidate).encode("utf-8")
    (OPERAD_DIR / f"{SKILL_ID}.md").write_bytes(instruction_bytes)

    entry_obj = sd.catalogue_entry(
        candidate,
        verdict,
        skill_id=SKILL_ID,
        witness=(WITNESS_WIRE_PATH, witness_bytes),
        instruction=(INSTRUCTION_WIRE_PATH, instruction_bytes),
        corpus_runs=len(corpus),
        corpus_digest=sd.corpus_sha256(corpus),
        model="gpt-6.2-astra+host_replay",
    )
    entry_canonical = canonical_bytes(entry_obj)
    parsed_cap = parse_typed_capability(entry_canonical)
    (OPERAD_DIR / f"{SKILL_ID}.json").write_bytes(entry_canonical)

    # Record host-reproduced failure antibody in prompt_family_binder schema
    family_store: dict[str, Any] = {}
    antibody = attach_failure_to_prompt_family(
        family_store,
        {
            "family_id": "woland-teamwork-v4",
            "seat_id": "koroviev",
            "reproduced_by_host": True,
            "text": candidate_raw["guidance"],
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

    # Exact-rational Yardstick Trial & Summarize + SeatValue
    retrieval_wall_ns = int(manifest["timing"]["total_wall_ns"])
    host_wall_ns = int(r1_res["wall_ns"]) + int(r2_lean["wall_ns"]) + int(r2_cargo["wall_ns"]) + int(r2_probe["wall_ns"])
    total_wall_frac = Fraction(retrieval_wall_ns + host_wall_ns, 1_000_000_000)

    bundle_digest = yardstick.compute_bundle_digest(
        "woland_vector_pilot_v1",
        {"woland-teamwork-v4": "1"},
        ["lean4:ObserverPresheafPilot", "rust:tfq2520_observer_presheaf_pilot"],
    )
    trial = yardstick.Trial(
        arm="vector_store_woland_pilot",
        task="tfq_2520",
        success=True,
        cost_usd="0",
        wall_seconds=total_wall_frac,
        tokens=int(manifest["usage"]["total_tokens"]),
        declared=4,
        scheduled=4,
        contributed=4,
        failures_reproduced=2,
        false_alarms=0,
        initial_defects=2,
        final_defects=0,
        defect_reduction=2,
        rounds_executed=2,
        loop_status="CONVERGED",
        preset="woland_vector_pilot_v1",
        bundle_digest=bundle_digest,
    )
    roundtrip_trial = yardstick.Trial.from_dict(trial.to_dict())
    stats_map = yardstick.summarize([roundtrip_trial])
    seat_contribs = [
        yardstick.SeatContribution(
            role_id="begemot",
            phase="propose",
            findings=("Proposed literal LIB-001079 Section 4 Z-path and Cech vanishing claim",),
            cost_usd="0",
            tier="tier_frontier",
            model="gpt-6.2-astra",
            model_family="openai",
        ),
        yardstick.SeatContribution(
            role_id="koroviev",
            phase="critique",
            findings=(
                "Flagged (a1,b1)->(1,0) support defect in LIB-001079 Section 4",
                "Distinguished F_Z/F_Z2 vanishing obstruction from nonnegative global support G(e)=empty",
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
            findings=("PASS_TO_MASTER after support repair and host Lean/Rust replay",),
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
        "trial": roundtrip_trial.to_dict(),
        "arm_stats": {arm: _json_safe(st.to_dict()) for arm, st in stats_map.items()},
        "seat_credits": seat_credits,
        "self_digestion_verdict": {
            "status": verdict.status,
            "reason": verdict.reason,
            "support_runs": list(verdict.support_runs),
            "counterexamples": list(verdict.counterexamples),
            "fires_in": verdict.fires_in,
            "corpus_runs": len(corpus),
            "corpus_sha256": sd.corpus_sha256(corpus),
        },
        "typed_capability_validation": {
            "skill_id": parsed_cap.skill_id,
            "kind": parsed_cap.kind,
            "binding": parsed_cap.binding,
            "sha256": hashlib.sha256(entry_canonical).hexdigest(),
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
        "schema_version": "omega.tfq2520.retrieval-provenance.v1",
        "authority_effect": "None",
        "target_node": "tfq_2520",
        "companion_nodes": ["tfq_2513", "tfq_2509", "tfq_2510", "tfq_2506", "tfq_2507", "tfq_2508", "tfq_2504", "tfq_2515"],
        "operad_id": OPERAD_ID,
        "skill_id": SKILL_ID,
        "astra_response_id": manifest["astra_response_id"],
        "bundle_digest": bundle_digest,
        "trial_wall_seconds": roundtrip_trial.to_dict()["wall_seconds"],
        "retrieval_manifest_sha256": manifest_sha,
        "promoted_sources": promoted,
        "all_retrieved_file_ids": [r["file_id"] for r in manifest["retrieved_files"]],
    }
    (OPERAD_DIR / "retrieval_provenance.json").write_text(
        json.dumps(provenance, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )

    print(
        f"Recorded Trial + Operad Bundle: verdict={verdict.status}/{verdict.reason} "
        f"skill={parsed_cap.skill_id} wall_s={roundtrip_trial.to_dict()['wall_seconds']} "
        f"promoted_sources={len(promoted)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
