"""Offline validator for DER-10568 pilot contracts, 4-run self-digestion, secrets, and Claim Hygiene."""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

PILOT2_ROOT = Path(__file__).resolve().parent.parent
REPO_ROOT = PILOT2_ROOT.parents[2]
PILOT1_ROOT = PILOT2_ROOT.parent / "tfq2520_vector_pilot"
ANOMALON_ROOT = Path(r"C:\Users\a343o\source\repos\anomalon")
if str(ANOMALON_ROOT) not in sys.path:
    sys.path.insert(0, str(ANOMALON_ROOT))

from omega_engine_operads.contracts.typed_capabilities_v1 import (  # noqa: E402
    canonical_bytes,
    parse_typed_capability,
)
from omega_engine_woland.use_cases import self_digestion as sd  # noqa: E402
from omega_engine_woland.use_cases import yardstick  # noqa: E402

FORBIDDEN_CLAIM_HYGIENE = (
    "pro" + "ves",
    "guaran" + "tees",
    "mathematically " + "verifies",
    "fundament" + "ally",
    "true " + "intelligence",
    "im" + "possible",
    "uni" + "versal",
    "flaw" + "less",
    "per" + "fectly",
    "clear" + "ly",
    "obvious" + "ly",
    "simp" + "ly",
    "mere" + "ly",
    "weapon" + "ized",
)

FORBIDDEN_TERMS_WORDS = (
    "presupposition",
    "known condition",
    "certainty",
    "knowledge",
    "first principles",
    "transcendental",
)

DOMAIN_SKILL_ID = "woland-catalogue-header-prose-not-row-invariant"
DOMAIN_OPERAD_ID = "catalogue-header-prose-not-row-invariant"
CROSS_SKILL_ID = "woland-unverified-source-claim-fails-host-check"
CROSS_OPERAD_ID = "unverified-source-claim-fails-host-check"


def _scan_text_hygiene(text: str, label: str, errors: list[str], *, check_terms: bool) -> None:
    for word in FORBIDDEN_CLAIM_HYGIENE:
        if re.search(r"\b" + re.escape(word) + r"\b", text, re.IGNORECASE):
            errors.append(f"CLAIM_HYGIENE_FORBIDDEN '{word}' in {label}")
    if check_terms:
        for tw in FORBIDDEN_TERMS_WORDS:
            if re.search(r"\b" + re.escape(tw) + r"\b", text, re.IGNORECASE):
                errors.append(f"TERMS_WORD_FORBIDDEN '{tw}' in {label}")


def _scan_claim_hygiene_and_secrets() -> list[str]:
    errors: list[str] = []
    secret_re = re.compile(r"(OPENAI_API_KEY\s*=|sk-[A-Za-z0-9_-]{20,})")

    for p in sorted(PILOT2_ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(PILOT2_ROOT).as_posix()
        if rel.startswith("runs/") or rel.startswith("rust/target/") or "__pycache__" in rel:
            continue
        try:
            text = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        if secret_re.search(text):
            errors.append(f"SECRET_LEAK_PATTERN in {rel}")
        if rel in ("retrieval/astra_response_excerpt.md", "retrieval/retrieved_files_manifest.json", "retrieval/triage_ledger.jsonl"):
            continue
        _scan_text_hygiene(text, rel, errors, check_terms=(rel == "README.md"))

    artifact_path = Path(
        r"C:\Users\a343o\.gemini\antigravity\brain\9931671f-6cac-40b2-b78b-ba79d3797163\der10568_pilot_report.md"
    )
    if artifact_path.is_file():
        atext = artifact_path.read_text(encoding="utf-8")
        if secret_re.search(atext):
            errors.append("SECRET_LEAK_PATTERN in artifact der10568_pilot_report.md")
        _scan_text_hygiene(atext, "artifact der10568_pilot_report.md", errors, check_terms=True)

    for rs in sorted((PILOT2_ROOT / "rust").rglob("*.rs")):
        if "target" in rs.parts:
            continue
        rtext = rs.read_text(encoding="utf-8")
        if re.search(r"\b(f32|f64)\b", rtext):
            errors.append(f"FLOAT_TYPE_FORBIDDEN in {rs.relative_to(PILOT2_ROOT).as_posix()}")
        if re.search(r"\bunsafe\b", rtext) and "#![forbid(unsafe_code)]" not in rtext:
            errors.append(f"UNSAFE_FORBIDDEN in {rs.relative_to(PILOT2_ROOT).as_posix()}")

    return errors


def _validate_skill_bundle(
    operad_dir: Path,
    skill_id: str,
    witness_filename: str,
    expected_kind: str,
) -> tuple[str, object]:
    cap_path = operad_dir / f"{skill_id}.json"
    instr_path = operad_dir / f"{skill_id}.md"
    witness_path = operad_dir / witness_filename
    cap_bytes = cap_path.read_bytes()
    parsed = parse_typed_capability(cap_bytes)
    if canonical_bytes(json.loads(cap_bytes.decode("utf-8"))) != cap_bytes:
        raise RuntimeError(f"{cap_path.name} is not canonical oewas.sorted-ascii-json.v1")
    if parsed.skill_id != skill_id or parsed.kind != expected_kind or parsed.authority_effect != "None":
        raise RuntimeError(f"Unexpected parsed capability in {cap_path.name}: {parsed}")
    if parsed.instruction.sha256 != hashlib.sha256(instr_path.read_bytes()).hexdigest():
        raise RuntimeError(f"Instruction sha256 mismatch for {skill_id}")
    if parsed.lesson.source.sha256 != hashlib.sha256(witness_path.read_bytes()).hexdigest():
        raise RuntimeError(f"Witness sha256 mismatch for {skill_id}")
    return hashlib.sha256(cap_bytes).hexdigest(), parsed


def _candidate_from_files(cap_path: Path, witness_path: Path, roles: frozenset[str]) -> sd.CandidateOperad:
    cap_json = json.loads(cap_path.read_text(encoding="utf-8"))
    witness_json = json.loads(witness_path.read_text(encoding="utf-8"))
    return sd.parse_candidate(
        {
            "operad_id": witness_json["operad_id"],
            "kind": cap_json["kind"],
            "seats": witness_json["seats"],
            "detector": witness_json["detector"],
            "outcome": witness_json["outcome"],
            "evidence": [w["ref"] for w in witness_json["witnesses"]],
            "description": cap_json["description"],
            "summary": cap_json["lesson"]["cause"],
            "failed_claim": cap_json["lesson"]["failed_claim"],
            "cause": cap_json["lesson"]["cause"],
            "correction": cap_json["lesson"]["correction"],
            "applicability": cap_json["lesson"]["applicability"],
            "exceptions": cap_json["lesson"]["exceptions"],
            "guidance": cap_json["lesson"]["correction"],
        },
        roles,
    )


def main() -> int:
    manifest_bytes = (PILOT2_ROOT / "retrieval" / "retrieved_files_manifest.json").read_bytes()
    manifest = json.loads(manifest_bytes.decode("utf-8"))
    files = manifest["retrieved_files"]
    if len(files) != 26:
        raise RuntimeError(f"Expected 26 retrieved files, got {len(files)}")
    sha_re = re.compile(r"^[0-9a-f]{64}$")
    stores_hit = {f["store_id"] for f in files}
    if stores_hit != {"vs_6afe8c5b70008191b26eb42c46186f49", "vs_6aff20e304608191aae6483eab1d590b"}:
        raise RuntimeError(f"Expected both vector stores in retrieval manifest, got {stores_hit}")
    for row in files:
        if not row.get("file_id") or not row.get("filename") or not sha_re.match(row.get("sha256", "")):
            raise RuntimeError(f"Incomplete retrieval attribution row: {row}")

    operad_dir = PILOT2_ROOT / "operad_bundle"
    receipt = json.loads((operad_dir / "trial_receipt.json").read_text(encoding="utf-8"))
    trial = yardstick.Trial.from_dict(receipt["trial"])
    if (
        trial.task != "DER-10568"
        or trial.failures_reproduced != 3
        or trial.final_defects != 0
        or trial.defect_reduction != 3
        or trial.false_alarms != 0
        or trial.rounds_executed != 2
        or not trial.success
    ):
        raise RuntimeError(f"Unexpected Pilot 2 Trial metrics: {trial}")
    if trial.tokens <= 0 or trial.wall_seconds <= 0:
        raise RuntimeError(f"Unexpected Pilot 2 Trial tokens/wall_seconds: {trial}")

    single_summary = yardstick.summarize([trial])[trial.arm].to_dict()
    if single_summary != receipt["arm_stats"][trial.arm]:
        raise RuntimeError("Pilot 2 single-trial arm_stats mismatch against yardstick.summarize")

    p1_receipt = json.loads((PILOT1_ROOT / "operad_bundle" / "trial_receipt.json").read_text(encoding="utf-8"))
    p1_trial = yardstick.Trial.from_dict(p1_receipt["trial"])
    two_summary = yardstick.summarize([p1_trial, trial])[trial.arm].to_dict()
    if two_summary != receipt["two_pilot_combined_arm_stats"][trial.arm]:
        raise RuntimeError("Two-pilot combined_arm_stats mismatch against yardstick.summarize")
    if two_summary["trials"] != 2 or two_summary["successes"] != 2 or two_summary["total_failures_reproduced"] != 5:
        raise RuntimeError(f"Unexpected combined two-pilot counts: {two_summary}")

    corpus_p2 = sd.load_corpus(operad_dir / "corpus")
    if len(corpus_p2) != 2:
        raise RuntimeError(f"Expected 2 runs in Pilot 2 corpus, got {len(corpus_p2)}")
    if corpus_p2[0].observations[-1].check_exit == 0 or corpus_p2[1].observations[-1].check_exit != 0:
        raise RuntimeError("Expected Pilot 2 Run 1 to fail host check and Run 2 to pass.")

    domain_sha, domain_cap = _validate_skill_bundle(operad_dir, DOMAIN_SKILL_ID, "witness_record.json", "anti_pattern")
    cross_sha, cross_cap = _validate_skill_bundle(
        operad_dir, CROSS_SKILL_ID, "cross_pilot_witness_record.json", "anti_pattern"
    )
    if receipt["typed_capability_validation"]["domain_sha256"] != domain_sha:
        raise RuntimeError("Domain capability sha256 mismatch against trial_receipt.json")
    if receipt["typed_capability_validation"]["cross_sha256"] != cross_sha:
        raise RuntimeError("Cross-pilot capability sha256 mismatch against trial_receipt.json")

    corpus_p1 = sd.load_corpus(PILOT1_ROOT / "operad_bundle" / "corpus")
    combined_corpus = tuple(sorted((*corpus_p1, *corpus_p2), key=lambda r: r.run_id))
    roles_p2 = frozenset(
        o.role for run in corpus_p2 for o in run.observations if o.role and not o.role.startswith("host_")
    )
    roles_combined = frozenset(
        o.role for run in combined_corpus for o in run.observations if o.role and not o.role.startswith("host_")
    )

    p1_cand = _candidate_from_files(
        PILOT1_ROOT / "operad_bundle" / "woland-cech-vanishing-not-global-section.json",
        PILOT1_ROOT / "operad_bundle" / "witness_record.json",
        roles_combined,
    )
    domain_cand = _candidate_from_files(
        operad_dir / f"{DOMAIN_SKILL_ID}.json",
        operad_dir / "witness_record.json",
        roles_p2,
    )
    cross_cand = _candidate_from_files(
        operad_dir / f"{CROSS_SKILL_ID}.json",
        operad_dir / "cross_pilot_witness_record.json",
        roles_combined,
    )

    domain_verdict_2 = sd.validate(domain_cand, corpus_p2, ())
    if (domain_verdict_2.status, domain_verdict_2.reason, domain_verdict_2.fires_in, domain_verdict_2.counterexamples) != (
        "CANDIDATE",
        "SINGLE_RUN_SUPPORT",
        1,
        (),
    ):
        raise RuntimeError(f"Unexpected Pilot 2 domain verdict: {domain_verdict_2}")

    known_domain = (
        (p1_cand.operad_id, p1_cand.detector.to_dict(), p1_cand.outcome.to_dict()),
        (domain_cand.operad_id, domain_cand.detector.to_dict(), domain_cand.outcome.to_dict()),
    )
    cross_verdict_4 = sd.validate(cross_cand, combined_corpus, known_domain)
    if (cross_verdict_4.status, cross_verdict_4.reason, cross_verdict_4.fires_in, cross_verdict_4.counterexamples) != (
        "ADMITTED",
        "HOST_REPLAY_CONSISTENT",
        2,
        (),
    ):
        raise RuntimeError(f"Unexpected cross-pilot verdict on 4-run corpus: {cross_verdict_4}")

    combined_eval = json.loads((operad_dir / "combined_corpus_eval.json").read_text(encoding="utf-8"))
    if combined_eval["combined_corpus_runs"] != 4:
        raise RuntimeError(f"Expected 4 combined runs, got {combined_eval['combined_corpus_runs']}")
    if combined_eval["combined_corpus_sha256"] != sd.corpus_sha256(combined_corpus):
        raise RuntimeError("combined_corpus_sha256 mismatch")

    antibody = json.loads((operad_dir / "candidate_antibody_attachment.json").read_text(encoding="utf-8"))["antibody"]
    if antibody["status"] != "CANDIDATE_ANTIBODY" or antibody["human_thymus_admitted"] is not False:
        raise RuntimeError(f"Unexpected antibody state: {antibody}")

    provenance = json.loads((operad_dir / "retrieval_provenance.json").read_text(encoding="utf-8"))
    if provenance["retrieval_manifest_sha256"] != hashlib.sha256(manifest_bytes).hexdigest():
        raise RuntimeError("retrieval_manifest_sha256 mismatch in retrieval_provenance.json")
    required_ids = {
        "file-B3wNimjBXcmFAao6t4ADjZ",
        "file-CCp63HfMYqnTixckkHHdcq",
        "file-RuFRCgPM5xSJwqBmrAAsDw",
        "file-Cj4uJzue5PokMqHWMWXNYf",
        "file-HJBqJGGBuTadsCg3XAnUT2",
        "file-1qakCXfcH3nFwye6uTH4vS",
    }
    if not required_ids.issubset(set(provenance["all_retrieved_file_ids"])):
        raise RuntimeError("Missing expected retrieved file_id in retrieval_provenance.json")

    scan_errors = _scan_claim_hygiene_and_secrets()
    if scan_errors:
        raise RuntimeError("Hygiene/secret scan failed:\n" + "\n".join(scan_errors))

    print(
        f"DER10568_OPERAD_CONTRACTS_VERIFIED: retrieved_files={len(files)} stores=2 "
        f"pilot2_runs={len(corpus_p2)} combined_runs={len(combined_corpus)} "
        f"domain={domain_cap.skill_id}:{domain_verdict_2.status} "
        f"cross={cross_cap.skill_id}:{cross_verdict_4.status}({cross_verdict_4.fires_in}/4) "
        f"wall_s={trial.to_dict()['wall_seconds']} tokens={trial.tokens} hygiene_errors=0"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
