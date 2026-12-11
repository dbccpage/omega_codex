"""Offline validator for tfq_2520 pilot contracts, retrieval provenance, secrets, and Claim Hygiene."""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

PILOT_ROOT = Path(__file__).resolve().parent.parent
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
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
)

SKILL_ID = "woland-cech-vanishing-not-global-section"
OPERAD_ID = "cech-vanishing-not-global-section"


def _scan_claim_hygiene_and_secrets() -> list[str]:
    errors: list[str] = []
    secret_re = re.compile(r"(OPENAI_API_KEY\s*=|sk-[A-Za-z0-9_-]{20,})")

    # Secret scan across ALL non-ignored files under PILOT_ROOT
    for p in sorted(PILOT_ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(PILOT_ROOT).as_posix()
        if rel.startswith("runs/") or rel.startswith("rust/target/") or "__pycache__" in rel:
            continue
        try:
            text = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        if secret_re.search(text):
            errors.append(f"SECRET_LEAK_PATTERN in {rel}")

    # Claim Hygiene scan across all authored pilot files
    claim_patterns = [re.compile(r"\b" + re.escape(w) + r"\b", re.IGNORECASE) for w in FORBIDDEN_CLAIM_HYGIENE]
    for p in sorted(PILOT_ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(PILOT_ROOT).as_posix()
        if (
            rel.startswith("runs/")
            or rel.startswith("rust/target/")
            or rel in ("retrieval/astra_response_excerpt.md", "retrieval/retrieved_files_manifest.json")
            or "__pycache__" in rel
        ):
            continue
        # Do not scan this file's own FORBIDDEN_CLAIM_HYGIENE tuple declaration itself by skipping lines with exact tuple literals,
        # OR simply inspect line-by-line excluding verify_operad_contracts.py's tuple lines.
        if rel == "harness/verify_operad_contracts.py":
            continue
        text = p.read_text(encoding="utf-8")
        for pat, word in zip(claim_patterns, FORBIDDEN_CLAIM_HYGIENE):
            if pat.search(text):
                errors.append(f"CLAIM_HYGIENE_FORBIDDEN '{word}' in {rel}")

    # Scan Brain report artifact if present
    artifact_path = Path(
        r"C:\Users\a343o\.gemini\antigravity\brain\9931671f-6cac-40b2-b78b-ba79d3797163\tfq2520_pilot_report.md"
    )
    if artifact_path.is_file():
        atext = artifact_path.read_text(encoding="utf-8")
        if secret_re.search(atext):
            errors.append("SECRET_LEAK_PATTERN in artifact tfq2520_pilot_report.md")
        for pat, word in zip(claim_patterns, FORBIDDEN_CLAIM_HYGIENE):
            if pat.search(atext):
                errors.append(f"CLAIM_HYGIENE_FORBIDDEN '{word}' in artifact tfq2520_pilot_report.md")

    # Zero float types / unsafe code in pilot Rust sources
    for rs in sorted((PILOT_ROOT / "rust").rglob("*.rs")):
        if "target" in rs.parts:
            continue
        rtext = rs.read_text(encoding="utf-8")
        if re.search(r"\b(f32|f64)\b", rtext):
            errors.append(f"FLOAT_TYPE_FORBIDDEN in {rs.relative_to(PILOT_ROOT).as_posix()}")
        if re.search(r"\bunsafe\b", rtext) and "#![forbid(unsafe_code)]" not in rtext:
            errors.append(f"UNSAFE_FORBIDDEN in {rs.relative_to(PILOT_ROOT).as_posix()}")

    return errors


def main() -> int:
    manifest = json.loads((PILOT_ROOT / "retrieval" / "retrieved_files_manifest.json").read_text(encoding="utf-8"))
    files = manifest["retrieved_files"]
    if len(files) < 10:
        raise RuntimeError(f"Expected >= 10 retrieved files, got {len(files)}")
    sha_re = re.compile(r"^[0-9a-f]{64}$")
    stores_hit = {f["store_id"] for f in files}
    if stores_hit != {"vs_6afe8c5b70008191b26eb42c46186f49", "vs_6aff20e304608191aae6483eab1d590b"}:
        raise RuntimeError(f"Expected both vector stores in retrieval manifest, got {stores_hit}")
    for row in files:
        if not row.get("file_id") or not row.get("filename") or not sha_re.match(row.get("sha256", "")):
            raise RuntimeError(f"Incomplete retrieval attribution row: {row}")

    operad_dir = PILOT_ROOT / "operad_bundle"
    receipt = json.loads((operad_dir / "trial_receipt.json").read_text(encoding="utf-8"))
    trial = yardstick.Trial.from_dict(receipt["trial"])
    if trial.failures_reproduced != 2 or trial.final_defects != 0 or trial.defect_reduction != 2:
        raise RuntimeError(f"Unexpected Trial defect metrics: {trial}")
    if trial.tokens <= 0 or trial.wall_seconds <= 0:
        raise RuntimeError(f"Unexpected Trial tokens/wall_seconds: {trial}")
    summarized = yardstick.summarize([trial])
    if summarized[trial.arm].successes != 1 or summarized[trial.arm].trials != 1:
        raise RuntimeError(f"Unexpected summarize output: {summarized}")

    corpus = sd.load_corpus(operad_dir / "corpus")
    if len(corpus) != 2:
        raise RuntimeError(f"Expected 2 runs in corpus, got {len(corpus)}")
    if corpus[0].observations[-1].check_exit == 0 or corpus[1].observations[-1].check_exit != 0:
        raise RuntimeError("Expected Run 1 to fail host check and Run 2 to pass host check.")

    cap_path = operad_dir / f"{SKILL_ID}.json"
    instr_path = operad_dir / f"{SKILL_ID}.md"
    witness_path = operad_dir / "witness_record.json"
    cap_bytes = cap_path.read_bytes()
    parsed = parse_typed_capability(cap_bytes)
    if canonical_bytes(json.loads(cap_bytes.decode("utf-8"))) != cap_bytes:
        raise RuntimeError("Capability JSON is not canonical oewas.sorted-ascii-json.v1")
    if parsed.skill_id != SKILL_ID or parsed.kind != "anti_pattern" or parsed.authority_effect != "None":
        raise RuntimeError(f"Unexpected parsed capability: {parsed}")
    if parsed.instruction.sha256 != hashlib.sha256(instr_path.read_bytes()).hexdigest():
        raise RuntimeError("Instruction sha256 mismatch")
    if parsed.lesson.source.sha256 != hashlib.sha256(witness_path.read_bytes()).hexdigest():
        raise RuntimeError("Witness sha256 mismatch")

    antibody = json.loads((operad_dir / "candidate_antibody_attachment.json").read_text(encoding="utf-8"))["antibody"]
    if antibody["status"] != "CANDIDATE_ANTIBODY" or antibody["human_thymus_admitted"] is not False:
        raise RuntimeError(f"Unexpected antibody state: {antibody}")

    provenance = json.loads((operad_dir / "retrieval_provenance.json").read_text(encoding="utf-8"))
    if provenance["operad_id"] != OPERAD_ID or "file-NYc6ZxKBSDg9c3miChfK4B" not in provenance["all_retrieved_file_ids"]:
        raise RuntimeError("Missing Caru file_id in retrieval_provenance.json")

    scan_errors = _scan_claim_hygiene_and_secrets()
    if scan_errors:
        raise RuntimeError("Hygiene/secret scan failed:\n" + "\n".join(scan_errors))

    print(
        f"OPERAD_CONTRACTS_VERIFIED: retrieved_files={len(files)} stores=2 corpus_runs={len(corpus)} "
        f"skill={parsed.skill_id} wall_s={trial.to_dict()['wall_seconds']} tokens={trial.tokens} hygiene_errors=0"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
