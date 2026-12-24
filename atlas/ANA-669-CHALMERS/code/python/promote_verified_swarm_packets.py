#!/usr/bin/env python3
"""Promote VERIFIED swarm packets from runs/ into experiments/ana_000_to_chalmers/{lean4,code/python,docs}.

Enforces Certificate != Authority on promotion:
  1. Re-verifies evidence/<campaign>_swarm_receipt.json (LF bytes, SHA-256, zero secrets).
  2. Extracts ONLY packets with status == 'VERIFIED' (blocking replay receipts by default).
  3. Supports 'per-packet' standalone Lean 4 modules or 'consolidated' namespace-isolated
     milestone modules, re-running Lean 4.33.0 + '#print axioms' on the final emitted file.
  4. Re-verifies zero-float Python AST and executes promoted Python witnesses in isolated
     subprocesses ('python -I') prior to finalizing writes.
  5. Rolls back all touched files atomically if any verification gate or check_unified_package.py fails.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
from enum import Enum
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Sequence

sys.path.insert(0, str(Path(__file__).resolve().parent))

from run_chalmers_derivation_swarm import (  # noqa: E402
    DEFAULT_SWARM_BUNDLE_RELPATHS,
    HISTORICAL_PROPOSAL_PACKET_ID_MAP,
    JsonObject,
    SecretGuard,
    as_dict,
    check_lean4_module,
    check_zero_float_python_ast,
    load_tar_gz_bundle,
    normalize_lf,
    resolve_env_endpoints,
    resolve_swarm_artifact_bytes,
    sanitized_lean_env,
    sha256_lf_str,
    validate_proposal_schema,
    verify_swarm_receipt,
    write_lf_artifact,
)

VENDOR_SUFFIX_RE = re.compile(
    r"_(?:fugu_ultra|fugu_max|fugu|openai_frontier|openai|astra|sol|luna|"
    r"gpt\d+[a-z0-9_]*|mini|pro)$",
    re.IGNORECASE,
)
LEADING_INDEX_RE = re.compile(r"^\d+_+")
NON_IDENT_RE = re.compile(r"[^A-Za-z0-9]+")
FUTURE_IMPORT_RE = re.compile(r"^\s*from\s+__future__\s+import\s+annotations\s*$")
MAIN_GUARD_RE = re.compile(
    r'^(\s*)if\s+__name__\s*==\s*[\'"]__main__[\'"]\s*:\s*$'
)


class LeanLayout(str, Enum):
    PER_PACKET = "per-packet"
    CONSOLIDATED = "consolidated"


class PythonLayout(str, Enum):
    CONSOLIDATED = "consolidated"
    PER_PACKET = "per-packet"


@dataclass(frozen=True)
class VerifiedPacketPayload:
    packet_id: str
    milestone: str
    role: str
    provider: str
    model: str
    response_id: str
    raw_output_relpath: str
    raw_output_sha256: str
    claim_ids: tuple[str, ...]
    lean_module_source: str
    theorem_names: tuple[str, ...]
    python_exact_witness: str
    falsifier_gate: str
    adversarial_notes: tuple[str, ...]


@dataclass(frozen=True)
class PlannedArtifact:
    dest_path: Path
    content_lf: str
    kind: str  # "lean" | "python" | "notes"
    source_packets: tuple[str, ...]
    lean_theorems_to_check: tuple[str, ...]


@dataclass(frozen=True)
class PromotedFileRecord:
    relpath: str
    kind: str
    sha256: str
    source_packets: tuple[str, ...]
    checked_theorems: tuple[str, ...]

    def to_json(self) -> JsonObject:
        return {
            "relpath": self.relpath,
            "kind": self.kind,
            "sha256": self.sha256,
            "source_packets": list(self.source_packets),
            "checked_theorems": list(self.checked_theorems),
        }


# ---------------------------------------------------------------------------
# Naming, Header Splitting & Code Assembly
# ---------------------------------------------------------------------------


def clean_packet_stem(packet_id: str) -> str:
    without_idx = LEADING_INDEX_RE.sub("", packet_id.strip())
    without_vendor = VENDOR_SUFFIX_RE.sub("", without_idx)
    return without_vendor if without_vendor else packet_id.strip()


def to_pascal_case(raw: str) -> str:
    tokens = [t for t in NON_IDENT_RE.split(raw) if t]
    if not tokens:
        return "SwarmArtifact"
    joined = "".join(t[:1].upper() + t[1:] for t in tokens)
    return f"M{joined}" if joined[0].isdigit() else joined


def to_snake_case(raw: str) -> str:
    tokens = [t.lower() for t in NON_IDENT_RE.split(raw) if t]
    if not tokens:
        return "swarm_artifact"
    joined = "_".join(tokens)
    return f"p_{joined}" if joined[0].isdigit() else joined


def split_lean_imports_and_body(lean_source: str) -> tuple[tuple[str, ...], str]:
    """Extract leading Lean 'import ...' modules while preserving the module body."""
    lines = normalize_lf(lean_source).splitlines()
    imports: list[str] = []
    body_lines: list[str] = []
    in_header = True
    in_block_comment = False

    for line in lines:
        stripped = line.strip()
        if in_header:
            if in_block_comment:
                body_lines.append(line)
                if "-/" in stripped:
                    in_block_comment = False
                continue
            if not stripped or stripped.startswith("--"):
                body_lines.append(line)
                continue
            if stripped.startswith("/-") and not stripped.startswith("/-!"):
                body_lines.append(line)
                if "-/" not in stripped[2:]:
                    in_block_comment = True
                continue
            if stripped.startswith("import "):
                mods = stripped.removeprefix("import ").strip().split()
                for mod in mods:
                    if mod not in imports:
                        imports.append(mod)
                continue
            in_header = False
        body_lines.append(line)

    if not imports:
        imports.append("Init")
    body = "\n".join(body_lines).strip()
    return tuple(imports), body


def render_standalone_lean(
    pkt: VerifiedPacketPayload, receipt_relpath: str
) -> tuple[str, tuple[str, ...]]:
    imports, body = split_lean_imports_and_body(pkt.lean_module_source)
    import_block = "\n".join(f"import {m}" for m in imports)
    banner = "\n".join(
        [
            f"-- Promoted from verified swarm receipt: {receipt_relpath}",
            f"-- Packet: {pkt.packet_id} ({pkt.provider}:{pkt.model}) | Milestone: {pkt.milestone}",
            f"-- Response ID: {pkt.response_id}",
            f"-- Raw Output SHA-256: {pkt.raw_output_sha256}",
            f"-- Target Claims: {', '.join(pkt.claim_ids) if pkt.claim_ids else 'N/A'}",
        ]
    )
    rendered = f"{import_block}\n\n{banner}\n\n{body}\n"
    return normalize_lf(rendered), pkt.theorem_names


def render_consolidated_lean(
    packets: Sequence[VerifiedPacketPayload],
    campaign: str,
    receipt_relpath: str,
) -> tuple[str, tuple[str, ...]]:
    merged_imports: list[str] = []
    sections: list[str] = []
    qualified_theorems: list[str] = []

    for pkt in packets:
        imports, body = split_lean_imports_and_body(pkt.lean_module_source)
        for mod in imports:
            if mod not in merged_imports:
                merged_imports.append(mod)
        ns = f"Pkt_{to_pascal_case(pkt.packet_id)}"
        for thm in pkt.theorem_names:
            if thm.startswith("_root_."):
                qualified_theorems.append(thm.removeprefix("_root_."))
            else:
                qualified_theorems.append(f"{ns}.{thm}")

        sections.append(
            "\n".join(
                [
                    "-- ==========================================================================",
                    f"-- Packet: {pkt.packet_id} ({pkt.provider}:{pkt.model})",
                    f"-- Response ID: {pkt.response_id} | SHA-256: {pkt.raw_output_sha256}",
                    f"-- Claims: {', '.join(pkt.claim_ids) if pkt.claim_ids else 'N/A'}",
                    "-- ==========================================================================",
                    f"namespace {ns}",
                    "",
                    body,
                    "",
                    f"end {ns}",
                ]
            )
        )

    if not merged_imports:
        merged_imports.append("Init")
    import_block = "\n".join(f"import {m}" for m in merged_imports)
    top_banner = (
        f"-- Consolidated Verified Lean 4 Module for campaign '{campaign}'\n"
        f"-- Source receipt: {receipt_relpath}\n"
    )
    full_text = (
        f"{import_block}\n\n{top_banner}\n" + "\n\n".join(sections) + "\n"
    )
    return normalize_lf(full_text), tuple(qualified_theorems)


def sanitize_witness_for_function_body(py_source: str) -> str:
    cleaned_lines: list[str] = []
    for line in normalize_lf(py_source).splitlines():
        if FUTURE_IMPORT_RE.match(line):
            continue
        m_guard = MAIN_GUARD_RE.match(line)
        if m_guard is not None:
            cleaned_lines.append(f"{m_guard.group(1)}if True:")
        else:
            cleaned_lines.append(line)
    body = "\n".join(cleaned_lines).strip()
    if not body:
        return "    pass"
    return "\n".join(
        f"    {ln}" if ln.strip() else "" for ln in body.splitlines()
    )


def render_standalone_python(
    pkt: VerifiedPacketPayload, receipt_relpath: str
) -> str:
    body_lines = [
        ln
        for ln in normalize_lf(pkt.python_exact_witness).splitlines()
        if not FUTURE_IMPORT_RE.match(ln)
    ]
    body = "\n".join(body_lines).strip()
    header = "\n".join(
        [
            "#!/usr/bin/env python3",
            f'"""Promoted exact zero-float witness from {receipt_relpath} ({pkt.packet_id})."""',
            "",
            "from __future__ import annotations",
            "",
            f"# Response ID: {pkt.response_id}",
            f"# Raw Output SHA-256: {pkt.raw_output_sha256}",
            f"# Claims: {', '.join(pkt.claim_ids) if pkt.claim_ids else 'N/A'}",
            "",
        ]
    )
    return normalize_lf(f"{header}{body}\n")


def render_consolidated_python(
    packets: Sequence[VerifiedPacketPayload],
    campaign: str,
    receipt_relpath: str,
) -> str:
    fn_defs: list[str] = []
    fn_names: list[str] = []

    for pkt in packets:
        fn_name = f"run_witness_{to_snake_case(pkt.packet_id)}"
        fn_names.append(fn_name)
        indented = sanitize_witness_for_function_body(pkt.python_exact_witness)
        fn_defs.append(
            "\n".join(
                [
                    f"def {fn_name}() -> None:",
                    f'    """Packet {pkt.packet_id} | sha256={pkt.raw_output_sha256[:16]}..."""',
                    indented,
                ]
            )
        )

    call_lines = "\n".join(f"    {fn}()" for fn in fn_names)
    suite = "\n".join(
        [
            "#!/usr/bin/env python3",
            f'"""Consolidated zero-float exact Python witness suite for {campaign}.',
            "",
            f"Promoted from verified receipt: {receipt_relpath}",
            '"""',
            "",
            "from __future__ import annotations",
            "",
            "\n\n".join(fn_defs),
            "",
            "",
            "def run_all_promoted_witnesses() -> int:",
            call_lines if call_lines else "    pass",
            f'    print("VERIFIED {len(fn_names)}/{len(fn_names)} promoted exact witnesses for {campaign}")',
            "    return 0",
            "",
            "",
            'if __name__ == "__main__":',
            "    raise SystemExit(run_all_promoted_witnesses())",
            "",
        ]
    )
    return normalize_lf(suite)


def render_promotion_notes_md(
    packets: Sequence[VerifiedPacketPayload],
    campaign: str,
    receipt_relpath: str,
) -> str:
    sections: list[str] = [
        f"# Swarm Promotion Staging Notes: `{campaign}`",
        "",
        f"- **Source Receipt:** `{receipt_relpath}`",
        f"- **Verified Packets Extracted:** `{len(packets)}`",
        "",
    ]
    for pkt in packets:
        claims = ", ".join(f"`{c}`" for c in pkt.claim_ids) if pkt.claim_ids else "`N/A`"
        thms = (
            ", ".join(f"`{t}`" for t in pkt.theorem_names)
            if pkt.theorem_names
            else "_(hygiene / non-Lean packet)_"
        )
        sections.extend(
            [
                f"## `{pkt.packet_id}` (`{pkt.role}` — `{pkt.provider}:{pkt.model}`)",
                "",
                f"- **Claims:** {claims}",
                f"- **Response ID:** `{pkt.response_id}`",
                f"- **Raw Output SHA-256:** `{pkt.raw_output_sha256}`",
                f"- **Checked Theorems:** {thms}",
                f"- **Falsifier / Defeater Gate:** {pkt.falsifier_gate}",
                "",
                "### Adversarial & Claim-Hygiene Notes",
                "",
            ]
        )
        if pkt.adversarial_notes:
            for note in pkt.adversarial_notes:
                sections.append(f"- {note}")
        else:
            sections.append("- _(none recorded)_")
        sections.append("")

    return normalize_lf("\n".join(sections))


# ---------------------------------------------------------------------------
# Receipt Loading & Candidate Planning
# ---------------------------------------------------------------------------


def load_verified_payloads(
    receipt_path: Path,
    repo_root: Path,
    guard: SecretGuard,
    allow_replay: bool,
    require_all_verified: bool,
    packet_filter: frozenset[str] | None,
    bundle_path: Path | None = None,
) -> tuple[str, tuple[VerifiedPacketPayload, ...]]:
    bundles = (
        [bundle_path]
        if bundle_path is not None
        else [
            repo_root / rel
            for rel in DEFAULT_SWARM_BUNDLE_RELPATHS
            if (repo_root / rel).is_file()
        ]
    )
    ok, errs = verify_swarm_receipt(
        receipt_path, repo_root, guard, bundle_path=bundle_path
    )
    bundle_members: dict[str, bytes] = {}
    for bundle in bundles:
        members = load_tar_gz_bundle(bundle)
        bundle_members.update(members)
    if not ok:
        joined = "\n  ".join(errs)
        raise RuntimeError(
            f"Swarm receipt failed cryptographic/LF custody check:\n  {joined}"
        )

    receipt_obj = as_dict(json.loads(receipt_path.read_text(encoding="utf-8")))
    if receipt_obj is None:
        raise RuntimeError("Receipt JSON root must be an object")

    if bool(receipt_obj.get("replay_isolated", False)) and not allow_replay:
        raise RuntimeError(
            "Refusing to promote a --replay receipt without explicit --allow-replay."
        )

    campaign = str(receipt_obj.get("campaign", "unknown_campaign"))
    raw_packets = receipt_obj.get("packets")
    if not isinstance(raw_packets, list) or not raw_packets:
        raise RuntimeError("Receipt contains zero packet entries")

    verified: list[VerifiedPacketPayload] = []
    unverified_ids: list[str] = []

    for item in raw_packets:
        pkt = as_dict(item)
        if pkt is None:
            continue
        pid = str(pkt.get("packet_id", ""))
        if packet_filter is not None and pid not in packet_filter:
            continue

        status = str(pkt.get("status", ""))
        if status != "VERIFIED":
            unverified_ids.append(f"{pid} ({status})")
            continue

        final_idx = pkt.get("final_attempt_index")
        attempts = pkt.get("attempts")
        if type(final_idx) is not int or not isinstance(attempts, list):
            raise RuntimeError(f"{pid}: malformed final_attempt_index or attempts")

        chosen_attempt: dict[str, object] | None = None
        for att in attempts:
            att_d = as_dict(att)
            if att_d is not None and att_d.get("attempt_index") == final_idx:
                chosen_attempt = att_d
                break
        if chosen_attempt is None:
            raise RuntimeError(
                f"{pid}: final_attempt_index {final_idx} missing from attempts"
            )

        ver_d = as_dict(chosen_attempt.get("verification")) or {}
        if not bool(ver_d.get("passed", False)):
            raise RuntimeError(
                f"{pid}: receipt marked VERIFIED but terminal attempt verification.passed is False"
            )

        raw_rel = str(chosen_attempt.get("raw_output_relpath", ""))
        expected_sha = str(pkt.get("raw_output_sha256", ""))
        disk_bytes, _src_kind = resolve_swarm_artifact_bytes(
            raw_rel, repo_root, bundle_members
        )
        if disk_bytes is None:
            raise RuntimeError(f"{pid}: missing raw_output artifact {raw_rel}")
        if hashlib.sha256(disk_bytes).hexdigest() != expected_sha:
            raise RuntimeError(f"{pid}: disk SHA-256 mismatch on {raw_rel}")

        raw_text = disk_bytes.decode("utf-8")
        proposal, schema_err = validate_proposal_schema(raw_text)
        if proposal is None:
            raise RuntimeError(f"{pid}: proposal schema invalid: {schema_err}")
        expected_prop_pid = HISTORICAL_PROPOSAL_PACKET_ID_MAP.get(
            (campaign, pid, expected_sha),
            pid,
        )
        if proposal.get("packet_id") != expected_prop_pid:
            raise RuntimeError(
                f"{pid}: proposal packet_id mismatch "
                f"(expected {expected_prop_pid!r}, got {proposal.get('packet_id')!r})"
            )

        raw_claims = proposal.get("claim_ids")
        claims = (
            tuple(str(x) for x in raw_claims if isinstance(x, str))
            if isinstance(raw_claims, list)
            else ()
        )
        raw_thms = proposal.get("theorem_names")
        thms = (
            tuple(str(x).strip() for x in raw_thms if isinstance(x, str) and x.strip())
            if isinstance(raw_thms, list)
            else ()
        )
        raw_notes = proposal.get("adversarial_notes")
        notes = (
            tuple(str(x) for x in raw_notes if isinstance(x, str))
            if isinstance(raw_notes, list)
            else ()
        )

        verified.append(
            VerifiedPacketPayload(
                packet_id=pid,
                milestone=str(pkt.get("milestone", "")),
                role=str(pkt.get("role", "")),
                provider=str(pkt.get("provider", "")),
                model=str(pkt.get("model", "")),
                response_id=str(pkt.get("response_id", "")),
                raw_output_relpath=raw_rel,
                raw_output_sha256=expected_sha,
                claim_ids=claims,
                lean_module_source=str(proposal.get("lean_module_source", "")),
                theorem_names=thms,
                python_exact_witness=str(proposal.get("python_exact_witness", "")),
                falsifier_gate=str(proposal.get("falsifier_gate", "")),
                adversarial_notes=notes,
            )
        )

    if require_all_verified and unverified_ids:
        raise RuntimeError(
            "Aborted due to --require-all-verified; unverified packets: "
            + ", ".join(unverified_ids)
        )
    if not verified:
        raise RuntimeError("Zero VERIFIED packets matched selection criteria.")

    return campaign, tuple(verified)


def build_promotion_plan(
    campaign: str,
    packets: Sequence[VerifiedPacketPayload],
    chalmers_root: Path,
    receipt_relpath: str,
    lean_layout: LeanLayout,
    lean_consolidated_name: str | None,
    python_layout: PythonLayout,
    module_map: dict[str, str],
    emit_notes: bool,
) -> tuple[PlannedArtifact, ...]:
    planned: list[PlannedArtifact] = []
    lean_dir = chalmers_root / "lean4"
    py_dir = chalmers_root / "code" / "python"
    docs_dir = chalmers_root / "docs"

    lean_packets = [p for p in packets if p.lean_module_source.strip()]
    if lean_packets:
        if lean_layout == LeanLayout.CONSOLIDATED:
            fname = lean_consolidated_name or f"{to_pascal_case(campaign)}.lean"
            if not fname.endswith(".lean"):
                fname = f"{fname}.lean"
            content, fq_thms = render_consolidated_lean(
                lean_packets, campaign, receipt_relpath
            )
            planned.append(
                PlannedArtifact(
                    dest_path=lean_dir / fname,
                    content_lf=content,
                    kind="lean",
                    source_packets=tuple(p.packet_id for p in lean_packets),
                    lean_theorems_to_check=fq_thms,
                )
            )
        else:
            for pkt in lean_packets:
                mapped = module_map.get(pkt.packet_id)
                if mapped:
                    fname = mapped if mapped.endswith(".lean") else f"{mapped}.lean"
                else:
                    stem = clean_packet_stem(pkt.packet_id)
                    prefix = to_pascal_case(pkt.milestone) if pkt.milestone else ""
                    pascal_stem = to_pascal_case(stem)
                    if prefix and not pascal_stem.startswith(prefix):
                        fname = f"{prefix}{pascal_stem}.lean"
                    else:
                        fname = f"{pascal_stem}.lean"
                content, thms = render_standalone_lean(pkt, receipt_relpath)
                planned.append(
                    PlannedArtifact(
                        dest_path=lean_dir / fname,
                        content_lf=content,
                        kind="lean",
                        source_packets=(pkt.packet_id,),
                        lean_theorems_to_check=thms,
                    )
                )

    py_packets = [p for p in packets if p.python_exact_witness.strip()]
    if py_packets:
        if python_layout == PythonLayout.CONSOLIDATED:
            py_fname = f"{to_snake_case(campaign)}_swarm_audit.py"
            py_content = render_consolidated_python(
                py_packets, campaign, receipt_relpath
            )
            planned.append(
                PlannedArtifact(
                    dest_path=py_dir / py_fname,
                    content_lf=py_content,
                    kind="python",
                    source_packets=tuple(p.packet_id for p in py_packets),
                    lean_theorems_to_check=(),
                )
            )
        else:
            for pkt in py_packets:
                slug = to_snake_case(clean_packet_stem(pkt.packet_id))
                py_fname = f"{to_snake_case(campaign)}_{slug}_audit.py"
                py_content = render_standalone_python(pkt, receipt_relpath)
                planned.append(
                    PlannedArtifact(
                        dest_path=py_dir / py_fname,
                        content_lf=py_content,
                        kind="python",
                        source_packets=(pkt.packet_id,),
                        lean_theorems_to_check=(),
                    )
                )

    if emit_notes:
        notes_fname = f"{to_snake_case(campaign)}_promotion_notes.md"
        notes_md = render_promotion_notes_md(packets, campaign, receipt_relpath)
        planned.append(
            PlannedArtifact(
                dest_path=docs_dir / notes_fname,
                content_lf=notes_md,
                kind="notes",
                source_packets=tuple(p.packet_id for p in packets),
                lean_theorems_to_check=(),
            )
        )

    # Guard against accidental internal destination filename collisions
    seen_paths: set[Path] = set()
    for art in planned:
        if art.dest_path in seen_paths:
            raise RuntimeError(
                f"Destination path collision in promotion plan: {art.dest_path}"
            )
        seen_paths.add(art.dest_path)

    return tuple(planned)


# ---------------------------------------------------------------------------
# Pre-Commit Verification & Transactional Write + Rollback
# ---------------------------------------------------------------------------


def verify_python_artifact_isolated(py_content: str, label: str) -> None:
    ast_ok, ast_err = check_zero_float_python_ast(py_content)
    if not ast_ok:
        raise RuntimeError(f"Zero-float AST gate failed on {label}: {ast_err}")

    env = sanitized_lean_env(None)
    with tempfile.TemporaryDirectory(prefix="chalmers_promote_py_") as tmp_dir:
        probe_py = Path(tmp_dir) / "promoted_witness_probe.py"
        probe_py.write_bytes(normalize_lf(py_content).encode("utf-8"))
        proc = subprocess.run(
            [sys.executable, "-I", str(probe_py)],
            capture_output=True,
            text=True,
            timeout=60,
            env=env,
            check=False,
        )
    if proc.returncode != 0:
        diag = normalize_lf((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
        raise RuntimeError(
            f"Promoted Python witness failed isolated execution ({label}):\n{diag[:2400]}"
        )


def verify_planned_artifacts(
    planned: Sequence[PlannedArtifact],
    allowed_imports: Sequence[str],
    lean_bin: str,
    lean_path_env: str | None,
    skip_lean_recheck: bool,
    skip_python_exec: bool,
) -> None:
    for art in planned:
        label = art.dest_path.name
        if art.kind == "lean" and not skip_lean_recheck:
            merged_allowed = tuple(dict.fromkeys(allowed_imports))
            ok, _census, diag = check_lean4_module(
                lean_source=art.content_lf,
                theorem_names=art.lean_theorems_to_check,
                allowed_imports=merged_allowed,
                lean_bin=lean_bin,
                lean_path_env=lean_path_env,
            )
            if not ok:
                raise RuntimeError(
                    f"Final Lean 4 re-verification failed for {label}:\n{diag}"
                )
        elif art.kind == "python" and not skip_python_exec:
            verify_python_artifact_isolated(art.content_lf, label)


def snapshot_destinations(
    paths: Sequence[Path], overwrite: bool, planned_by_path: dict[Path, str]
) -> dict[Path, bytes | None]:
    snapshots: dict[Path, bytes | None] = {}
    for p in paths:
        if p.exists():
            existing = p.read_bytes()
            new_bytes = normalize_lf(planned_by_path[p]).encode("utf-8")
            if existing != new_bytes and not overwrite:
                raise RuntimeError(
                    f"Refusing to overwrite existing modified target {p} "
                    "(pass --overwrite to replace)."
                )
            snapshots[p] = existing
        else:
            snapshots[p] = None
    return snapshots


def rollback_snapshots(snapshots: dict[Path, bytes | None]) -> None:
    for path, prior_bytes in snapshots.items():
        if prior_bytes is None:
            if path.exists():
                path.unlink()
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(prior_bytes)


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Promote VERIFIED swarm Lean 4 modules and exact Python witnesses into experiments/chalmers."
    )
    parser.add_argument(
        "--receipt",
        type=Path,
        required=True,
        help="Path to verified evidence/<campaign>_swarm_receipt.json.",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[4],
        help="Path to omega_codex repository root.",
    )
    parser.add_argument(
        "--lean-layout",
        type=LeanLayout,
        choices=tuple(LeanLayout),
        default=LeanLayout.PER_PACKET,
        help="'per-packet' writes standalone PascalCase .lean files; 'consolidated' wraps packets in namespaces inside one module.",
    )
    parser.add_argument(
        "--lean-consolidated-name",
        type=str,
        default=None,
        help="Target filename under lean4/ when --lean-layout consolidated is used (e.g., M2SrGrHolonomy.lean).",
    )
    parser.add_argument(
        "--python-layout",
        type=PythonLayout,
        choices=tuple(PythonLayout),
        default=PythonLayout.CONSOLIDATED,
        help="'consolidated' emits one <campaign>_swarm_audit.py suite; 'per-packet' emits individual files.",
    )
    parser.add_argument(
        "--module-map",
        type=Path,
        default=None,
        help="Optional JSON file mapping packet_id -> target Lean filename.",
    )
    parser.add_argument(
        "--packets",
        type=str,
        default=None,
        help="Optional comma-separated subset of packet_ids to promote.",
    )
    parser.add_argument(
        "--bundle",
        type=Path,
        default=None,
        help="Optional explicit tar.gz swarm runs bundle path.",
    )
    parser.add_argument(
        "--allowed-imports",
        type=str,
        default="Init",
        help="Comma-separated allowed Lean imports (default: Init).",
    )
    parser.add_argument("--lean-bin", type=str, default="lean")
    parser.add_argument("--lean-path", type=str, default=None)
    parser.add_argument(
        "--no-notes",
        action="store_true",
        help="Skip writing docs/<campaign>_promotion_notes.md.",
    )
    parser.add_argument(
        "--require-all-verified",
        action="store_true",
        help="Abort if any selected packet in the receipt did not reach VERIFIED.",
    )
    parser.add_argument(
        "--allow-replay",
        action="store_true",
        help="Allow promoting from a replay-isolated receipt.",
    )
    parser.add_argument(
        "--overwrite",
        action="store_true",
        help="Allow overwriting existing files in lean4/, code/python/, or docs/.",
    )
    parser.add_argument(
        "--skip-lean-recheck",
        action="store_true",
        help="Skip re-running the Lean 4 compiler on rendered output modules.",
    )
    parser.add_argument(
        "--skip-python-exec",
        action="store_true",
        help="Skip running promoted Python witnesses in isolated subprocesses.",
    )
    parser.add_argument(
        "--run-package-check",
        action="store_true",
        help="Run check_unified_package.py after writing and roll back automatically on failure.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Verify receipt, compile/test rendered artifacts in temp dirs, and print plan without writing to package tree.",
    )
    args = parser.parse_args(argv)

    repo_root: Path = args.repo_root.resolve()
    chalmers_root = repo_root / "experiments" / "chalmers"
    receipt_path = (
        args.receipt if args.receipt.is_absolute() else repo_root / args.receipt
    ).resolve()
    receipt_relpath = receipt_path.relative_to(repo_root).as_posix()

    _endpoints, guard = resolve_env_endpoints(repo_root)

    packet_filter = (
        frozenset(p.strip() for p in args.packets.split(",") if p.strip())
        if args.packets
        else None
    )
    module_map: dict[str, str] = {}
    if args.module_map is not None:
        mm_path = (
            args.module_map
            if args.module_map.is_absolute()
            else repo_root / args.module_map
        )
        raw_mm = as_dict(json.loads(mm_path.read_text(encoding="utf-8")))
        if raw_mm is not None:
            module_map = {str(k): str(v) for k, v in raw_mm.items()}

    allowed_imports = tuple(
        m.strip() for m in args.allowed_imports.split(",") if m.strip()
    )

    try:
        bundle_path = (
            None
            if args.bundle is None
            else (args.bundle if args.bundle.is_absolute() else repo_root / args.bundle).resolve()
        )
        campaign, payloads = load_verified_payloads(
            receipt_path=receipt_path,
            repo_root=repo_root,
            guard=guard,
            allow_replay=args.allow_replay,
            require_all_verified=args.require_all_verified,
            packet_filter=packet_filter,
            bundle_path=bundle_path,
        )
        planned = build_promotion_plan(
            campaign=campaign,
            packets=payloads,
            chalmers_root=chalmers_root,
            receipt_relpath=receipt_relpath,
            lean_layout=args.lean_layout,
            lean_consolidated_name=args.lean_consolidated_name,
            python_layout=args.python_layout,
            module_map=module_map,
            emit_notes=not args.no_notes,
        )
        verify_planned_artifacts(
            planned=planned,
            allowed_imports=allowed_imports,
            lean_bin=args.lean_bin,
            lean_path_env=args.lean_path,
            skip_lean_recheck=args.skip_lean_recheck,
            skip_python_exec=args.skip_python_exec,
        )
    except RuntimeError as exc:
        print(f"[PROMOTE ABORTED] {exc}", file=sys.stderr)
        return 1

    if args.dry_run:
        print(f"[DRY RUN PASSED] Campaign '{campaign}' ({len(payloads)} verified packets):")
        for art in planned:
            rel = art.dest_path.relative_to(repo_root).as_posix()
            sha = sha256_lf_str(art.content_lf)
            print(
                f"  - [{art.kind.upper():6s}] {rel} (sha256={sha[:16]}..., "
                f"theorems={len(art.lean_theorems_to_check)}, packets={list(art.source_packets)})"
            )
        return 0

    manifest_out = (
        chalmers_root / "evidence" / f"{to_snake_case(campaign)}_promotion_receipt.json"
    )
    planned_by_path: dict[Path, str] = {
        art.dest_path: art.content_lf for art in planned
    }

    try:
        snapshots = snapshot_destinations(
            [art.dest_path for art in planned],
            overwrite=args.overwrite,
            planned_by_path=planned_by_path,
        )
    except RuntimeError as exc:
        print(f"[OVERWRITE GUARD] {exc}", file=sys.stderr)
        return 1

    manifest_prior = manifest_out.read_bytes() if manifest_out.exists() else None
    snapshots[manifest_out] = manifest_prior

    promoted_records: list[PromotedFileRecord] = []
    try:
        for art in planned:
            rel = art.dest_path.relative_to(repo_root).as_posix()
            sha = write_lf_artifact(
                art.dest_path, art.content_lf, guard, f"promote:{rel}"
            )
            promoted_records.append(
                PromotedFileRecord(
                    relpath=rel,
                    kind=art.kind,
                    sha256=sha,
                    source_packets=art.source_packets,
                    checked_theorems=art.lean_theorems_to_check,
                )
            )

        promo_receipt_obj: JsonObject = {
            "AuthorityEffect": "None",
            "schema_version": "1.0.0",
            "campaign": campaign,
            "promoted_at_utc": datetime.now(timezone.utc).isoformat(),
            "source_swarm_receipt_relpath": receipt_relpath,
            "source_swarm_receipt_sha256": hashlib.sha256(
                receipt_path.read_bytes()
            ).hexdigest(),
            "lean_layout": args.lean_layout.value,
            "python_layout": args.python_layout.value,
            "promoted_files": [r.to_json() for r in promoted_records],
        }
        write_lf_artifact(
            manifest_out,
            json.dumps(promo_receipt_obj, ensure_ascii=False, indent=2) + "\n",
            guard,
            "promotion_receipt",
        )

        if args.run_package_check:
            pkg_gate = chalmers_root / "code" / "python" / "check_unified_package.py"
            proc = subprocess.run(
                [sys.executable, str(pkg_gate)],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                timeout=300,
                check=False,
            )
            if proc.returncode != 0:
                diag = normalize_lf(
                    (proc.stdout or "") + "\n" + (proc.stderr or "")
                ).strip()
                raise RuntimeError(
                    f"check_unified_package.py failed (rolling back):\n{diag[:3000]}"
                )
    except Exception as exc:
        rollback_snapshots(snapshots)
        print(f"[ROLLED BACK] Promotion aborted cleanly: {exc}", file=sys.stderr)
        return 1

    for rec in promoted_records:
        print(
            f"[PROMOTED:{rec.kind.upper()}] {rec.relpath} "
            f"(sha256={rec.sha256[:16]}..., theorems={len(rec.checked_theorems)})"
        )
    print(
        f"Wrote LF promotion receipt: {manifest_out.relative_to(repo_root).as_posix()}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
