#!/usr/bin/env python3
"""Strict Pydantic v2 validator and byte-exact Markdown renderer for Two Ships Next 50.

This tool is strictly a schema validator, custody verifier, and deterministic
renderer for ``004_next_50.yaml`` -> ``003_next_50.md``. It is NOT a walk runner
and makes zero model calls.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Literal

import yaml
from pydantic import BaseModel, ConfigDict, Field, StrictBool, StrictInt, StrictStr, ValidationError

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[3]  # experiments/sg0/walks/two_ships_walks -> repo root

YAML_PATH = HERE / "004_next_50.yaml"
MD_PATH = HERE / "003_next_50.md"
CLAIM_LEDGER_PATH = HERE / "002_claim_ledger.json"
CONSOLIDATION_PATH = HERE / "005_source_consolidation.json"
RESOLUTION_PATH = HERE / "006_prerequisite_resolution.json"
RECORD_PATH = HERE / "001_research_record.md"
AUTHORITATIVE_RETINUE_REL = "omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml"

ALLOWED_BASINS = ("Symbol Game", "Antibody", "Operad", "Cross-examination")
RETIRED_SUBDIRS = ("two_ships_walks_0", "two_ships_walks_ii", "two_ships_walks_iii")
ALLOWED_RESOLUTION_KINDS = {
    "local_claim_ledger",
    "atlas_verified",
    "external_assumption",
    "unresolved_obligation",
}
ALLOWED_LIFECYCLE_STATES = {
    "active",
    "challenged",
    "superseded",
    "repaired",
    "unresolved",
    "refuted_control",
}

# Advisory-only lexical hype lint (never blocks admission on its own).
ADVISORY_HYPE_RE = re.compile(
    r"\b(proves|guarantees|mathematically\s+verifies|fundamentally|true\s+intelligence|"
    r"flawless|perfectly|obviously|weaponized)\b",
    re.IGNORECASE,
)
PY_FILENAME_RE = re.compile(r"\b([A-Za-z0-9_]+\.py)\b")
LEAN_FILENAME_RE = re.compile(r"\b([A-Za-z0-9_]+\.lean)\b")


class StrictBase(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)


class AdaptiveStrideContract(StrictBase):
    notation: StrictStr = Field(min_length=1)
    max_unqualified_stride_k: StrictInt = Field(ge=1)
    required_separate_records: list[StrictStr] = Field(min_length=1)
    rule: StrictStr = Field(min_length=1)


class BasinEscapeContract(StrictBase):
    trigger: StrictStr = Field(min_length=1)
    escape_options: list[StrictStr] = Field(min_length=1)
    hard_rule: StrictStr = Field(min_length=1)


class MilestoneAuditContract(StrictBase):
    audit_steps: list[StrictStr] = Field(min_length=1)
    independent_dimensions: list[StrictStr] = Field(min_length=1)
    rule: StrictStr = Field(min_length=1)


class WolandSeatPolicy(StrictBase):
    canonical_roster_source: StrictStr = Field(min_length=1)
    canonical_roster_sha256: StrictStr = Field(pattern=r"^[0-9a-f]{64}$")
    canonical_roster_git_blob: StrictStr = Field(pattern=r"^[0-9a-f]{40}$")
    canonical_roster_git_revision: StrictStr = Field(pattern=r"^[0-9a-f]{40}$")
    canonical_22_seats: list[StrictStr] = Field(min_length=22, max_length=22)
    non_seat_excluded: list[StrictStr] = Field(min_length=1)
    dispatch_rule: StrictStr = Field(min_length=1)


class ExecutionBudgetPlan(StrictBase):
    spent_in_this_consolidation_usd: StrictInt | float
    proposed_per_block_cap_usd: StrictStr = Field(min_length=1)
    recommended_first_authorized_slice: StrictStr = Field(min_length=1)
    blind_steps: list[StrictStr]


class Sg0RunnerCompatibility(StrictBase):
    nano_runner: StrictStr = Field(min_length=1)
    expedition_i_runner: StrictStr = Field(min_length=1)
    nano_plan_note: StrictStr = Field(min_length=1)
    execution_budget_plan: ExecutionBudgetPlan


class BlockSpec(StrictBase):
    block: StrictInt = Field(ge=1)
    steps: StrictStr = Field(min_length=1)
    title: StrictStr = Field(min_length=1)


class NanoProjection(StrictBase):
    basin: Literal["Symbol Game", "Antibody", "Operad", "Cross-examination"]
    deliverable: StrictStr = Field(min_length=1)
    check_kind: StrictStr = Field(min_length=1)
    blind: StrictBool


class StepSpec(StrictBase):
    id: StrictStr = Field(pattern=r"^TS-NEXT-\d{3}$")
    step_number: StrictInt = Field(ge=1)
    block: StrictInt = Field(ge=1)
    title: StrictStr = Field(min_length=1)
    parent_demand: StrictStr = Field(min_length=1)
    current_frontier: StrictStr = Field(min_length=1)
    atlas_references: list[StrictStr] = Field(min_length=1)
    prerequisite_claims: list[StrictStr] = Field(min_length=1)
    depends_on_steps: list[StrictStr]
    stride_k: StrictInt = Field(ge=1)
    supplied_terms: list[StrictStr] = Field(min_length=1)
    forcing_demand: StrictStr = Field(min_length=1)
    principal_research_question: StrictStr = Field(min_length=1)
    expected_information_gain: StrictStr = Field(min_length=1)
    reuse_results: list[StrictStr] = Field(min_length=1)
    proposed_operads: list[StrictStr] = Field(min_length=1)
    relevant_antibodies: list[StrictStr] = Field(min_length=1)
    expected_obstruction: StrictStr = Field(min_length=1)
    competing_approaches: list[StrictStr] = Field(min_length=1)
    evidence_required: StrictStr = Field(min_length=1)
    admissible_lifts: list[StrictStr] = Field(min_length=1)
    success_criterion: StrictStr = Field(min_length=1)
    failure_criterion: StrictStr = Field(min_length=1)
    basin_exit: StrictStr = Field(min_length=1)
    continuation: StrictStr = Field(min_length=1)
    verification_scope: StrictStr = Field(min_length=1)
    source_packet: list[StrictStr] = Field(min_length=1)
    woland_seats: list[StrictStr] = Field(min_length=1)
    debt_types: list[StrictStr] = Field(min_length=1)
    nano_projection: NanoProjection


class ExpeditionSpec(StrictBase):
    schema_version: StrictStr = Field(min_length=1)
    authority_effect: Literal["None"]
    execution_status: StrictStr = Field(min_length=1)
    generated_date: StrictStr = Field(min_length=1)
    authoritative_source_of_truth: StrictBool
    companion_markdown: StrictStr = Field(min_length=1)
    generator_script: StrictStr = Field(min_length=1)
    base_origin_main_sha: StrictStr = Field(pattern=r"^[0-9a-f]{40}$")
    merged_origin_main_sha: StrictStr | None = Field(default=None, pattern=r"^[0-9a-f]{40}$")
    mission: StrictStr = Field(min_length=1)
    principal_research_question: StrictStr = Field(min_length=1)
    standing_fences: list[StrictStr] = Field(min_length=1)
    debt_taxonomy: dict[StrictStr, StrictStr] = Field(min_length=1)
    adaptive_stride_contract: AdaptiveStrideContract
    basin_escape_contract: BasinEscapeContract
    milestone_audit_contract: MilestoneAuditContract
    woland_seat_policy: WolandSeatPolicy
    sg0_runner_compatibility: Sg0RunnerCompatibility
    blocks: list[BlockSpec] = Field(min_length=1)
    steps: list[StepSpec] = Field(min_length=1)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_yaml(path: Path) -> dict[str, Any]:
    with path.open("r", encoding="utf-8") as f:
        data = yaml.safe_load(f)
    if not isinstance(data, dict):
        raise ValueError(f"{path.name}: expected top-level mapping")
    return data


def load_json(path: Path) -> dict[str, Any]:
    with path.open("r", encoding="utf-8") as f:
        data = json.load(f)
    if not isinstance(data, dict):
        raise ValueError(f"{path.name}: expected top-level object")
    return data


def _parse_block_range(spec: str) -> tuple[int, int] | None:
    m = re.fullmatch(r"TS-NEXT-(\d{3})\.\.(\d{3})", spec.strip())
    if not m:
        return None
    return int(m.group(1)), int(m.group(2))


def _find_cycles(graph: dict[str, list[str]]) -> list[list[str]]:
    """Standard DFS cycle finder for defense-in-depth DAG verification."""
    state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done
    stack: list[str] = []
    cycles: list[list[str]] = []

    def dfs(node: str) -> None:
        state[node] = 1
        stack.append(node)
        for nxt in graph.get(node, []):
            st = state.get(nxt, 0)
            if st == 1:
                idx = stack.index(nxt)
                cycles.append(stack[idx:] + [nxt])
            elif st == 0 and nxt in graph:
                dfs(nxt)
        stack.pop()
        state[node] = 2

    for node in graph:
        if state.get(node, 0) == 0:
            dfs(node)
    return cycles


def _strip_quotes_and_code(text: str) -> list[tuple[int, str]]:
    """Return (lineno, text) lines with fenced code, inline code, and quoted lines stripped."""
    in_fence = False
    out: list[tuple[int, str]] = []
    for lineno, raw in enumerate(text.splitlines(), start=1):
        stripped = raw.lstrip()
        if stripped.startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence or stripped.startswith(">"):
            continue
        cleaned = re.sub(r"`[^`]*`", "", raw)
        cleaned = re.sub(r'"[^"]*"', "", cleaned)
        out.append((lineno, cleaned))
    return out


def advisory_lexical_lint(paths: list[Path]) -> list[str]:
    """Advisory-only hype vocabulary lint; never fails validation."""
    warnings: list[str] = []
    for target in paths:
        if not target.exists():
            continue
        text = target.read_text(encoding="utf-8")
        for lineno, line in _strip_quotes_and_code(text):
            m = ADVISORY_HYPE_RE.search(line)
            if m:
                warnings.append(
                    f"[ADVISORY_LINT] '{m.group(0)}' in {target.name}:{lineno} "
                    "(verify claim carries required structured evidence)"
                )
    return warnings


def validate_authoritative_woland_registry(
    policy: WolandSeatPolicy,
    steps: list[StepSpec],
    repo_root: Path,
) -> list[str]:
    errors: list[str] = []
    if policy.canonical_roster_source != AUTHORITATIVE_RETINUE_REL:
        errors.append(
            f"woland_seat_policy.canonical_roster_source must be '{AUTHORITATIVE_RETINUE_REL}', "
            f"got '{policy.canonical_roster_source}'"
        )
    retinue_path = repo_root / policy.canonical_roster_source
    if not retinue_path.exists():
        errors.append(f"Authoritative Woland registry missing: {policy.canonical_roster_source}")
        return errors

    raw = retinue_path.read_bytes()
    actual_sha = sha256_bytes(raw)
    if actual_sha != policy.canonical_roster_sha256:
        errors.append(
            f"Authoritative Woland registry SHA-256 mismatch for {policy.canonical_roster_source}: "
            f"expected {policy.canonical_roster_sha256}, got {actual_sha}"
        )

    retinue = yaml.safe_load(raw.decode("utf-8"))
    if not isinstance(retinue, dict):
        errors.append("Authoritative Woland registry is not a YAML mapping")
        return errors

    auth_seats = [c["name"] for c in retinue.get("characters", []) if isinstance(c, dict) and "name" in c]
    auth_excluded = [t["name"] for t in retinue.get("target_antipatterns", []) if isinstance(t, dict) and "name" in t]

    if len(auth_seats) != 22 or len(set(auth_seats)) != 22:
        errors.append(f"Authoritative Woland registry expected 22 distinct characters, found {len(auth_seats)}")
        return errors

    auth_seat_set = set(auth_seats)
    auth_excluded_set = set(auth_excluded)

    if len(set(policy.canonical_22_seats)) != 22 or set(policy.canonical_22_seats) != auth_seat_set:
        extra = sorted(set(policy.canonical_22_seats) - auth_seat_set)
        missing = sorted(auth_seat_set - set(policy.canonical_22_seats))
        errors.append(
            f"woland_seat_policy.canonical_22_seats diverges from authoritative registry "
            f"(extra={extra}, missing={missing})"
        )

    if set(policy.non_seat_excluded) != auth_excluded_set:
        errors.append(
            f"woland_seat_policy.non_seat_excluded diverges from authoritative registry "
            f"(got={sorted(set(policy.non_seat_excluded))}, expected={sorted(auth_excluded_set)})"
        )

    for step in steps:
        for seat in step.woland_seats:
            if seat in auth_excluded_set:
                errors.append(f"{step.id}: excluded anti-pattern '{seat}' assigned as Woland seat")
            elif seat not in auth_seat_set:
                errors.append(f"{step.id}: non-canonical Woland seat '{seat}' (not in {policy.canonical_roster_source})")
    return errors


def validate_structured_claim_hygiene(
    ledger: dict[str, Any],
    consolidation: dict[str, Any],
    here: Path,
) -> tuple[list[str], list[str]]:
    errors: list[str] = []
    warnings: list[str] = []

    receipts_by_script: dict[str, dict[str, Any]] = {}
    for rec in consolidation.get("python_replay_receipts", []):
        name = Path(rec.get("script", "")).name
        if name:
            receipts_by_script[name] = rec

    lean_built = bool(consolidation.get("execution_boundary", {}).get("lean_build_executed", False))

    for c in ledger.get("claims", []):
        cid = c.get("id", "<missing>")
        status = c.get("epistemic_status", "")
        hyps = c.get("exact_hypotheses")
        cites = c.get("source_citations")
        py_w = c.get("python_witnesses", [])
        lean_decls = c.get("lean_declarations", [])
        ob = c.get("outstanding_obligation")
        holds_on = c.get("holds_on")
        lifecycle = c.get("lifecycle_state")

        if lifecycle not in ALLOWED_LIFECYCLE_STATES:
            errors.append(f"Claim {cid}: invalid lifecycle_state '{lifecycle}'")
        if not isinstance(c.get("claim_version"), int) or isinstance(c.get("claim_version"), bool) or c["claim_version"] < 1:
            errors.append(f"Claim {cid}: claim_version must be integer >= 1")

        if status in ("PROVED", "PROVED_IN_PROSE"):
            if not hyps or not cites:
                errors.append(f"Claim {cid} [{status}]: requires non-empty exact_hypotheses and source_citations")
        elif status == "PYTHON_EXACT_CHECKED":
            if not py_w:
                errors.append(f"Claim {cid} [{status}]: requires non-empty python_witnesses")
            for w in py_w:
                py_files = PY_FILENAME_RE.findall(str(w))
                if py_files:
                    for pyf in py_files:
                        if not (here / pyf).exists():
                            errors.append(f"Claim {cid}: python_witness '{pyf}' does not exist in {here.name}/")
                        rec = receipts_by_script.get(pyf)
                        if rec is None or rec.get("exit_code") != 0:
                            errors.append(f"Claim {cid}: python_witness '{pyf}' lacks passing replay receipt in 005_source_consolidation.json")
                elif "two_ship_qmgr" in str(w):
                    if not (here / "two_ship_qmgr.md").exists():
                        errors.append(f"Claim {cid}: inline witness transcript two_ship_qmgr.md missing")
                    else:
                        warnings.append(f"[INLINE_WITNESS] {cid}: cites inline transcript script rather than standalone replayed checker ({w})")
                else:
                    warnings.append(f"[NON_STANDALONE_WITNESS] {cid}: python_witness '{w}' is not bound to a standalone .py receipt")
        elif status == "LEAN_CHECKED_REPORTED":
            if not lean_decls:
                errors.append(f"Claim {cid} [{status}]: requires non-empty lean_declarations")
            if lean_built:
                errors.append(f"Claim {cid}: execution_boundary claims Lean build executed without Lean receipt")
            lean_refs = [f for d in lean_decls for f in LEAN_FILENAME_RE.findall(str(d))]
            for lf in lean_refs:
                if not (here / lf).exists():
                    errors.append(f"Claim {cid}: cited Lean file '{lf}' missing from {here.name}/")
        elif status == "FINITE_EXPERIMENT":
            if not (py_w or cites) or not holds_on:
                errors.append(f"Claim {cid} [{status}]: requires witness/source and explicit finite-scope holds_on")
        elif status == "CONDITIONAL_THEOREM":
            if not hyps or not ob:
                errors.append(f"Claim {cid} [{status}]: requires explicit exact_hypotheses and outstanding_obligation")
        elif status in ("CONJECTURE", "UNRESOLVED", "OPEN", "UNEXECUTED_PROMPT"):
            if not ob:
                errors.append(f"Claim {cid} [{status}]: requires non-empty outstanding_obligation")
        else:
            errors.append(f"Claim {cid}: unrecognized epistemic_status '{status}'")

    for r in ledger.get("refuted_claims_and_counterexamples", []):
        rid = r.get("id", "<missing>")
        for req in ("refuted_claim", "counterexample", "source"):
            if not r.get(req):
                errors.append(f"Refuted entry {rid}: missing required field '{req}'")
        if r.get("lifecycle_state") != "refuted_control":
            errors.append(f"Refuted entry {rid}: lifecycle_state must be 'refuted_control'")

    return errors, warnings


def validate_prerequisite_resolution(
    steps: list[StepSpec],
    ledger: dict[str, Any],
    resolution: dict[str, Any],
    repo_root: Path,
) -> tuple[list[str], list[str]]:
    """Strict claim resolution (no prefix regex!)."""
    errors: list[str] = []
    warnings: list[str] = []

    res_map: dict[str, dict[str, Any]] = {}
    for entry in resolution.get("entries", []):
        eid = entry.get("id")
        if not eid:
            errors.append("006_prerequisite_resolution.json: entry missing 'id'")
            continue
        if eid in res_map:
            errors.append(f"006_prerequisite_resolution.json: duplicate entry '{eid}'")
            continue
        kind = entry.get("resolution_kind")
        if kind not in ALLOWED_RESOLUTION_KINDS:
            errors.append(f"Resolution {eid}: invalid resolution_kind '{kind}'")
        lc = entry.get("lifecycle_state")
        if lc not in ALLOWED_LIFECYCLE_STATES:
            errors.append(f"Resolution {eid}: invalid lifecycle_state '{lc}'")
        if kind == "unresolved_obligation" and entry.get("can_authorize_downstream_promotion") is not False:
            errors.append(f"Resolution {eid}: unresolved_obligation cannot authorize downstream promotion")
        if lc in ("superseded", "challenged", "refuted_control") and entry.get("can_authorize_downstream_promotion") is not False:
            errors.append(f"Resolution {eid}: lifecycle_state '{lc}' cannot authorize downstream promotion")
        if kind == "atlas_verified":
            sp = entry.get("source_path")
            if not sp or not (repo_root / sp).exists():
                errors.append(f"Resolution {eid}: atlas_verified source_path missing: {sp}")
            else:
                txt = (repo_root / sp).read_text(encoding="utf-8", errors="ignore")
                if eid not in txt:
                    errors.append(f"Resolution {eid}: literal ID not found in atlas_verified source_path {sp}")
        res_map[eid] = entry

    known_local = (
        {c["id"] for c in ledger.get("claims", [])}
        | {r["id"] for r in ledger.get("refuted_claims_and_counterexamples", [])}
        | {o["id"] for o in ledger.get("operads", [])}
        | {a["id"] for a in ledger.get("antibodies", [])}
    )

    for step in steps:
        for cid in step.prerequisite_claims:
            entry = res_map.get(cid)
            if entry is None:
                if cid in known_local:
                    errors.append(f"{step.id}: local claim '{cid}' missing from 006_prerequisite_resolution.json")
                else:
                    errors.append(f"{step.id}: unresolved prerequisite_claim '{cid}' (prefix regex disabled)")
                continue
            if entry.get("lifecycle_state") == "superseded":
                errors.append(
                    f"{step.id}: prerequisite_claim '{cid}' is superseded; "
                    f"reference active_claim_ref '{entry.get('active_claim_ref')}' instead"
                )
            elif entry.get("resolution_kind") == "unresolved_obligation":
                warnings.append(
                    f"[UNRESOLVED_PREREQ] {step.id}: '{cid}' is an unresolved_obligation "
                    "(cannot authorize unconditional downstream promotion)"
                )

    return errors, warnings


def _git_ls_tree(repo_root: Path, revision: str, rel_path: str) -> dict[str, str]:
    """Return {repo_rel_path: git_blob_sha} for all files under rel_path at revision."""
    r = subprocess.run(
        ["git", "-C", str(repo_root), "ls-tree", "-r", revision, "--", rel_path],
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        raise RuntimeError(f"git ls-tree failed for {revision}:{rel_path}: {r.stderr.strip()}")
    out: dict[str, str] = {}
    for line in r.stdout.splitlines():
        if not line.strip():
            continue
        meta, path = line.split("\t", 1)
        _mode, obj_type, blob_sha = meta.split()
        if obj_type == "blob":
            out[path.replace("\\", "/")] = blob_sha
    return out


def _git_cat_blob(repo_root: Path, blob_sha: str) -> bytes:
    r = subprocess.run(
        ["git", "-C", str(repo_root), "cat-file", "-p", blob_sha],
        capture_output=True,
    )
    if r.returncode != 0:
        raise RuntimeError(f"git cat-file failed for {blob_sha}")
    return r.stdout


def validate_historical_custody(
    consolidation: dict[str, Any],
    repo_root: Path,
    here: Path,
    *,
    verify_git_objects: bool = True,
) -> tuple[list[str], dict[str, int]]:
    errors: list[str] = []
    counts = {"historical": 0, "moved_or_retained": 0, "retired": 0, "untouched": 0}

    files = consolidation.get("files")
    pins = consolidation.get("pinned_revisions")
    if not isinstance(files, list) or len(files) == 0:
        return ["005_source_consolidation.json: 'files' must be a non-empty list"], counts
    if not isinstance(pins, dict) or len(pins) == 0:
        return ["005_source_consolidation.json: 'pinned_revisions' must be a non-empty object"], counts

    # Enumerate S_historical directly from pinned Git trees
    s_historical: dict[str, tuple[str, str]] = {}  # path -> (revision, blob_sha)
    if verify_git_objects:
        for key, info in pins.items():
            rev = info.get("revision")
            rel = info.get("path")
            if not rev or not rel:
                errors.append(f"pinned_revisions.{key}: missing revision or path")
                continue
            try:
                tree = _git_ls_tree(repo_root, rev, rel)
            except RuntimeError as exc:
                errors.append(str(exc))
                continue
            for p, blob in tree.items():
                s_historical[p] = (rev, blob)
        counts["historical"] = len(s_historical)

    manifest_by_orig: dict[str, dict[str, Any]] = {}
    for entry in files:
        orig = entry.get("original_path")
        if not orig:
            errors.append("005_source_consolidation.json: entry missing original_path")
            continue
        if orig in manifest_by_orig:
            errors.append(f"005_source_consolidation.json: duplicate original_path '{orig}'")
            continue
        manifest_by_orig[orig] = entry

    if verify_git_objects:
        missing = sorted(set(s_historical) - set(manifest_by_orig))
        extra = sorted(set(manifest_by_orig) - set(s_historical))
        if missing:
            errors.append(f"Consolidation manifest missing {len(missing)} pinned historical file(s): {missing}")
        if extra:
            errors.append(f"Consolidation manifest has {len(extra)} unexpected file(s) not in pinned Git trees: {extra}")

    for orig, entry in manifest_by_orig.items():
        expected_orig_sha = entry.get("original_sha256")
        expected_bytes = entry.get("bytes")
        disp = entry.get("disposition", "")
        loc = entry.get("canonical_location")
        expected_dest_sha = entry.get("canonical_sha256")

        if not expected_orig_sha or not re.fullmatch(r"[0-9a-f]{64}", expected_orig_sha):
            errors.append(f"Custody {orig}: invalid original_sha256")
        if not isinstance(expected_bytes, int) or isinstance(expected_bytes, bool) or expected_bytes < 0:
            errors.append(f"Custody {orig}: invalid byte count")

        # Verify original pinned Git blob bytes + SHA-256 (even for retired files!)
        if verify_git_objects and orig in s_historical:
            rev, blob_sha = s_historical[orig]
            if entry.get("original_revision") != rev:
                errors.append(f"Custody {orig}: original_revision mismatch ({entry.get('original_revision')} != {rev})")
            if entry.get("git_blob_sha1") != blob_sha:
                errors.append(f"Custody {orig}: git_blob_sha1 mismatch (expected {entry.get('git_blob_sha1')}, got {blob_sha})")
            blob_bytes = _git_cat_blob(repo_root, blob_sha)
            actual_lf_sha = sha256_bytes(blob_bytes)
            actual_crlf_bytes = blob_bytes.replace(b"\n", b"\r\n")
            actual_crlf_sha = sha256_bytes(actual_crlf_bytes)
            if entry.get("git_blob_sha256_lf") != actual_lf_sha:
                errors.append(f"Custody {orig}: Git blob LF SHA-256 mismatch (expected {entry.get('git_blob_sha256_lf')}, got {actual_lf_sha})")
            if entry.get("git_blob_bytes_lf") != len(blob_bytes):
                errors.append(f"Custody {orig}: Git blob LF byte length mismatch (expected {entry.get('git_blob_bytes_lf')}, got {len(blob_bytes)})")
            enc = entry.get("original_sha256_encoding")
            if enc == "LF (git blob)":
                if expected_orig_sha != actual_lf_sha or expected_bytes != len(blob_bytes):
                    errors.append(f"Custody {orig}: original_sha256/bytes mismatch against LF Git blob")
            elif enc == "CRLF (windows checkout)":
                if expected_orig_sha != actual_crlf_sha or expected_bytes != len(actual_crlf_bytes):
                    errors.append(f"Custody {orig}: original_sha256/bytes mismatch against CRLF-decoded Git blob")
            else:
                if expected_orig_sha not in (actual_lf_sha, actual_crlf_sha):
                    errors.append(f"Custody {orig}: original_sha256 matches neither LF nor CRLF Git blob bytes")

        if loc is None:
            counts["retired"] += 1
            if disp not in ("CONSOLIDATED", "SUPERSEDED"):
                errors.append(f"Custody {orig}: null canonical_location requires retired disposition, got '{disp}'")
            if expected_dest_sha is not None:
                errors.append(f"Custody {orig}: retired file must have canonical_sha256=null")
            if (repo_root / orig).exists():
                errors.append(f"Custody {orig}: retired file still exists on disk at original_path")
        else:
            if disp == "UNTOUCHED_OUTSIDE_SCOPE":
                counts["untouched"] += 1
            else:
                counts["moved_or_retained"] += 1
            p = repo_root / loc
            if not p.exists():
                errors.append(f"Consolidation file missing at canonical_location: {loc}")
            else:
                actual_sha = sha256_file(p)
                if actual_sha != expected_dest_sha:
                    errors.append(f"SHA-256 mismatch for {loc}: expected {expected_dest_sha}, got {actual_sha}")

    # Retired subdirectories must be gone
    for d in RETIRED_SUBDIRS:
        if (here / d).exists():
            errors.append(f"Retired subdirectory still exists: {d}")

    return errors, counts


def validate_all(
    raw_doc: dict[str, Any],
    *,
    ledger: dict[str, Any] | None = None,
    consolidation: dict[str, Any] | None = None,
    resolution: dict[str, Any] | None = None,
    repo_root: Path = REPO_ROOT,
    here: Path = HERE,
    verify_git_objects: bool = True,
    run_advisory_lint: bool = True,
) -> tuple[list[str], list[str], dict[str, int]]:
    errors: list[str] = []
    warnings: list[str] = []
    custody_counts = {"historical": 0, "moved_or_retained": 0, "retired": 0, "untouched": 0}

    # 1. Strict Pydantic v2 schema validation
    try:
        spec = ExpeditionSpec.model_validate(raw_doc)
    except ValidationError as exc:
        for err in exc.errors():
            loc = ".".join(str(x) for x in err["loc"])
            errors.append(f"Schema error at '{loc}': {err['msg']}")
        return errors, warnings, custody_counts

    ledger = ledger if ledger is not None else load_json(here / CLAIM_LEDGER_PATH.name)
    consolidation = consolidation if consolidation is not None else load_json(here / CONSOLIDATION_PATH.name)
    resolution = resolution if resolution is not None else load_json(here / RESOLUTION_PATH.name)

    # 2. Step count, ordering, uniqueness, block bounds, debt codes, blind flags, basin streak, and DAG (R01 fix)
    if len(spec.steps) != 50:
        errors.append(f"Expected exactly 50 steps, found {len(spec.steps)}")

    block_ranges: dict[int, tuple[int, int]] = {}
    for b in spec.blocks:
        rng = _parse_block_range(b.steps)
        if rng is None:
            errors.append(f"Block {b.block}: malformed steps range '{b.steps}'")
        else:
            block_ranges[b.block] = rng

    blind_set = set(spec.sg0_runner_compatibility.execution_budget_plan.blind_steps)
    seen_ids: dict[str, int] = {}
    dep_graph: dict[str, list[str]] = {}
    basin_streak = 0
    prev_basin: str | None = None

    for idx, step in enumerate(spec.steps, start=1):
        expected_id = f"TS-NEXT-{idx:03d}"
        sid = step.id
        if sid != expected_id:
            errors.append(f"Step {idx}: expected id {expected_id}, got {sid}")
        if step.step_number != idx:
            errors.append(f"{sid}: expected step_number {idx}, got {step.step_number}")
        if sid in seen_ids:
            errors.append(f"Step {idx}: duplicate step id '{sid}'")

        # R01 FIX: validate dependencies BEFORE inserting sid into seen_ids!
        for dep in step.depends_on_steps:
            if dep == sid:
                errors.append(f"{sid}: self-dependency '{dep}' is forbidden")
            elif dep not in seen_ids:
                errors.append(f"{sid}: dependency '{dep}' is missing or forward-referencing")

        # Register ONLY after dependency validation
        seen_ids[sid] = idx
        dep_graph[sid] = list(step.depends_on_steps)

        # Block range consistency
        if step.block not in block_ranges:
            errors.append(f"{sid}: unknown block {step.block}")
        else:
            lo, hi = block_ranges[step.block]
            if not (lo <= step.step_number <= hi):
                errors.append(f"{sid}: step_number {step.step_number} outside block {step.block} range [{lo}, {hi}]")

        # Debt taxonomy check
        for debt in step.debt_types:
            if debt not in spec.debt_taxonomy:
                errors.append(f"{sid}: unknown debt_type '{debt}'")

        # Stride upper bound check
        if step.stride_k > spec.adaptive_stride_contract.max_unqualified_stride_k:
            errors.append(
                f"{sid}: stride_k={step.stride_k} exceeds max_unqualified_stride_k="
                f"{spec.adaptive_stride_contract.max_unqualified_stride_k}"
            )

        # Blind consistency
        if step.nano_projection.blind != (sid in blind_set):
            errors.append(
                f"{sid}: nano_projection.blind={step.nano_projection.blind} disagrees with "
                f"execution_budget_plan.blind_steps"
            )

        # Atlas and source packet paths exist
        for ref in step.atlas_references:
            if not (repo_root / ref).exists():
                errors.append(f"{sid}: atlas_reference does not exist: {ref}")
        for sp in step.source_packet:
            if not (repo_root / sp).exists():
                errors.append(f"{sid}: source_packet path does not exist: {sp}")

        # Nano basin streak limit
        basin = step.nano_projection.basin
        if basin == prev_basin:
            basin_streak += 1
        else:
            basin_streak = 1
            prev_basin = basin
        if basin_streak > 3:
            errors.append(f"{sid}: basin streak {basin_streak} exceeds Nano max of 3 ({basin})")

    # Defense-in-depth cycle detection
    for cyc in _find_cycles(dep_graph):
        errors.append(f"Dependency cycle detected: {' -> '.join(cyc)}")

    # 3. Authoritative Woland 22-seat registry verification (R04)
    errors.extend(validate_authoritative_woland_registry(spec.woland_seat_policy, spec.steps, repo_root))

    # 4. Strict prerequisite claim resolution without regex (R03 + R10)
    res_errors, res_warnings = validate_prerequisite_resolution(spec.steps, ledger, resolution, repo_root)
    errors.extend(res_errors)
    warnings.extend(res_warnings)

    # 5. Structured claim-hygiene verification (R07)
    ch_errors, ch_warnings = validate_structured_claim_hygiene(ledger, consolidation, here)
    errors.extend(ch_errors)
    warnings.extend(ch_warnings)

    # 6. Historical custody Git-object verification (R06)
    cust_errors, custody_counts = validate_historical_custody(
        consolidation, repo_root, here, verify_git_objects=verify_git_objects
    )
    errors.extend(cust_errors)

    # 7. Advisory-only lexical lint (R07)
    if run_advisory_lint:
        warnings.extend(advisory_lexical_lint([here / RECORD_PATH.name, here / YAML_PATH.name]))

    return errors, warnings, custody_counts


def derive_block_edges(doc: dict[str, Any]) -> list[tuple[int, int]]:
    """Derive sorted unique cross-block Mermaid edges directly from step dependencies."""
    step_block = {s["id"]: s["block"] for s in doc["steps"]}
    edges: set[tuple[int, int]] = set()
    for s in doc["steps"]:
        dst = s["block"]
        for dep in s.get("depends_on_steps", []):
            src = step_block.get(dep)
            if src is not None and src != dst:
                edges.add((src, dst))
    return sorted(edges)


def render_markdown(doc: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append("# Two Ships — The Next 50 (Generated View)")
    lines.append("")
    lines.append(
        "> **GENERATED FILE — DO NOT EDIT BY HAND.** "
        "Authoritative source: [`004_next_50.yaml`](004_next_50.yaml). "
        "Render/verify with `py -3.12 validate_and_render_next_50.py --render` / `--check`."
    )
    lines.append("")
    lines.append(f"**AuthorityEffect:** `{doc['authority_effect']}`  ")
    lines.append(f"**Execution Status:** `{doc['execution_status']}`  ")
    lines.append(f"**Base `origin/main` SHA:** `{doc['base_origin_main_sha']}`  ")
    if doc.get("merged_origin_main_sha"):
        lines.append(f"**Merged `origin/main` SHA:** `{doc['merged_origin_main_sha']}`  ")
    lines.append(f"**Principal Research Question:** {doc['principal_research_question']}")
    lines.append("")
    lines.append("## 1. Ten-Block Expedition Overview")
    lines.append("")
    lines.append("| Block | Steps | Principal Objective |")
    lines.append("|---:|---|---|")
    for b in doc["blocks"]:
        lines.append(f"| {b['block']} | `{b['steps']}` | {b['title']} |")
    lines.append("")

    lines.append("## 2. Standing Fences")
    lines.append("")
    for f in doc["standing_fences"]:
        lines.append(f"- {f}")
    lines.append("")

    lines.append("## 3. Prerequisite and Obstruction Dependency Graph (Derived from YAML)")
    lines.append("")
    lines.append("```mermaid")
    lines.append("flowchart TD")
    for b in doc["blocks"]:
        bid = f"B{b['block']}"
        label = f"Block {b['block']}: {b['title']} ({b['steps']})"
        lines.append(f'    {bid}["{label}"]')
    for src, dst in derive_block_edges(doc):
        lines.append(f"    B{src} --> B{dst}")
    lines.append("```")
    lines.append("")

    lines.append("## 4. Adaptive-Stride, Basin-Escape, and Milestone Contracts")
    lines.append("")
    asc = doc["adaptive_stride_contract"]
    lines.append(f"- **Adaptive stride:** `{asc['notation']}` (max unqualified `k = {asc['max_unqualified_stride_k']}`). {asc['rule']}")
    lines.append(f"  - Separate required fields: {', '.join(f'`{x}`' for x in asc['required_separate_records'])}.")
    bec = doc["basin_escape_contract"]
    lines.append(f"- **Basin-escape trigger:** {bec['trigger']}")
    lines.append(f"  - Hard rule: {bec['hard_rule']}")
    for opt in bec["escape_options"]:
        lines.append(f"  - Option: {opt}")
    mac = doc["milestone_audit_contract"]
    lines.append(f"- **5-step milestone audits:** {', '.join(f'`{s}`' for s in mac['audit_steps'])}.")
    lines.append(f"  - Independent dimensions: {', '.join(f'`{d}`' for d in mac['independent_dimensions'])}.")
    lines.append(f"  - Rule: {mac['rule']}")
    lines.append("")

    lines.append("## 5. SG0 / Omega Engine Nano 4-Column Projection (Human View Only)")
    lines.append("")
    lines.append("> Note: Stock `omega_engine_nano` drops prerequisite claims, source packets, competing approaches, success/failure criteria, verification scope, basin exits, and seat assignments. Use `nano_execution_adapter.py` as the authoritative execution projection.")
    lines.append("")
    lines.append("| number | Basin | assignment | deliverable |")
    lines.append("|---:|---|---|---|")
    for s in doc["steps"]:
        np = s["nano_projection"]
        blind_tag = " [BLIND]" if np.get("blind") else ""
        assign = f"{s['id']}: {s['title']}{blind_tag} (`check={np['check_kind']}`, `k={s['stride_k']}`)"
        deliv = np["deliverable"].replace("|", "/")
        lines.append(f"| {s['step_number']} | {np['basin']} | {assign} | {deliv} |")
    lines.append("")

    lines.append("## 6. All 50 Step Specifications (`TS-NEXT-001` through `TS-NEXT-050`)")
    lines.append("")
    for s in doc["steps"]:
        lines.append(f"### {s['id']} — {s['title']}")
        lines.append("")
        lines.append(f"- **Block / Stride / Debts:** Block {s['block']} | `k={s['stride_k']}` | Debts: {', '.join(f'`{d}`' for d in s['debt_types'])}")
        lines.append(f"- **Parent demand:** {s['parent_demand']}")
        lines.append(f"- **Current frontier:** {s['current_frontier']}")
        lines.append(f"- **Depends on steps:** {', '.join(f'`{d}`' for d in s['depends_on_steps']) if s['depends_on_steps'] else 'none (root)'}")
        lines.append(f"- **Atlas references:** {', '.join(f'`{r}`' for r in s['atlas_references'])}")
        lines.append(f"- **Prerequisite claims:** {', '.join(f'`{c}`' for c in s['prerequisite_claims'])}")
        lines.append(f"- **Supplied terms:** {', '.join(f'`{t}`' for t in s['supplied_terms'])}")
        lines.append(f"- **Forcing demand:** {s['forcing_demand']}")
        lines.append(f"- **Principal research question:** {s['principal_research_question']}")
        lines.append(f"- **Expected information gain:** {s['expected_information_gain']}")
        lines.append(f"- **Reuse results:** {', '.join(f'`{r}`' for r in s['reuse_results'])}")
        lines.append(f"- **Proposed operads:** {', '.join(f'`{o}`' for o in s['proposed_operads'])}")
        lines.append(f"- **Relevant antibodies:** {', '.join(f'`{a}`' for a in s['relevant_antibodies'])}")
        lines.append(f"- **Expected obstruction:** {s['expected_obstruction']}")
        lines.append(f"- **Competing approaches:** {'; '.join(s['competing_approaches'])}")
        lines.append(f"- **Evidence required:** {s['evidence_required']}")
        lines.append(f"- **Admissible lifts:** {'; '.join(s['admissible_lifts'])}")
        lines.append(f"- **Success criterion:** {s['success_criterion']}")
        lines.append(f"- **Failure criterion:** {s['failure_criterion']}")
        lines.append(f"- **Basin exit:** {s['basin_exit']}")
        lines.append(f"- **Continuation:** {s['continuation']}")
        lines.append(f"- **Verification scope:** {s['verification_scope']}")
        lines.append(f"- **Source packet:** {', '.join(f'`{p}`' for p in s['source_packet'])}")
        lines.append(f"- **Woland seats:** {', '.join(s['woland_seats'])}")
        np = s["nano_projection"]
        lines.append(f"- **Nano projection:** Basin=`{np['basin']}`, check=`{np['check_kind']}`, blind=`{np.get('blind', False)}`")
        lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def check_bytes_identical(md_path: Path, rendered: str) -> bool:
    """Compare raw UTF-8 bytes without newline normalization (R05/R07 fix)."""
    if not md_path.exists():
        return False
    return md_path.read_bytes() == rendered.encode("utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Validate 004_next_50.yaml with strict Pydantic v2 + Git custody and render/check 003_next_50.md"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--render", action="store_true", help="Validate and write 003_next_50.md as LF UTF-8 bytes")
    mode.add_argument("--check", action="store_true", help="Validate and verify 003_next_50.md matches raw UTF-8 bytes")
    args = parser.parse_args()

    doc = load_yaml(YAML_PATH)
    errors, warnings, custody = validate_all(doc)
    for w in warnings:
        print(f"WARN: {w}", file=sys.stderr)
    if errors:
        print(f"VALIDATION FAILED ({len(errors)} error(s)):", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    rendered = render_markdown(doc)
    expected_bytes = rendered.encode("utf-8")
    if args.render:
        MD_PATH.write_bytes(expected_bytes)
        print(
            f"PASS: validated 50 steps, authoritative Woland registry, prerequisite resolution, "
            f"structured claim hygiene, and Git custody {custody}; "
            f"rendered {MD_PATH.name} ({len(expected_bytes)} bytes, {len(warnings)} advisory warning(s))."
        )
        return 0

    if not MD_PATH.exists():
        print(f"FAIL: {MD_PATH.name} does not exist; run --render first", file=sys.stderr)
        return 1
    actual_bytes = MD_PATH.read_bytes()
    if actual_bytes != expected_bytes:
        print(
            f"FAIL: {MD_PATH.name} byte mismatch vs {YAML_PATH.name} "
            f"(actual={len(actual_bytes)} B, expected={len(expected_bytes)} B); re-run --render",
            file=sys.stderr,
        )
        return 1

    print(
        f"PASS: {YAML_PATH.name}, {MD_PATH.name}, {CLAIM_LEDGER_PATH.name}, "
        f"{RESOLUTION_PATH.name}, and {CONSOLIDATION_PATH.name} validated cleanly "
        f"(50/50 steps, custody={custody}, byte-identical LF render, {len(warnings)} advisory warning(s))."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
