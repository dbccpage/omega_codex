"""Walk bundle builder for Omega Engine Nano.

Creates the canonical walk directory layout (`prompts/`, `responses/`, `antibodies/`,
`operads/`, `rules/`, `patterns/{anti,helpful}/`, `skills/`, `antiskills/`, `lean4/`),
writes SHA-256-linked YAML prompt/response files and flat JSON records, generates Lean 4
obligation scaffolds (without proving or compiling them), and emits:

- `ddc.jsonl` — DDC operational tape grounded in `atlas/ANA-008-DDC`
  (alphabet `E, R, C, I, Λ, D, M, T` and `DdcTapeStepWire` fields `letter`, `after`, `witness`).
- `uts.jsonl` — Unified Trace System JSONL grounded in
  `atlas/ANA-002-MOSCOW/.codex/trace/historical/unified_trace_system_v0.md`.
- `uns.md` — 7-Act Unified Narrative System Markdown grounded in
  `atlas/ANA-002-MOSCOW/.codex/uns/historical/unified_narrative_system_v0.md`.

AuthorityEffect: None. Does not fabricate perception/SBE metrics, provider receipts,
or Lean proofs.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Mapping, Sequence

# --- Canonical DDC alphabet and tape rules (matching atlas/ANA-008-DDC/code/ddc/) ---

DDC_LETTERS: tuple[str, ...] = ("E", "R", "C", "I", "Λ", "D", "M", "T")
DDC_NAMES: dict[str, str] = {
    "E": "ExactRepair",
    "R": "ResidualProjection",
    "C": "ContextExposure",
    "I": "Integration",
    "Λ": "Lift",
    "D": "Descent",
    "M": "Refusal",
    "T": "Terminalize",
}
_LIFT_ALIASES: dict[str, str] = {"\\Lambda": "Λ", "Lambda": "Λ", "Meta": "Λ"}

DDC_REFUSAL_REASONS: tuple[str, ...] = (
    "REFUSED_INVALID_WITNESS",
    "REFUSED_BUDGET_EXHAUSTED",
    "REFUSED_NON_ZERO_CURL",
    "REFUSED_UNLICENSED_LIFT",
    "REFUSED_LIFT_TRIGGER",
    "REFUSED_MISSING_LOSS_LEDGER",
    "REFUSED_MISSING_RECEIPT",
    "REFUSED_REQUIRES_LIFT",
    "REFUSED_DETECTOR_INADEQUATE",
    "REFUSED_OPEN_OBSTRUCTION",
)

WALK_CATEGORIES: tuple[str, ...] = (
    "prompts",
    "responses",
    "antibodies",
    "operads",
    "rules",
    "patterns/anti",
    "patterns/helpful",
    "skills",
    "antiskills",
)

ARTIFACT_KEYS_9: tuple[str, ...] = (
    "prompt_sha256",
    "prompt_file",
    "fk_basis",
    "step",
    "source",
    "name",
    "scope",
    "evidence",
    "open_obligations",
)
ARTIFACT_KEYS_11: tuple[str, ...] = (
    "prompt_sha256",
    "prompt_file",
    "fk_basis",
    "step",
    "source",
    "name",
    "kind",
    "dual",
    "scope",
    "evidence",
    "open_obligations",
)


class TapeRuleViolation(ValueError):
    """Raised when a DDC tape sequence violates canonical ANA-008-DDC rules."""

    def __init__(self, code: str, letter: str | None = None, index: int | None = None) -> None:
        self.code = code
        self.letter = letter
        self.index = index
        msg = f"{code}({letter!r}) at {index}" if letter is not None else code
        super().__init__(msg)


def normalize_ddc_letter(raw: str) -> str:
    if not isinstance(raw, str):
        raise TapeRuleViolation("UnknownLetter", str(raw))
    if raw in DDC_NAMES:
        return raw
    if raw in _LIFT_ALIASES:
        return _LIFT_ALIASES[raw]
    raise TapeRuleViolation("UnknownLetter", raw)


def validate_ddc_tape(raw_letters: Sequence[str]) -> tuple[str, ...]:
    """Validate a DDC letter sequence against ANA-008-DDC control rules.

    Check order per letter: unknown-letter before control rules.
    `T` forbids subsequent letters; `M` absorbs all letters except `C`, `Λ`, `T`.
    """
    items = list(raw_letters)
    if not items:
        raise TapeRuleViolation("EmptyTape")
    out: list[str] = []
    state = "Open"  # Open | Refused | Terminalized
    for i, raw in enumerate(items):
        try:
            letter = normalize_ddc_letter(raw)
        except TapeRuleViolation:
            raise TapeRuleViolation("UnknownLetter", raw, i) from None
        if state == "Terminalized":
            raise TapeRuleViolation("LetterAfterTerminal", letter, i)
        if state == "Refused" and letter not in ("C", "Λ", "T"):
            raise TapeRuleViolation("RefusalAbsorbing", letter, i)
        out.append(letter)
        if letter == "T":
            state = "Terminalized"
        elif letter == "M":
            state = "Refused"
        else:
            state = "Open"
    return tuple(out)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _normalize_lf(text: str) -> str:
    return text.replace("\r\n", "\n").replace("\r", "\n").rstrip("\n")


def _slug(name: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-") or "item"


def _fmt_block_scalar(text: str) -> str:
    lines = _normalize_lf(text).split("\n")
    indented = ["  " + ln if ln != "" else "" for ln in lines]
    return "|2-\n" + "\n".join(indented)


def _json_line(obj: Mapping[str, Any]) -> str:
    return json.dumps(obj, ensure_ascii=False, allow_nan=False) + "\n"


def _json_pretty(obj: Any) -> str:
    return json.dumps(obj, indent=2, ensure_ascii=False, allow_nan=False) + "\n"


def _lean_escape(text: str) -> str:
    return text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", " ").replace("\r", " ")


# --- Bundle directory scaffold ---

def ensure_walk_folders(bundle_dir: Path, *, with_lean: bool = True) -> dict[str, Path]:
    """Create the canonical walk category folders (plus optional `lean4/`)."""
    bundle_dir.mkdir(parents=True, exist_ok=True)
    paths: dict[str, Path] = {}
    for rel in WALK_CATEGORIES:
        p = bundle_dir / rel
        p.mkdir(parents=True, exist_ok=True)
        paths[rel] = p
    if with_lean:
        lp = bundle_dir / "lean4"
        lp.mkdir(parents=True, exist_ok=True)
        paths["lean4"] = lp
    return paths


# --- YAML prompt & response writers ---

def write_prompt_yaml(
    prompts_dir: Path,
    filename: str,
    *,
    step: str,
    sources: Sequence[str],
    prompt: str,
) -> tuple[Path, str]:
    body = _normalize_lf(prompt)
    digest = sha256_text(body)
    content = (
        f"sha256: {digest}\n"
        f"step: {json.dumps(step, ensure_ascii=False)}\n"
        f"sources: {json.dumps(list(sources), ensure_ascii=False)}\n"
        f"prompt: {_fmt_block_scalar(body)}\n"
    )
    out = prompts_dir / filename
    out.write_text(content, encoding="utf-8", newline="\n")
    return out, digest


def write_response_yaml(
    responses_dir: Path,
    filename: str,
    *,
    prompt_sha256: str,
    prompt_file: str,
    step: str,
    role: str,
    source: str,
    finish: str,
    checks: Mapping[str, Any],
    response: str,
) -> tuple[Path, str]:
    body = _normalize_lf(response)
    digest = sha256_text(body)
    content = (
        f"sha256: {digest}\n"
        f'prompt_sha256: "{prompt_sha256}"\n'
        f'prompt_file: "{prompt_file}"\n'
        f"step: {json.dumps(step, ensure_ascii=False)}\n"
        f"role: {json.dumps(role, ensure_ascii=False)}\n"
        f"source: {json.dumps(source, ensure_ascii=False)}\n"
        f"finish: {json.dumps(finish, ensure_ascii=False)}\n"
        f"checks: {json.dumps(dict(checks), ensure_ascii=False)}\n"
        f"response: {_fmt_block_scalar(body)}\n"
    )
    out = responses_dir / filename
    out.write_text(content, encoding="utf-8", newline="\n")
    return out, digest


# --- Canonical artifact JSON writers ---

@dataclass(frozen=True)
class WalkArtifact:
    category: str  # antibodies | operads | rules | patterns/anti | patterns/helpful | skills | antiskills
    name: str
    kind: str  # antibody | operad | rule | antirule | pattern_anti | pattern_helpful | skill | antiskill
    prompt_sha256: str
    prompt_file: str
    fk_basis: str
    step: str
    source: str
    scope: str
    evidence: str
    open_obligations: str
    dual: str | None = None
    filename: str | None = None

    def to_record(self) -> dict[str, str]:
        if self.category in ("antibodies", "operads") and self.dual is None:
            return {
                "prompt_sha256": self.prompt_sha256,
                "prompt_file": self.prompt_file,
                "fk_basis": self.fk_basis,
                "step": self.step,
                "source": self.source,
                "name": self.name,
                "scope": self.scope,
                "evidence": self.evidence,
                "open_obligations": self.open_obligations,
            }
        return {
            "prompt_sha256": self.prompt_sha256,
            "prompt_file": self.prompt_file,
            "fk_basis": self.fk_basis,
            "step": self.step,
            "source": self.source,
            "name": self.name,
            "kind": self.kind,
            "dual": self.dual or "none",
            "scope": self.scope,
            "evidence": self.evidence,
            "open_obligations": self.open_obligations,
        }


def write_artifact_json(bundle_dir: Path, prefix: str, artifact: WalkArtifact) -> Path:
    if artifact.category not in WALK_CATEGORIES:
        raise ValueError(f"Unsupported artifact category: {artifact.category!r}")
    fname = artifact.filename or f"{prefix}_{artifact.kind}_{_slug(artifact.name)}.json"
    target = bundle_dir / artifact.category / fname
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(_json_pretty(artifact.to_record()), encoding="utf-8", newline="\n")
    return target


# --- DDC tape (`ddc.jsonl`), UTS trace (`uts.jsonl`), UNS narrative (`uns.md`) ---

@dataclass(frozen=True)
class DdcStep:
    letter: str
    after: str
    witness: str | None = None
    step: int | None = None
    run_id: str | None = None
    event: str | None = None

    def to_wire_dict(self) -> dict[str, Any]:
        """Exact `DdcTapeStepWire` projection (`letter`, `after`, `witness`)."""
        return {"letter": self.letter, "after": self.after, "witness": self.witness}

    def to_jsonl_dict(self) -> dict[str, Any]:
        row = self.to_wire_dict()
        row["op_name"] = DDC_NAMES[self.letter]
        if self.step is not None:
            row["step"] = self.step
        if self.run_id is not None:
            row["run_id"] = self.run_id
        if self.event is not None:
            row["event"] = self.event
        row["authority_effect"] = "None"
        return row


def write_ddc_tape(path: Path, steps: Sequence[DdcStep]) -> tuple[str, ...]:
    """Validate and write a `ddc.jsonl` tape file grounded in ANA-008-DDC."""
    validated = validate_ddc_tape([s.letter for s in steps])
    normalized_steps = [
        DdcStep(
            letter=norm,
            after=s.after,
            witness=s.witness,
            step=s.step,
            run_id=s.run_id,
            event=s.event,
        )
        for norm, s in zip(validated, steps)
    ]
    lines = [_json_line(s.to_jsonl_dict()) for s in normalized_steps]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(lines), encoding="utf-8", newline="\n")
    return validated


@dataclass(frozen=True)
class UtsEntry:
    run_id: str
    model: str | None
    prompt_text: str
    response_text: str | None
    verdict: str
    reason: str
    step: int | None = None
    basin: str | None = None
    host_check: str | None = None
    failure_modes: tuple[str, ...] = ()
    ddc_letters: tuple[str, ...] = ()
    perception: Mapping[str, Any] | None = None
    sbe: Mapping[str, Any] | None = None
    timestamp: str = field(default_factory=lambda: datetime.now(timezone.utc).isoformat())

    def to_jsonl_dict(self) -> dict[str, Any]:
        fp = sha256_text(f"{self.run_id}:{self.step}:{sha256_text(self.prompt_text)}")[:16]
        return {
            "timestamp": self.timestamp,
            "run_id": self.run_id,
            "step": self.step,
            "basin": self.basin,
            "model": self.model,
            "fingerprint": fp,
            "prompt_length": len(self.prompt_text),
            "response_sha256": sha256_text(_normalize_lf(self.response_text)) if self.response_text is not None else None,
            "perception": dict(self.perception) if self.perception is not None else None,
            "sbe": dict(self.sbe) if self.sbe is not None else None,
            "ddc_tape": list(self.ddc_letters),
            "verdict": {
                "verdict": self.verdict,
                "host_check": self.host_check,
                "reason": self.reason,
                "failure_modes": list(self.failure_modes),
            },
            "authority_effect": "None",
        }


def write_uts_trace(path: Path, entries: Sequence[UtsEntry]) -> int:
    """Write a `uts.jsonl` trace file grounded in ANA-002-MOSCOW universal_trace."""
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = [_json_line(e.to_jsonl_dict()) for e in entries]
    path.write_text("".join(lines), encoding="utf-8", newline="\n")
    return len(lines)


def render_uns_markdown(
    *,
    run_id: str,
    title: str,
    prompt_text: str,
    response_text: str | None,
    ddc_steps: Sequence[DdcStep],
    uts_entries: Sequence[UtsEntry],
    artifacts: Sequence[WalkArtifact],
    model: str | None = None,
    verdict: str = "UNVERIFIED",
    unresolved: Sequence[str] = (),
) -> str:
    """Render a 7-Act UNS Markdown file (`uns.md`) grounded in ANA-002-MOSCOW universal_narrative."""
    tape_str = " · ".join(s.letter for s in ddc_steps) if ddc_steps else "(empty)"
    artifact_rows = "\n".join(
        f"| `{a.name}` | `{a.kind}` | `{a.category}` | `{a.step}` | `{a.prompt_sha256[:12]}...` |"
        for a in artifacts
    ) or "| (none) | - | - | - | - |"
    ddc_rows = "\n".join(
        f"| {i + 1} | `{s.letter}` ({DDC_NAMES.get(s.letter, '?')}) | `{s.after}` | `{s.witness or 'null'}` |"
        for i, s in enumerate(ddc_steps)
    ) or "| - | - | - | - |"
    unresolved_md = "\n".join(f"- {u}" for u in unresolved) or "- None recorded."
    resp_preview = _normalize_lf(response_text) if response_text is not None else "(no response recorded)"
    if len(resp_preview) > 2000:
        resp_preview = resp_preview[:2000] + "\n... [truncated; see full response in responses/]"

    return f"""---
title: {title}
run_id: {run_id}
status: draft
authority_effect: None
substrate: Markdown
schema: uns.v0.7act
---
# UNS — {title}

**Run ID:** `{run_id}` · **Model:** `{model or 'null'}` · **Verdict:** `{verdict}` · **DDC Tape:** `{tape_str}`

> **Honesty note:** Fields marked `null` / `not_computed` were not measured by `omega_engine_nano` in this run. No perception, SBE density matrix, or Lean proof compilation is fabricated.

## Act I: The Catalyst & Perception

### Original Prompt

```text
{_normalize_lf(prompt_text)}
```

### Perceived Prompt & Forge SBE Density Matrix

| Metric | Value |
| --- | --- |
| perception | `null` (not_computed) |
| forge_sbe | `null` (not_computed) |
| prompt_sha256 | `{sha256_text(_normalize_lf(prompt_text))}` |

## Act II: The Retinue Debate

- **Model selected:** `{model or 'null'}`
- **Rounds recorded in `uts.jsonl`:** {len(uts_entries)}

```markdown
{resp_preview}
```

## Act III: The Epistemic Sieve & Verification

- **Sieve Main-SBE:** `null` (not_computed)
- **QUIP SBE:** `null` (not_computed)
- **Recorded round verdicts:** {', '.join(f'`{e.verdict}`' for e in uts_entries) or 'none'}

## Act IV: Margarita Sandbox (Static Analysis)

| Check | Status |
| --- | --- |
| AuthorityEffect | `None` |
| Static sandbox | `not_run` (handled externally when applicable) |
| Lean 4 proofs compiled | `false` (obligation stubs only; not proved yet) |

## Act V: The Final Verdict

- **Verdict:** `{verdict}`
- **Reason:** Recorded from walk bundle export without elevating fixture checks to general proofs.

## Act VI: Extracted Objects & Lean Obligation Manifest

| Name | Kind | Category | Step | Prompt SHA-256 |
| --- | --- | --- | --- | --- |
{artifact_rows}

## Act VII: DDC Tape & Unresolved Obligations

### DDC Tape (`ddc.jsonl`)

| # | Letter | After | Witness |
| --- | --- | --- | --- |
{ddc_rows}

### Unresolved Obligations

{unresolved_md}
"""


def write_uns_markdown(path: Path, **kwargs: Any) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(render_uns_markdown(**kwargs), encoding="utf-8", newline="\n")
    return path


# --- Lean 4 obligation scaffold generator (NO proofs executed, NO sorry/axiom smuggling) ---

def emit_lean_obligations(
    lean_dir: Path,
    *,
    package_name: str,
    artifacts: Sequence[WalkArtifact],
    toolchain: str = "leanprover/lean4:v4.35.0",
) -> tuple[Path, Path, Path]:
    """Emit a Lean 4 core obligation scaffold for operads, antibodies, rules, patterns, skills, antiskills.

    Does NOT invoke `lake build` and does NOT emit `sorry`, `admit`, or custom `axiom` declarations.
    Every object is represented as typed data paired with an explicit unproved `obligation : Prop` slot.
    """
    lean_dir.mkdir(parents=True, exist_ok=True)
    tc_path = lean_dir / "lean-toolchain"
    lake_path = lean_dir / "lakefile.toml"
    obl_path = lean_dir / "Obligations.lean"

    tc_path.write_text(toolchain + "\n", encoding="utf-8", newline="\n")
    lake_content = (
        f'name = "{package_name}"\n'
        'version = "0.1.0"\n'
        'defaultTargets = ["Obligations"]\n\n'
        '[[lean_lib]]\n'
        'name = "Obligations"\n'
        'srcDir = "."\n'
        'roots = ["Obligations"]\n'
    )
    lake_path.write_text(lake_content, encoding="utf-8", newline="\n")

    defs: list[str] = []
    names_list: list[str] = []
    seen: set[str] = set()
    for art in artifacts:
        ident = re.sub(r"[^A-Za-z0-9_]", "_", f"{art.kind}_{art.name}").strip("_")
        if not ident or ident[0].isdigit():
            ident = "obj_" + ident
        if ident in seen:
            idx = 2
            while f"{ident}_{idx}" in seen:
                idx += 1
            ident = f"{ident}_{idx}"
        seen.add(ident)
        names_list.append(ident)
        dual_val = f'some "{_lean_escape(art.dual)}"' if art.dual else "none"
        defs.append(
            f"def {ident} : ObligationRecord where\n"
            f'  name := "{_lean_escape(art.name)}"\n'
            f'  kind := "{_lean_escape(art.kind)}"\n'
            f'  category := "{_lean_escape(art.category)}"\n'
            f'  step := "{_lean_escape(art.step)}"\n'
            f'  promptSha256 := "{_lean_escape(art.prompt_sha256)}"\n'
            f"  dual := {dual_val}\n"
            f'  scope := "{_lean_escape(art.scope)}"\n'
            f'  openObligations := "{_lean_escape(art.open_obligations)}"\n'
            f"  status := ObligationStatus.unproved\n"
        )

    all_list = ", ".join(names_list)
    lean_src = f"""/-
  Auto-generated Lean 4 obligation scaffold for `{package_name}`.
  Toolchain: {toolchain} (Lean 4 core ONLY).
  Status: UNPROVED / UNCOMPILED scaffold.
  No proofs are attempted here; no `sorry`, no `admit`, and no custom `axiom` are emitted.
  AuthorityEffect: None.
-/

namespace {package_name}.Obligations

/-- Epistemic status of a generated formalization obligation. -/
inductive ObligationStatus where
  | unproved
  | statementDrafted
  | verified
  deriving DecidableEq, Repr

/-- Typed metadata record for an extracted operad, antibody, rule, antirule, pattern, skill, or antiskill. -/
structure ObligationRecord where
  name : String
  kind : String
  category : String
  step : String
  promptSha256 : String
  dual : Option String
  scope : String
  openObligations : String
  status : ObligationStatus
  deriving DecidableEq, Repr

/-- Proof target container: supply a concrete `claim : Prop` and `proof : claim` in a future Lean pass. -/
structure ProofTarget where
  record : ObligationRecord
  claim : Prop
  witnessNote : String

{chr(10).join(defs)}

/-- All registered obligation records in this walk bundle. -/
def allObligations : List ObligationRecord := [{all_list}]

/-- Count of registered obligations (pure data fact, not a proof of the claims). -/
def obligationCount : Nat := allObligations.length

end {package_name}.Obligations
"""
    obl_path.write_text(lean_src, encoding="utf-8", newline="\n")
    return tc_path, lake_path, obl_path


# --- End-to-end export from a settled Nano ledger ---

def _ddc_steps_for_call(step_num: int, run_id: str, status: str, host_status: str | None) -> list[DdcStep]:
    """Map one settled Nano call to a valid ANA-008-DDC tape segment (ending in `T`)."""
    if status == "malformed" or host_status == "refused":
        return [
            DdcStep("C", f"call_{step_num}_context_exposed", None, step_num, run_id, "context"),
            DdcStep("R", f"call_{step_num}_residual_projected", None, step_num, run_id, "project"),
            DdcStep(
                "M",
                f"call_{step_num}_refused",
                "REFUSED_INVALID_WITNESS" if host_status == "refused" else "REFUSED_MISSING_RECEIPT",
                step_num,
                run_id,
                "refuse",
            ),
            DdcStep("T", f"call_{step_num}_terminalized", None, step_num, run_id, "terminalize"),
        ]
    if host_status == "checked":
        return [
            DdcStep("C", f"call_{step_num}_context_exposed", None, step_num, run_id, "context"),
            DdcStep("R", f"call_{step_num}_residual_projected", None, step_num, run_id, "project"),
            DdcStep("E", f"call_{step_num}_fixture_checked", f"step_{step_num}_checked", step_num, run_id, "check"),
            DdcStep("I", f"call_{step_num}_integrated", None, step_num, run_id, "integrate"),
            DdcStep("T", f"call_{step_num}_terminalized", None, step_num, run_id, "terminalize"),
        ]
    return [
        DdcStep("C", f"call_{step_num}_context_exposed", None, step_num, run_id, "context"),
        DdcStep("R", f"call_{step_num}_residual_projected", None, step_num, run_id, "project"),
        DdcStep("T", f"call_{step_num}_terminalized_unverified", None, step_num, run_id, "terminalize"),
    ]


def build_bundle_from_ledger(
    ledger: Path,
    out_dir: Path,
    *,
    prefix: str = "nanowalk",
    with_lean: bool = True,
    lean_package: str = "NanoWalkObligations",
) -> dict[str, Any]:
    """Export a settled Nano `ledger.jsonl` into the full canonical walk bundle."""
    from .engine import replay

    calls = replay(ledger)
    ensure_walk_folders(out_dir, with_lean=with_lean)
    run_id = f"{prefix}_{sha256_text(str(ledger.resolve()))[:12]}"

    all_ddc: list[DdcStep] = []
    all_uts: list[UtsEntry] = []
    artifacts: list[WalkArtifact] = []
    first_prompt = ""
    first_response: str | None = None
    last_model: str | None = None
    last_verdict = "not_run"

    for idx, (reservation, settlement) in enumerate(calls, start=1):
        res = settlement or {}
        req = reservation["request"]
        prompt_text = "SYSTEM\n\n" + req["system"] + "\n\nUSER\n\n" + req["prompt"]
        response_text = res.get("response")
        status = str(res.get("status") or "outcome_unknown")
        verif = res.get("verification") or {}
        host_status = verif.get("status") if isinstance(verif, dict) else None
        model = reservation.get("model")
        basin = reservation.get("basin")
        step_label = f"{prefix.upper()}-TR-{reservation['call']:03d}"

        if idx == 1:
            first_prompt = prompt_text
            first_response = response_text
        last_model = model
        last_verdict = status

        p_fname = f"{prefix}_prompt_tr-{reservation['call']:03d}.yaml"
        r_fname = f"{prefix}_response_tr-{reservation['call']:03d}.yaml"
        _, p_sha = write_prompt_yaml(
            out_dir / "prompts",
            p_fname,
            step=step_label,
            sources=[f"{ledger.name}:call_{reservation['call']:03d}"],
            prompt=prompt_text,
        )
        write_response_yaml(
            out_dir / "responses",
            r_fname,
            prompt_sha256=p_sha,
            prompt_file=p_fname,
            step=step_label,
            role=str(basin or "research"),
            source=f"{ledger.name}:call_{reservation['call']:03d}",
            finish="stop" if status == "answered" else status,
            checks={"round_status": status, "host_status": host_status, "verification": verif},
            response=response_text if response_text is not None else "",
        )

        # Build per-call DDC tape validated independently
        call_ddc = _ddc_steps_for_call(reservation["call"], run_id, status, host_status)
        validate_ddc_tape([s.letter for s in call_ddc])
        # Write per-call tape under `ddc_tapes/`? Keep one combined archival-wrapped tape at root `ddc.jsonl`.
        all_ddc.extend(call_ddc)

        all_uts.append(
            UtsEntry(
                run_id=run_id,
                model=model,
                prompt_text=prompt_text,
                response_text=response_text,
                verdict=status,
                reason=str((res.get("proposal") or {}).get("statement") or status),
                step=reservation["call"],
                basin=basin,
                host_check=host_status,
                failure_modes=("malformed_response",) if status == "malformed" else (),
                ddc_letters=tuple(s.letter for s in call_ddc),
            )
        )

        # Emit an antibody/operad stub only if the proposal actually declared one in `basin`
        proposal = res.get("proposal") or {}
        if isinstance(proposal, dict) and proposal.get("statement"):
            if basin == "antibody":
                art = WalkArtifact(
                    category="antibodies",
                    name=f"AB-{reservation['call']:03d}",
                    kind="antibody",
                    prompt_sha256=p_sha,
                    prompt_file=p_fname,
                    fk_basis="extracted from settled Nano ledger proposal",
                    step=step_label,
                    source=f"{ledger.name}:call_{reservation['call']:03d}",
                    scope=str(proposal.get("statement")),
                    evidence=str(proposal.get("evidence") or "no evidence text recorded"),
                    open_obligations="Candidate only; verify counterexample and human review before admission.",
                )
                write_artifact_json(out_dir, prefix, art)
                artifacts.append(art)
            elif basin == "operad":
                art = WalkArtifact(
                    category="operads",
                    name=f"OP-{reservation['call']:03d}",
                    kind="operad",
                    prompt_sha256=p_sha,
                    prompt_file=p_fname,
                    fk_basis="extracted from settled Nano ledger proposal",
                    step=step_label,
                    source=f"{ledger.name}:call_{reservation['call']:03d}",
                    scope=str(proposal.get("statement")),
                    evidence=str(proposal.get("evidence") or "no evidence text recorded"),
                    open_obligations="Candidate only; formalize in Lean 4 before promoting.",
                )
                write_artifact_json(out_dir, prefix, art)
                artifacts.append(art)

    # Archival-wrapped root `ddc.jsonl` preserves each call's `T` marker outside single-tape execution
    (out_dir / "ddc.jsonl").write_text(
        "".join(_json_line(s.to_jsonl_dict()) for s in all_ddc),
        encoding="utf-8",
        newline="\n",
    )
    write_uts_trace(out_dir / "uts.jsonl", all_uts)
    write_uns_markdown(
        out_dir / "uns.md",
        run_id=run_id,
        title=f"{prefix} walk bundle",
        prompt_text=first_prompt or "(empty ledger)",
        response_text=first_response,
        ddc_steps=all_ddc,
        uts_entries=all_uts,
        artifacts=artifacts,
        model=last_model,
        verdict=last_verdict,
        unresolved=["Lean 4 obligations are unproved scaffolds only.", "Perception and SBE matrices were not computed."],
    )
    if with_lean:
        emit_lean_obligations(out_dir / "lean4", package_name=lean_package, artifacts=artifacts)

    summary = {
        "authority_effect": "None",
        "run_id": run_id,
        "prefix": prefix,
        "calls": len(calls),
        "artifacts": len(artifacts),
        "ddc_steps": len(all_ddc),
        "uts_entries": len(all_uts),
        "lean_scaffold": with_lean,
    }
    (out_dir / "walk_catalog_summary.json").write_text(_json_pretty(summary), encoding="utf-8", newline="\n")
    return summary


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build canonical walk folders, Lean obligations, ddc.jsonl, uts.jsonl, and uns.md.")
    parser.add_argument("--ledger", type=Path, required=True, help="Path to settled Nano ledger.jsonl")
    parser.add_argument("--out", type=Path, required=True, help="Output bundle directory")
    parser.add_argument("--prefix", default="nanowalk", help="Filename prefix for emitted artifacts")
    parser.add_argument("--no-lean", action="store_true", help="Skip generating lean4/ obligation scaffold")
    parser.add_argument("--lean-package", default="NanoWalkObligations", help="Lean package/namespace name")
    args = parser.parse_args(argv)
    summary = build_bundle_from_ledger(
        args.ledger,
        args.out,
        prefix=args.prefix,
        with_lean=not args.no_lean,
        lean_package=args.lean_package,
    )
    print(json.dumps(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
