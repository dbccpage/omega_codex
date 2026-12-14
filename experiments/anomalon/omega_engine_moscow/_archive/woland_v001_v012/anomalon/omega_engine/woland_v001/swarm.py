"""v001 stage list. Dry-run calls the woland_v001 binary and opens no socket."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
from pathlib import Path

from anomalon.omega_engine.woland.providers import Router, UrllibTransport, load_dotenv, redact

PACKAGE_ROOT = Path(__file__).resolve().parent
REPO_ROOT = PACKAGE_ROOT.parents[7]
MAX_ROUNDS = 3
TIER_BY_SEAT = {
    "Construct": "tier_strong_free",
    "Discriminate": "tier_other_family",
    "Check": "tier_other_family",
    "Critique": "tier_other_family",
    "Integrate": "tier_strong_free",
}


class RustError(Exception):
    pass


class CannedSource:
    def __init__(self, canned: dict, script: dict | None = None) -> None:
        self.canned = canned
        self.script = {seat: list(items) for seat, items in (script or {}).items()}
        self.prompts: list[tuple[str, str]] = []

    def take(self, seat: str, prompt: str):
        self.prompts.append((seat, prompt))
        queued = self.script.get(seat)
        if queued:
            return queued.pop(0)
        if seat in self.canned:
            return self.canned[seat]
        return self.canned[seat.lower()]


def default_binary(repo_root: Path = REPO_ROOT) -> Path:
    name = "woland_v001.exe" if os.name == "nt" else "woland_v001"
    return repo_root / "src" / "rust" / "omega_engine" / "woland_v001" / "target" / "debug" / name


def repo_env(repo_root: Path = REPO_ROOT) -> dict[str, str]:
    local = load_dotenv(repo_root / ".env")
    if local:
        return local
    try:
        common = subprocess.check_output(
            ["git", "rev-parse", "--git-common-dir"],
            cwd=repo_root,
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        return {}
    common_path = Path(common)
    if not common_path.is_absolute():
        common_path = (repo_root / common_path).resolve()
    return load_dotenv(common_path.parent / ".env")


def call_rust(binary: Path, cmd: str, body) -> dict:
    payload = json.dumps({"cmd": cmd, "body": body}, ensure_ascii=False)
    proc = subprocess.run(
        [str(binary)],
        input=payload.encode("utf-8"),
        capture_output=True,
        check=False,
    )
    stdout = proc.stdout.decode("utf-8", "replace").strip()
    if not stdout:
        stderr = proc.stderr.decode("utf-8", "replace")
        raise RustError(stderr or "woland_v001 wrote no stdout")
    data = json.loads(stdout)
    if proc.returncode != 0 or not data.get("ok", False):
        raise RustError(str(data.get("error", "rust refused")))
    return data


def parse_model_json(text):
    if isinstance(text, dict):
        return text
    raw = str(text).strip()
    if raw.startswith("```"):
        raw = raw.strip("`")
        if raw.lower().startswith("json"):
            raw = raw[4:].strip()
    start = raw.find("{")
    end = raw.rfind("}")
    if start < 0 or end < start:
        raise ValueError("response is not a JSON object")
    parsed = json.loads(raw[start : end + 1])
    if not isinstance(parsed, dict):
        raise ValueError("response is not a JSON object")
    return parsed


def load_canned(path: Path | None = None) -> dict:
    fixture = path or (PACKAGE_ROOT / "fixtures" / "canned_responses.json")
    return json.loads(fixture.read_text(encoding="utf-8"))


def load_panel(path: Path | None = None) -> list:
    fixture = path or (PACKAGE_ROOT / "fixtures" / "clean_panel.jsonl")
    rows = []
    for line in fixture.read_text(encoding="utf-8").splitlines():
        if line.strip():
            rows.append(json.loads(line))
    return rows


def _git_rev(repo_root: Path) -> str:
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"],
            cwd=repo_root,
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        return ""


def _read_prompt(path: Path) -> tuple[bytes | None, str | None]:
    try:
        data = path.read_bytes()
    except OSError as exc:
        return None, f"unreadable prompt: {exc.__class__.__name__}"
    if not data:
        return data, "empty prompt"
    return data, None


def _template(seat: str) -> str:
    return (PACKAGE_ROOT / "templates" / f"prompt_{seat.lower()}.md").read_text(encoding="utf-8")


def _with_error(parts: list[str], schema_error: str | None) -> str:
    if schema_error:
        parts.extend(["", "Previous response failed validation:", schema_error])
    parts.extend(["", "Return one JSON object and no other text."])
    return "\n".join(parts)


def _task_prompt(seat: str, task: str, schema_error: str | None) -> str:
    parts = [_template(seat).rstrip(), "", "Task bytes:", task]
    return _with_error(parts, schema_error)


def _sealed_prompt(seat: str, inputs: dict, schema_error: str | None) -> str:
    parts = [
        _template(seat).rstrip(),
        "",
        "Sealed inputs:",
        json.dumps(inputs, ensure_ascii=False, sort_keys=True),
    ]
    return _with_error(parts, schema_error)


def _trace(stage_sequence, input_colours, output_colour, trace_id, check_passed):
    return {
        "stage_sequence": list(stage_sequence),
        "input_colours": list(input_colours),
        "output_colour": output_colour,
        "arity": len(input_colours),
        "trace_id": trace_id,
        "check_passed": check_passed,
    }


def _excerpt(response: dict, secrets: list[str]) -> str:
    text = (
        response.get("candidate_text")
        or response.get("counterexample_or_observation")
        or response.get("revised_text")
        or response.get("trace_id")
        or ""
    )
    return redact(str(text), secrets)[:400]


def _antibody(response: dict, trigger: dict, benign: dict, secrets: list[str]) -> dict:
    return {
        "trigger": trigger,
        "failing_witness": {"trace_id": response["trace_id"], "excerpt": _excerpt(response, secrets)},
        "benign_control": benign,
        "status": "CANDIDATE",
        "drop_reason": None,
    }


def fence_antibodies(responses: list[dict], panel: list, secrets: list[str]) -> list[dict]:
    benign = panel[0] if panel else {"note": "benign"}
    rows = []
    for response in responses:
        if response.get("projection_only") is True:
            rows.append(
                _antibody(
                    response,
                    {"kind": "regex", "pattern": '"projection_only":true'},
                    benign,
                    secrets,
                )
            )
        if response.get("moment_only") is True:
            rows.append(
                _antibody(
                    response,
                    {"kind": "regex", "pattern": '"moment_only":true'},
                    benign,
                    secrets,
                )
            )
        welch = response.get("welch_k")
        if welch in ("k1", "k2"):
            rows.append(
                _antibody(
                    response,
                    {"kind": "field_equals", "field": "welch_k", "value": welch},
                    benign,
                    secrets,
                )
            )
    return rows


def _write_jsonl(path: Path, rows: list) -> None:
    text = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows)
    path.write_text(text, encoding="utf-8", newline="\n")


def _finish(
    binary: Path,
    out_dir: Path,
    *,
    status: str,
    command: str,
    git_rev: str,
    input_sha256: str,
    models_requested: list[str],
    models_returned: list[str],
    calls: int,
    transcripts: list[dict],
    events: list[dict],
    traces: list[dict],
    antibodies: list[dict],
    panel: list,
    final_text: str,
    secrets: list[str],
) -> dict:
    redacted = []
    for row in transcripts:
        copied = dict(row)
        for key in ("prompt", "response", "error"):
            if isinstance(copied.get(key), str):
                copied[key] = redact(copied[key], secrets)
        redacted.append(copied)
    transcript_canon = call_rust(binary, "canon", redacted)
    events.append({"stage": "CANON", "target": "transcript", "sha256": transcript_canon["sha256"]})
    mined = call_rust(binary, "mine-operads", {"traces": traces})
    operads = mined["operads"]
    events.append({"stage": "MINE", "stop": "files written", "operads": len(operads)})
    screened = call_rust(binary, "screen", {"antibodies": antibodies, "clean_panel": panel})
    rows = screened["antibodies"]
    kept = sum(1 for row in rows if row.get("drop_reason") is None)
    dropped = sum(1 for row in rows if row.get("drop_reason") is not None)
    events.append({"stage": "SEAL", "stop": status, "antibodies_kept": kept, "antibodies_dropped": dropped})
    receipt_body = {
        "status": status,
        "command": command,
        "git_rev": git_rev,
        "input_sha256": input_sha256,
        "models": {"requested": models_requested, "returned": models_returned},
        "calls": calls,
        "cost_usd": 0,
        "operads_found": len(operads),
        "antibodies_kept": kept,
        "antibodies_dropped": dropped,
        "authority_effect": "None",
        "authorized_by": None,
    }
    preimage = call_rust(binary, "canon", receipt_body)
    sealed = call_rust(binary, "receipt", receipt_body)
    if sealed["sha256"] != preimage["sha256"]:
        raise RustError("receipt digest did not match canon")
    events.append({"stage": "RECEIPT", "sha256": sealed["sha256"]})
    out_dir.mkdir(parents=True, exist_ok=True)
    _write_jsonl(out_dir / "transcript.jsonl", redacted)
    _write_jsonl(out_dir / "stage_trace.jsonl", events)
    _write_jsonl(out_dir / "operads.jsonl", operads)
    _write_jsonl(out_dir / "antibodies.jsonl", rows)
    (out_dir / "final_answer.md").write_text(final_text.rstrip() + "\n", encoding="utf-8", newline="\n")
    (out_dir / "receipt.json").write_text(
        json.dumps(sealed["receipt"], indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return sealed["receipt"]


def run(
    prompt: Path,
    out: Path,
    *,
    dry_run: bool = False,
    command: str,
    cost_ceiling: int = 0,
    propose_antibody: bool = False,
    binary: Path | None = None,
    source: CannedSource | None = None,
    router: Router | None = None,
    repo_root: Path = REPO_ROOT,
) -> dict:
    """Run INTAKE through SEAL. Returns the receipt object."""

    if propose_antibody and dry_run:
        raise ValueError("dry-run leaves the antibody proposer off")
    binary = binary or default_binary(repo_root)
    if not binary.is_file():
        raise FileNotFoundError(f"woland_v001 binary is missing: {binary}")
    panel = load_panel()
    canned = load_canned()
    source = source or CannedSource(canned)
    secrets: list[str] = []
    if router is None and not dry_run:
        env = repo_env(repo_root)
        secrets = [value for name, value in env.items() if value and name.endswith("_API_KEY")]
        router = Router(env, UrllibTransport())
    elif router is not None:
        secrets = list(router.secrets)

    transcripts: list[dict] = []
    events: list[dict] = []
    traces: list[dict] = []
    responses: list[dict] = []
    requested: list[str] = []
    returned: list[str] = []
    writer_ids: set[str] = set()
    calls = 0
    git_rev = _git_rev(repo_root)

    bad_ceiling = isinstance(cost_ceiling, bool) or not isinstance(cost_ceiling, int) or cost_ceiling != 0
    data, intake_error = _read_prompt(prompt)
    if bad_ceiling:
        intake_error = "cost ceiling is not integer 0"
    if intake_error:
        events.append({"stage": "INTAKE", "round": 0, "stop": intake_error})
        digest = hashlib.sha256(data).hexdigest() if data is not None else ""
        return _finish(
            binary,
            out,
            status="refused",
            command=command,
            git_rev=git_rev,
            input_sha256=digest,
            models_requested=[],
            models_returned=[],
            calls=0,
            transcripts=[],
            events=events,
            traces=[],
            antibodies=[],
            panel=panel,
            final_text="INTAKE stopped before a model call. No Integrate text was stored.\n",
            secrets=secrets,
        )

    if data is None:
        raise RuntimeError("intake continued without prompt bytes")
    task = data.decode("utf-8")
    input_sha256 = hashlib.sha256(data).hexdigest()
    events.append(
        {
            "stage": "INTAKE",
            "round": 0,
            "stop": "continue",
            "bytes": len(data),
            "input_sha256": input_sha256,
            "git_rev": git_rev,
        }
    )

    rounds_used = 0
    propose_ok = False
    integrate_text = ""
    prior_digest = None

    def note_route(result) -> None:
        nonlocal calls
        calls += result.http_calls
        for attempt in result.attempts:
            if attempt.requested:
                requested.append(attempt.requested)
            if attempt.returned:
                returned.append(attempt.returned)

    def obtain(seat: str, prompt_for, exclude: set[str], round_index: int):
        schema_error = None
        for _attempt in (1, 2):
            prompt_text = prompt_for(schema_error)
            requested_id = "canned" if dry_run else None
            returned_id = "canned" if dry_run else None
            if dry_run:
                payload = source.take(seat, prompt_text)
                response_text = payload if isinstance(payload, str) else json.dumps(payload)
            else:
                if router is None:
                    raise RuntimeError("live run has no router")
                result = router.call(TIER_BY_SEAT[seat], prompt_text, exclude)
                note_route(result)
                requested_id = result.requested
                returned_id = result.returned
                if result.refused or not result.text:
                    transcripts.append(
                        {
                            "seat": seat,
                            "round": round_index,
                            "requested": requested_id,
                            "returned": returned_id,
                            "prompt": prompt_text,
                            "response": None,
                            "error": result.reason,
                        }
                    )
                    return None
                payload = result.text
                response_text = result.text
                if result.returned:
                    writer_ids.add(result.returned)
            try:
                parsed = parse_model_json(payload)
                call_rust(binary, "validate", parsed)
            except (RustError, ValueError, json.JSONDecodeError) as exc:
                schema_error = str(exc)
                transcripts.append(
                    {
                        "seat": seat,
                        "round": round_index,
                        "requested": requested_id,
                        "returned": returned_id,
                        "prompt": prompt_text,
                        "response": response_text if isinstance(response_text, str) else None,
                        "error": schema_error,
                    }
                )
                continue
            transcripts.append(
                {
                    "seat": seat,
                    "round": round_index,
                    "requested": requested_id,
                    "returned": returned_id,
                    "prompt": prompt_text,
                    "response": response_text if isinstance(response_text, str) else json.dumps(parsed),
                    "error": None,
                }
            )
            return parsed
        return None

    while rounds_used < MAX_ROUNDS:
        round_index = rounds_used + 1
        construct = obtain(
            "Construct",
            lambda err: _task_prompt("Construct", task, err),
            set(),
            round_index,
        )
        discriminate = obtain(
            "Discriminate",
            lambda err: _task_prompt("Discriminate", task, err),
            set(writer_ids),
            round_index,
        )
        rounds_used += 1
        if construct is None or discriminate is None:
            events.append(
                {
                    "stage": "PROPOSE",
                    "round": round_index,
                    "stop": "missing valid response",
                }
            )
            break
        propose_ok = True
        responses.extend([construct, discriminate])
        traces.append(
            _trace(["PROPOSE"], ["Prompt"], construct["colour"], construct["trace_id"], None)
        )
        traces.append(
            _trace(["PROPOSE"], ["Prompt"], discriminate["colour"], discriminate["trace_id"], None)
        )
        proposal = {"construct": construct, "discriminate": discriminate}
        sealed = call_rust(binary, "canon", proposal)
        events.append(
            {
                "stage": "PROPOSE",
                "round": round_index,
                "stop": "both seats valid",
                "sha256": sealed["sha256"],
            }
        )
        check_inputs = {
            "sealed_proposal": sealed["canonical"],
            "intake_sha256": input_sha256,
        }
        check = obtain(
            "Check",
            lambda err, inputs=check_inputs: _sealed_prompt("Check", inputs, err),
            set(writer_ids),
            round_index,
        )
        if check is None:
            events.append({"stage": "CHECK", "round": round_index, "stop": "missing valid response"})
            break
        traces.append(
            _trace(
                ["PROPOSE", "CHECK"],
                [construct["colour"], discriminate["colour"]],
                check["colour"],
                check["trace_id"],
                check["passed"],
            )
        )
        events.append(
            {
                "stage": "CHECK",
                "round": round_index,
                "stop": "validated",
                "passed": check["passed"],
            }
        )
        critique_inputs = {"bound_trace_id": sealed["sha256"], "check_record": check}
        critique = obtain(
            "Critique",
            lambda err, inputs=critique_inputs: _sealed_prompt("Critique", inputs, err),
            set(writer_ids),
            round_index,
        )
        if critique is None:
            events.append({"stage": "CRITIQUE", "round": round_index, "stop": "missing valid response"})
            break
        traces.append(
            _trace(
                ["CHECK", "CRITIQUE"],
                [check["colour"]],
                critique["colour"],
                critique["trace_id"],
                None,
            )
        )
        events.append(
            {
                "stage": "CRITIQUE",
                "round": round_index,
                "stop": "validated",
                "bound_trace_id": critique["bound_trace_id"],
            }
        )
        integrate_inputs = {
            "sealed_candidate": sealed["canonical"],
            "check_record": check,
            "critique_record": critique,
            "intake_sha256": input_sha256,
            "candidate_sha256": sealed["sha256"],
            "round_index": round_index,
        }
        integrate = obtain(
            "Integrate",
            lambda err, inputs=integrate_inputs: _sealed_prompt("Integrate", inputs, err),
            set(),
            round_index,
        )
        if integrate is None:
            events.append({"stage": "INTEGRATE", "round": round_index, "stop": "missing valid response"})
            break
        responses.append(integrate)
        integrate_text = str(integrate["revised_text"])
        traces.append(
            _trace(
                ["CRITIQUE", "INTEGRATE"],
                [critique["colour"]],
                integrate["colour"],
                integrate["trace_id"],
                None,
            )
        )
        decision = integrate["decision"]
        stop = "decision stop"
        if decision == "continue" and rounds_used >= MAX_ROUNDS:
            stop = "continue stored; host stop"
        elif decision == "continue" and integrate.get("reused_witness_digest") == sealed["sha256"]:
            stop = "reuse by digest; no further round"
        elif decision == "continue" and prior_digest == sealed["sha256"]:
            stop = "candidate bytes unchanged; host stop"
        events.append({"stage": "INTEGRATE", "round": round_index, "stop": stop, "decision": decision})
        if decision == "continue" and stop == "decision stop" and rounds_used < MAX_ROUNDS:
            prior_digest = sealed["sha256"]
            continue
        break

    status = "sealed" if propose_ok else "incomplete"
    antibodies = fence_antibodies(responses, panel, secrets)
    if propose_antibody and router is not None and responses:
        ask = (
            'Return one JSON object with a string field pattern. '
            "The pattern is a regex for one fence failure. No other text."
        )
        proposed = router.call("tier_other_family", ask, set(writer_ids))
        note_route(proposed)
        pattern = None
        if proposed.text:
            try:
                parsed = parse_model_json(proposed.text)
            except (ValueError, json.JSONDecodeError):
                parsed = {}
            if isinstance(parsed, dict) and isinstance(parsed.get("pattern"), str):
                pattern = parsed["pattern"]
        transcripts.append(
            {
                "seat": "antibody-proposer",
                "round": rounds_used,
                "requested": proposed.requested,
                "returned": proposed.returned,
                "prompt": ask,
                "response": proposed.text,
                "error": proposed.reason,
            }
        )
        if pattern and not any(ch in pattern for ch in "()[]{}|"):
            benign = panel[0] if panel else {"note": "benign"}
            antibodies.append(
                _antibody(responses[0], {"kind": "regex", "pattern": pattern}, benign, secrets)
            )
    if not integrate_text:
        integrate_text = "The run stopped before Integrate stored revised text.\n"
    return _finish(
        binary,
        out,
        status=status,
        command=command,
        git_rev=git_rev,
        input_sha256=input_sha256,
        models_requested=requested,
        models_returned=returned,
        calls=0 if dry_run else calls,
        transcripts=transcripts,
        events=events,
        traces=traces,
        antibodies=antibodies,
        panel=panel,
        final_text=integrate_text,
        secrets=secrets,
    )
