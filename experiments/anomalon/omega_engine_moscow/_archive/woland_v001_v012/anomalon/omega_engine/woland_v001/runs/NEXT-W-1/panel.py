"""Call the MODELS.md panel for NEXT-W-1 and mine the valid traces.

Reads the repo .env without printing values. Writes only under this directory.
"""

from __future__ import annotations

import json
import ssl
import subprocess
import sys
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROMPT = (HERE / "prompt.md").read_text(encoding="utf-8")
ENV_PATH = Path(r"C:\Users\a343o\source\repos\omega_codex_1\.env")
BINARY = (
    HERE.parents[9]
    / "src"
    / "rust"
    / "omega_engine"
    / "woland_v001"
    / "target"
    / "debug"
    / "woland_v001.exe"
)
CTX = ssl.create_default_context()
PANEL_COLOURS = {"Claim", "Counterexample", "Audit", "Proof", "Code"}
MISSING_WITNESS = {"hroot", "hray", "hclique", "none"}
WELCH = {"unset", "k1", "k2", "other"}
REPLY_KEYS = {
    "seat",
    "colour",
    "trace_id",
    "supports_full_tile_cover",
    "corner_box_excluded",
    "missing_witness",
    "claim_text",
    "breaks_d4",
    "breaks_d5",
    "projection_only",
    "moment_only",
    "welch_k",
}
RECORDED = HERE / "as-recorded"

MODELS = [
    ("openrouter", "meta/muse-ember-1.1:free", "Discriminate"),
    ("openrouter", "particle-ai/particle-1:free", "Discriminate"),
    ("openrouter", "recursive/flint-v1.1:free", "Discriminate"),
    ("openrouter", "nvidia/nemotron-3.5-super-vl:free", "Discriminate"),
    ("openrouter", "nvidia/nemotron-3-ultra-550b-a55b:free", "Construct"),
    ("nvidia", "nvidia/nemotron-3.5-super-vl:free", "Discriminate"),
    ("nvidia", "nvidia/nemotron-3-ultra-550b-a55b:free", "Construct"),
    ("nvidia", "z-ai/glm-5.3-flash", "Discriminate"),
    ("cohere", "command-a-plus-05-2026", "Construct"),
    ("cohere", "command-a-reasoning-08-2025", "Construct"),
    ("cohere", "north-mini-code-1.0", "Discriminate"),
    ("gemini", "gemini-3.8-flash", "Discriminate"),
    ("gemini", "gemini-4-hydrogen", "Construct"),
    ("groq", "qwen/qwen3.8-27b", "Discriminate"),
    ("groq", "openai/gpt-oss-120b", "Construct"),
]


def load_env(path: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    if not path.is_file():
        return out
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, value = line.split("=", 1)
        out[key.strip()] = value.strip().strip('"').strip("'")
    return out


def redact(text: str, secrets: list[str]) -> str:
    for secret in secrets:
        if secret and len(secret) >= 8:
            text = text.replace(secret, "[REDACTED]")
    return text


def post(url: str, headers: dict[str, str], payload: dict, timeout: int = 75) -> tuple[int, str]:
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(url, data=data, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=CTX) as resp:
            return resp.status, resp.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as exc:
        body = exc.read().decode("utf-8", "replace")
        return exc.code, body


def openrouter_free(env: dict[str, str]) -> dict[str, bool]:
    key = env.get("OPENROUTER_API_KEY", "")
    if not key:
        return {}
    req = urllib.request.Request(
        "https://openrouter.ai/api/v1/models",
        headers={"Authorization": f"Bearer {key}"},
    )
    with urllib.request.urlopen(req, timeout=40, context=CTX) as resp:
        payload = json.loads(resp.read().decode("utf-8", "replace"))
    allowed: dict[str, bool] = {}
    for row in payload.get("data", []):
        mid = row.get("id", "")
        pricing = row.get("pricing") or {}
        prompt = pricing.get("prompt")
        completion = pricing.get("completion")
        allowed[mid] = (
            str(mid).endswith(":free")
            and prompt == "0"
            and completion == "0"
        )
    return allowed


def extract_text(provider: str, body: str) -> str:
    try:
        data = json.loads(body)
    except json.JSONDecodeError:
        return body[:4000]
    if provider == "gemini":
        parts = (
            data.get("candidates", [{}])[0]
            .get("content", {})
            .get("parts", [])
        )
        return "".join(part.get("text", "") for part in parts)
    if provider == "cohere":
        message = data.get("message") or {}
        content = message.get("content")
        if isinstance(content, list):
            return "".join(item.get("text", "") for item in content if isinstance(item, dict))
        if isinstance(content, str):
            return content
        return data.get("text") or body[:4000]
    choices = data.get("choices") or []
    if choices:
        message = choices[0].get("message") or {}
        return message.get("content") or ""
    return body[:4000]


def expected_trace_id(provider: str, model: str) -> str:
    return f"tr-{provider}-{model.replace('/', '-')[:48]}"


def validate_reply(parsed: object, expected_seat: str, expected_trace: str) -> list[str]:
    """Require the prompt's exact keys and types.

    `breaks_d4`, `breaks_d5`, and `claim_text` must be non-empty strings.
    The prompt says the break fields say where a dimension-6 argument stops.
    Booleans and empty strings do not. `Receipt` and `Prompt` are not panel colours.
    `trace_id` must already be the assigned string. A number is not coerced.
    """
    if type(parsed) is not dict:
        return ["response is not an object"]
    errors: list[str] = []
    for key in sorted(REPLY_KEYS - set(parsed)):
        errors.append(f"missing {key}")
    for key in sorted(set(parsed) - REPLY_KEYS):
        errors.append(f"unexpected {key}")

    def need_str(key: str, *, nonempty: bool = False, allowed: set[str] | None = None, exact: str | None = None) -> None:
        if key not in parsed:
            return
        value = parsed[key]
        if type(value) is not str:
            errors.append(f"{key} is not a string")
            return
        if nonempty and value == "":
            errors.append(f"{key} is empty")
        if allowed is not None and value not in allowed:
            errors.append(f"{key} is not in the closed set")
        if exact is not None and value != exact:
            errors.append(f"{key} is not the assigned value")

    def need_bool(key: str) -> None:
        if key not in parsed:
            return
        if type(parsed[key]) is not bool:
            errors.append(f"{key} is not a boolean")

    need_str("seat", exact=expected_seat)
    need_str("colour", allowed=PANEL_COLOURS)
    need_str("trace_id", exact=expected_trace)
    need_bool("supports_full_tile_cover")
    need_bool("corner_box_excluded")
    need_str("missing_witness", allowed=MISSING_WITNESS)
    need_str("claim_text", nonempty=True)
    need_str("breaks_d4", nonempty=True)
    need_str("breaks_d5", nonempty=True)
    need_bool("projection_only")
    need_bool("moment_only")
    need_str("welch_k", allowed=WELCH)
    return errors


def annotate_validation(rows: list[dict]) -> list[dict]:
    kept: list[dict] = []
    for row in rows:
        if row.get("status") != "ok":
            continue
        errors = validate_reply(
            row.get("parsed"),
            str(row.get("seat") or ""),
            expected_trace_id(str(row.get("provider") or ""), str(row.get("model") or "")),
        )
        row["validation_errors"] = errors
        if not errors:
            kept.append(row)
    return kept


def recover_timeout_identities(rows: list[dict]) -> str:
    """Record unrecovered requests without inventing a row-to-request pairing.

    The stored handler did not keep the future. Those rows were written in
    completion order. MODELS lists submission order. The two orders do not
    determine which blank row belongs to which request. A blank keeps
    provider ``unknown`` and gains ``identity_candidates`` for the whole
    unrecovered set. An exact provider, model, and seat are written only when
    one unrecovered request remains.
    """
    seen = {(row.get("provider"), row.get("model")) for row in rows if row.get("model")}
    missing = [(provider, model, seat) for provider, model, seat in MODELS if (provider, model) not in seen]
    blanks = [
        row
        for row in rows
        if row.get("status") == "error"
        and row.get("provider") == "unknown"
        and row.get("model") == ""
        and "identity_candidates" not in row
    ]
    if not blanks:
        return ""
    if len(blanks) != len(missing):
        return (
            f"timeout identity recovery refused: {len(blanks)} unknown errors, "
            f"{len(missing)} unrecovered calls"
        )
    candidates = [
        {"provider": provider, "model": model, "seat": seat}
        for provider, model, seat in missing
    ]
    names = ", ".join(f"{provider}/{model}" for provider, model, _seat in missing)
    if len(missing) == 1:
        provider, model, seat = missing[0]
        sentence = (
            f"The handler that stored this row did not keep the future identity. "
            f"One unrecovered request remained, so this row is {provider}/{model}."
        )
        for row in blanks:
            row["provider"] = provider
            row["model"] = model
            row["seat"] = seat
            row["identity_source"] = "sole_unmatched_request"
            _append_note(row, sentence)
        return ""
    sentence = (
        "The handler that stored this row did not keep the future identity. "
        "Completion order and submission order do not determine which unrecovered "
        f"request belongs to this row. identity_candidates lists {names}."
    )
    for row in blanks:
        row["identity_candidates"] = candidates
        row["identity_source"] = "ambiguous"
        _append_note(row, sentence)
    return ""


def _append_note(row: dict, sentence: str) -> None:
    prior = (row.get("note") or "").rstrip()
    if prior and prior[-1] not in ".!?":
        prior += "."
    row["note"] = f"{prior} {sentence}".strip()


def proposal_trace(row: dict) -> dict:
    return {
        "stage_sequence": ["PROPOSE"],
        "input_colours": ["Prompt"],
        "output_colour": row["parsed"]["colour"],
        "arity": 1,
        "trace_id": row["parsed"]["trace_id"],
        "check_passed": None,
    }


def host_trace(kept: list[dict]) -> dict:
    colours = [row["parsed"]["colour"] for row in kept]
    passed = all(
        row["parsed"]["supports_full_tile_cover"] is False
        and row["parsed"]["corner_box_excluded"] is True
        for row in kept
    )
    return {
        "stage_sequence": ["PROPOSE", "CHECK"],
        "input_colours": sorted(colours),
        "output_colour": "Audit",
        "arity": len(kept),
        "trace_id": "tr-host-check",
        "check_passed": passed,
    }


def build_traces(kept: list[dict]) -> list[dict]:
    traces = [proposal_trace(row) for row in kept]
    if kept:
        traces.append(host_trace(kept))
    return traces


def run_miner(traces: list, binary: Path | None = None, runner=None) -> tuple[int, str, str]:
    """Return exit code, stdout, and a note. Write nothing."""
    binary = BINARY if binary is None else binary
    if not binary.is_file():
        return 2, "", f"BINARY_MISSING {binary}"
    if runner is None:
        envelope = json.dumps({"cmd": "mine-operads", "body": {"traces": traces}})
        proc = subprocess.run(
            [str(binary)],
            input=envelope,
            text=True,
            capture_output=True,
            check=False,
        )
        code, stdout, stderr = proc.returncode, proc.stdout, proc.stderr
    else:
        code, stdout, stderr = runner(binary, traces)
    if code != 0:
        return code or 1, "", (stderr or "")[-400:]
    try:
        payload = json.loads(stdout)
    except json.JSONDecodeError:
        return 3, "", "miner stdout is not JSON"
    if payload.get("ok") is not True or not isinstance(payload.get("operads"), list):
        return 4, "", "miner JSON needs ok true and an operads array"
    return 0, stdout, ""


def publish(dest: Path, rows: list, traces: list, operads_text: str) -> None:
    dest.mkdir(parents=True, exist_ok=True)
    panel_text = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows)
    traces_text = json.dumps({"traces": traces}, indent=2) + "\n"
    if operads_text and not operads_text.endswith("\n"):
        operads_text += "\n"
    panel_tmp = dest / "panel.jsonl.tmp"
    traces_tmp = dest / "traces.json.tmp"
    operads_tmp = dest / "operads.json.tmp"
    panel_tmp.write_text(panel_text, encoding="utf-8", newline="\n")
    traces_tmp.write_text(traces_text, encoding="utf-8", newline="\n")
    operads_tmp.write_text(operads_text, encoding="utf-8", newline="\n")
    panel_tmp.replace(dest / "panel.jsonl")
    traces_tmp.replace(dest / "traces.json")
    operads_tmp.replace(dest / "operads.json")


def commit_run(rows: list[dict], dest: Path, binary: Path | None = None, runner=None) -> int:
    kept = annotate_validation(rows)
    traces = build_traces(kept)
    code, stdout, note = run_miner(traces, binary, runner)
    if code != 0:
        print(note or f"MINE_EXIT={code}")
        return code
    publish(dest, rows, traces, stdout)
    print(f"MINE_EXIT=0 TRACES={len(traces)} KEPT={len(kept)}")
    return 0


def preserve_recorded(src: Path, dest: Path) -> None:
    if dest.exists():
        return
    dest.mkdir(parents=True)
    for name in ("panel.jsonl", "traces.json", "operads.json"):
        file_path = src / name
        if file_path.is_file():
            (dest / name).write_bytes(file_path.read_bytes())


def load_panel(path: Path) -> list[dict]:
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            rows.append(json.loads(line))
    return rows


def parse_seat(text: str) -> dict | None:
    start = text.find("{")
    end = text.rfind("}")
    if start < 0 or end <= start:
        return None
    try:
        obj = json.loads(text[start : end + 1])
    except json.JSONDecodeError:
        return None
    return obj if isinstance(obj, dict) else None


def call_one(provider: str, model: str, seat: str, env: dict[str, str], free: dict[str, bool]) -> dict:
    row = {
        "provider": provider,
        "model": model,
        "seat": seat,
        "status": "skip",
        "http": None,
        "text": "",
        "parsed": None,
        "note": "",
    }
    user = PROMPT + (
        f"\nYour seat name is {seat}. Put that exact string in the seat field. "
        f"trace_id is {expected_trace_id(provider, model)}.\n"
    )
    if provider == "openrouter":
        if model not in free or not free[model]:
            row["note"] = "openrouter id is absent or its listed prices are not the string 0"
            return row
        code, body = post(
            "https://openrouter.ai/api/v1/chat/completions",
            {
                "Authorization": f"Bearer {env.get('OPENROUTER_API_KEY', '')}",
                "Content-Type": "application/json",
            },
            {"model": model, "messages": [{"role": "user", "content": user}], "temperature": 0},
        )
    elif provider == "nvidia":
        base = env.get("NVIDIA_BASE_URL", "").rstrip("/")
        if not base.startswith("https://"):
            row["note"] = "NVIDIA_BASE_URL is unset"
            return row
        code, body = post(
            f"{base}/chat/completions",
            {
                "Authorization": f"Bearer {env.get('NVIDIA_API_KEY', '')}",
                "Content-Type": "application/json",
            },
            {"model": model, "messages": [{"role": "user", "content": user}], "temperature": 0},
        )
    elif provider == "gemini":
        code, body = post(
            f"https://generativelanguage.googleapis.com/v1beta/models/{urllib.request.quote(model, safe='')}:generateContent",
            {
                "Content-Type": "application/json",
                "x-goog-api-key": env.get("GEMINI_API_KEY", ""),
            },
            {"contents": [{"role": "user", "parts": [{"text": user}]}]},
        )
    elif provider == "cohere":
        code, body = post(
            "https://api.cohere.com/v2/chat",
            {
                "Authorization": f"Bearer {env.get('COHERE_API_KEY', '')}",
                "Content-Type": "application/json",
            },
            {"model": model, "messages": [{"role": "user", "content": user}]},
        )
    elif provider == "groq":
        code, body = post(
            "https://api.groq.com/openai/v1/chat/completions",
            {
                "Authorization": f"Bearer {env.get('GROQ_API_KEY', '')}",
                "Content-Type": "application/json",
            },
            {"model": model, "messages": [{"role": "user", "content": user}], "temperature": 0},
        )
    else:
        row["note"] = "unknown provider"
        return row
    secrets = [env.get(name, "") for name in env if name.endswith("_API_KEY") or name.endswith("_KEY")]
    text = redact(extract_text(provider, body), secrets)
    row["http"] = code
    row["text"] = text[:8000]
    row["parsed"] = parse_seat(text) if code == 200 else None
    row["status"] = "ok" if code == 200 and row["parsed"] else ("http" if code != 200 else "unparsed")
    if code != 200:
        row["note"] = redact(body[:500], secrets)
    return row


def revalidate(src: Path | None = None) -> int:
    """Rebuild traces from panel.jsonl. Do not open a socket or read .env."""
    src = HERE if src is None else src
    panel_path = src / "panel.jsonl"
    if not panel_path.is_file():
        print(f"PANEL_MISSING {panel_path}")
        return 2
    if src == HERE:
        preserve_recorded(src, RECORDED)
    rows = load_panel(panel_path)
    note = recover_timeout_identities(rows)
    if note:
        print(note)
        return 2
    return commit_run(rows, src)


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args == ["--revalidate"]:
        return revalidate()
    if args:
        print("usage: panel.py [--revalidate]")
        return 2
    if not BINARY.is_file():
        print(f"BINARY_MISSING {BINARY}")
        return 2
    env = load_env(ENV_PATH)
    secrets = [env.get(name, "") for name in env if "KEY" in name or "TOKEN" in name or "URI" in name]
    fugu_base = env.get("FUGU_BASE_URL", "")
    fugu_note = {
        "provider": "fugu",
        "model": "fugu-max-v1.0,fugu-ultra-v2.0",
        "seat": "skipped",
        "status": "skip",
        "http": None,
        "text": "",
        "parsed": None,
        "note": "FUGU_BASE_URL is unset, so no socket was opened",
    }
    if fugu_base:
        fugu_note["note"] = "FUGU_BASE_URL is set; this panel still skipped Fugu because the weekly quota may be exhausted and v001 does not retry it"
    try:
        free = openrouter_free(env)
    except Exception as exc:  # noqa: BLE001
        free = {}
        (HERE / "openrouter_error.txt").write_text(redact(str(exc), secrets), encoding="utf-8")
    rows = []
    with ThreadPoolExecutor(max_workers=6) as pool:
        future_map = {
            pool.submit(call_one, provider, model, seat, env, free): (provider, model, seat)
            for provider, model, seat in MODELS
        }
        for fut in as_completed(future_map):
            provider, model, seat = future_map[fut]
            try:
                row = fut.result()
            except Exception as exc:  # noqa: BLE001
                row = {
                    "provider": provider,
                    "model": model,
                    "seat": seat,
                    "status": "error",
                    "http": None,
                    "text": "",
                    "parsed": None,
                    "note": redact(str(exc), secrets),
                }
            rows.append(row)
            print(f"{row['status']}\t{row.get('http')}\t{row['provider']}\t{row['model']}\t{row['note'][:120]}")
    rows.append(fugu_note)
    return commit_run(rows, HERE)


if __name__ == "__main__":
    sys.exit(main())
