"""Call the MODELS.md panel for NEXT-W-1 and mine the valid traces.

Reads the repo .env without printing values. Writes only under this directory.
"""

from __future__ import annotations

import json
import os
import ssl
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROMPT = (HERE / "prompt.md").read_text(encoding="utf-8")
ENV_PATH = Path(r"C:\Users\a343o\source\repos\omega_codex_1\.env")
BINARY = (
    HERE.parents[4]
    / "src"
    / "rust"
    / "omega_engine"
    / "woland_v001"
    / "target"
    / "debug"
    / "woland_v001.exe"
)
CTX = ssl.create_default_context()
COLOURS = {"Proof", "Code", "Audit", "Receipt", "Prompt", "Claim", "Counterexample"}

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
    user = PROMPT + f"\nYour seat name is {seat}. Put that exact string in the seat field. trace_id is tr-{provider}-{model.replace('/', '-')[:48]}.\n"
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


def main() -> None:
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
        futures = [
            pool.submit(call_one, provider, model, seat, env, free)
            for provider, model, seat in MODELS
        ]
        for fut in as_completed(futures):
            try:
                row = fut.result()
            except Exception as exc:  # noqa: BLE001
                row = {
                    "provider": "unknown",
                    "model": "",
                    "seat": "",
                    "status": "error",
                    "http": None,
                    "text": "",
                    "parsed": None,
                    "note": redact(str(exc), secrets),
                }
            rows.append(row)
            print(f"{row['status']}\t{row.get('http')}\t{row['provider']}\t{row['model']}\t{row['note'][:120]}")
    rows.append(fugu_note)
    (HERE / "panel.jsonl").write_text(
        "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows),
        encoding="utf-8",
    )
    traces = []
    kept = []
    for row in rows:
        parsed = row.get("parsed") or {}
        colour = parsed.get("colour")
        trace_id = str(parsed.get("trace_id") or "")
        if row["status"] != "ok" or colour not in COLOURS or not trace_id:
            continue
        kept.append(row)
        traces.append(
            {
                "stage_sequence": ["PROPOSE"],
                "input_colours": ["Prompt"],
                "output_colour": colour,
                "arity": 1,
                "trace_id": trace_id,
                "check_passed": None,
            }
        )
    host_passed = all(
        (row.get("parsed") or {}).get("supports_full_tile_cover") is False
        and (row.get("parsed") or {}).get("corner_box_excluded") is True
        for row in kept
    ) if kept else False
    if kept:
        traces.append(
            {
                "stage_sequence": ["PROPOSE", "CHECK"],
                "input_colours": sorted({row["parsed"]["colour"] for row in kept}),
                "output_colour": "Audit",
                "arity": len({row["parsed"]["colour"] for row in kept}),
                "trace_id": "tr-host-check",
                "check_passed": host_passed,
            }
        )
    (HERE / "traces.json").write_text(json.dumps({"traces": traces}, indent=2), encoding="utf-8")
    if not BINARY.is_file():
        print(f"BINARY_MISSING {BINARY}")
        return
    import subprocess

    envelope = json.dumps({"cmd": "mine-operads", "body": {"traces": traces}})
    proc = subprocess.run(
        [str(BINARY)],
        input=envelope,
        text=True,
        capture_output=True,
        check=False,
    )
    (HERE / "operads.json").write_text(proc.stdout, encoding="utf-8")
    print(f"MINE_EXIT={proc.returncode} TRACES={len(traces)} KEPT={len(kept)}")
    if proc.returncode != 0:
        print(redact(proc.stderr[-400:], secrets))


if __name__ == "__main__":
    main()
