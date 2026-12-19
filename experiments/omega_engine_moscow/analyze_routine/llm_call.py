"""One-shot chat call to an external LLM, free models first.

Usage:
  py -3.12 llm_call.py --list
  py -3.12 llm_call.py --model meta/muse-ember-1.1:free --prompt-file task.txt --out out.txt
  py -3.12 llm_call.py --tier free --prompt-file task.txt --out out.txt      # first free model that answers
  py -3.12 llm_call.py --model deepseek/deepseek-v4-flash-0731 --allow-paid ...

Rules:
- Keys come from the repo .env (never printed). Stdlib only, no repo writes except --out.
- Only cost_class "free" runs by default. "subscription" and "metered" need --allow-paid.
- max_tokens uses the model's published maximum when the catalog lists one, otherwise 32768. Reasoning models can spend the
  whole cap on hidden reasoning and return empty content; the script reports that instead of hiding it.
- Ranking below is a preference order (free first). It is NOT a benchmark.
- Use fugu-max-v1.0 before fugu-ultra-v2.0. Ultra is only for discrete intractable problems.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
import ssl
import sys
import urllib.error
import urllib.request
from pathlib import Path

# (rank, registry id, provider, model id sent to provider, cost_class, note)
REGISTRY = [
    (1, "meta/muse-ember-1.1:free", "openrouter", "meta/muse-ember-1.1:free", "free", ""),
    (2, "particle-ai/particle-1:free", "openrouter", "particle-ai/particle-1:free", "free", ""),
    (3, "recursive/flint-v1.1:free", "openrouter", "recursive/flint-v1.1:free", "free", ""),
    (4, "nvidia/nemotron-3.5-super-vl:free", "openrouter", "nvidia/nemotron-3.5-super-vl:free", "free", ""),
    (5, "nvidia/nemotron-3-ultra-550b-a55b:free", "openrouter", "nvidia/nemotron-3-ultra-550b-a55b:free", "free", ""),
    (6, "z-ai/glm-5.3:free", "openrouter", "z-ai/glm-5.3:free", "free", ""),
    (7, "google/gemma-4-26b-a4b-it:free", "openrouter", "google/gemma-4-26b-a4b-it:free", "free", ""),
    (8, "nvidia/nemotron-3.5-super-vl", "nvidia", "nvidia/nemotron-3.5-super-vl:free", "free", "NVIDIA direct"),
    (9, "nvidia/nemotron-3-ultra-550b-a55b", "nvidia", "nvidia/nemotron-3-ultra-550b-a55b:free", "free", "NVIDIA direct"),
    (10, "z-ai/glm-5.3-flash", "nvidia", "z-ai/glm-5.3-flash", "free", "NVIDIA direct"),
    (11, "gemini-4-hydrogen", "gemini", "gemini-4-hydrogen", "free", ""),
    (12, "gemini-3.8-flash", "gemini", "gemini-3.8-flash", "free", ""),
    (20, "deepseek/deepseek-v4.1-flash-1214", "openrouter", "deepseek/deepseek-v4.1-flash-1214", "metered", ""),
    (21, "deepseek/deepseek-v4.1-flash-1017", "openrouter", "deepseek/deepseek-v4.1-flash-1017", "metered", ""),
    (22, "tencent/hy4-flash", "openrouter", "tencent/hy4-flash", "metered", ""),
    (23, "command-a-plus-05-2026", "cohere", "command-a-plus-05-2026", "metered", ""),
    (24, "command-a-reasoning-08-2025", "cohere", "command-a-reasoning-08-2025", "metered", ""),
    (25, "north-mini-code-1.0", "cohere", "north-mini-code-1.0", "metered", ""),
    (26, "openai/gpt-oss-120b", "groq", "openai/gpt-oss-120b", "metered", ""),
    (27, "qwen/qwen3.8-27b", "groq", "qwen/qwen3.8-27b", "metered", ""),
    (30, "fugu-max-v1.0", "fugu", "fugu-max-v1.0", "subscription", "use before Ultra; weekly quota may be exhausted"),
    (31, "fugu-ultra-v2.0", "fugu", "fugu-ultra-v2.0", "subscription", "discrete intractable problems only; weekly quota may be exhausted"),
]

BASES = {
    "openrouter": ("https://openrouter.ai/api/v1", "OPENROUTER_API_KEY"),
    "groq": ("https://api.groq.com/openai/v1", "GROQ_API_KEY"),
    "cohere": ("https://api.cohere.ai/compatibility/v1", "COHERE_API_KEY"),
    "nvidia": ("@NVIDIA_BASE_URL", "NVIDIA_API_KEY"),
    "fugu": ("@FUGU_BASE_URL", "FUGU_API_KEY"),
    "gemini": ("https://generativelanguage.googleapis.com/v1beta/openai", "GEMINI_API_KEY"),
}

FIND_ROOT = Path(__file__).resolve()


def repo_root() -> Path:
    for p in [FIND_ROOT, *FIND_ROOT.parents]:
        if (p / ".git").exists():
            return p
    raise RuntimeError("repo root not found")


def load_env(path: Path) -> dict[str, str]:
    env: dict[str, str] = {}
    if path.is_file():
        for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
            line = raw.strip()
            if line and not line.startswith("#") and "=" in line:
                k, v = line.split("=", 1)
                env[k.strip()] = v.strip().strip('"').strip("'")
    return env


FALLBACK_MAX_TOKENS = 32768


def published_max_out(provider: str, model: str, base: str, key: str, ctx: ssl.SSLContext) -> int:
    """Use the provider's published maximum. Fall back to 32768 when it is absent."""
    req = urllib.request.Request(
        base.rstrip("/") + "/models",
        headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json"},
    )
    try:
        data = json.loads(urllib.request.urlopen(req, timeout=60, context=ctx).read())
    except Exception:
        return FALLBACK_MAX_TOKENS
    items = data["data"] if isinstance(data, dict) and "data" in data else data
    if not isinstance(items, list):
        return FALLBACK_MAX_TOKENS
    for m in items:
        mid = m.get("id") or m.get("name") or ""
        if mid != model:
            continue
        top = m.get("top_provider") or {}
        raw = (
            top.get("max_completion_tokens")
            or m.get("max_completion_tokens")
            or m.get("max_output_tokens")
        )
        if not raw:
            return FALLBACK_MAX_TOKENS
        return int(raw)
    return FALLBACK_MAX_TOKENS


def call(entry: tuple, prompt: str, system: str, max_tokens: int, effort: str, env: dict[str, str], timeout: float) -> tuple[str, dict, str]:
    _, rid, provider, model, _, _ = entry
    base, keyname = BASES[provider]
    if base.startswith("@"):
        base = env.get(base[1:], "").strip().rstrip("/")
        if not base:
            raise RuntimeError(f"{rid}: {BASES[provider][0][1:]} is not set in .env")
    key = env.get(keyname, "")
    if not key:
        raise RuntimeError(f"{rid}: {keyname} is not set in .env")
    ctx = ssl.create_default_context()
    published = published_max_out(provider, model, base, key, ctx)
    if max_tokens not in (0, published):
        raise RuntimeError(
            f"{rid}: refusing max_tokens={max_tokens}; the published maximum is {published}"
        )
    max_tokens = published
    messages = ([{"role": "system", "content": system}] if system else []) + [{"role": "user", "content": prompt}]
    payload: dict = {"model": model, "messages": messages, "temperature": 0, "max_tokens": max_tokens}
    if effort and provider == "openrouter":
        payload["reasoning"] = {"effort": effort}
    req = urllib.request.Request(
        base + "/chat/completions",
        data=json.dumps(payload).encode("utf-8"),
        headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json", "X-Title": "omega-llm-call"},
    )
    try:
        raw = json.loads(urllib.request.urlopen(req, timeout=timeout, context=ctx).read())
    except urllib.error.HTTPError as exc:
        raise RuntimeError(f"{rid}: HTTP {exc.code}: {exc.read().decode('utf-8', 'replace')[:300]}") from exc
    choice = (raw.get("choices") or [{}])[0]
    text = (choice.get("message") or {}).get("content") or ""
    finish = str(choice.get("finish_reason"))
    if not text.strip():
        raise RuntimeError(
            f"{rid}: empty content (finish={finish}, usage={raw.get('usage')}). "
            "Likely the reasoning budget consumed max_tokens; retry with --reasoning-effort low."
        )
    return text, raw.get("usage") or {}, finish


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--model", default="")
    ap.add_argument("--tier", choices=["free", "all"], default="")
    ap.add_argument("--prompt-file", default="")
    ap.add_argument("--system-file", default="")
    ap.add_argument("--out", default="")
    ap.add_argument("--max-tokens", type=int, default=0, help="must be 0 or the provider's published maximum; 0 selects that maximum")
    ap.add_argument("--reasoning-effort", default="", choices=["", "low", "medium", "high"])
    ap.add_argument("--allow-paid", action="store_true", help="permit subscription/metered models")
    ap.add_argument("--timeout", type=float, default=3500.0)
    a = ap.parse_args()

    if a.list:
        print("rank  cost_class    provider    id  (preference order, not a benchmark)")
        for r in REGISTRY:
            print(f"{r[0]:>4}  {r[4]:<12}  {r[2]:<10}  {r[1]}  {('- ' + r[5]) if r[5] else ''}")
        return 0
    if not a.prompt_file or not a.out or not (a.model or a.tier):
        ap.error("need --prompt-file, --out and --model or --tier")

    env = load_env(repo_root() / ".env")
    prompt = Path(a.prompt_file).read_text(encoding="utf-8")
    system = Path(a.system_file).read_text(encoding="utf-8") if a.system_file else ""
    if a.model:
        cands = [r for r in REGISTRY if r[1] == a.model or r[3] == a.model]
        if not cands:
            print(f"unknown model {a.model!r}; use --list", file=sys.stderr)
            return 2
    else:
        cands = [r for r in REGISTRY if a.tier == "all" or r[4] == "free"]
    errors = []
    for entry in cands:
        if entry[4] != "free" and not a.allow_paid:
            errors.append(f"{entry[1]}: skipped ({entry[4]}; pass --allow-paid)")
            continue
        try:
            text, usage, finish = call(entry, prompt, system, a.max_tokens, a.reasoning_effort, env, a.timeout)
        except Exception as exc:
            errors.append(str(exc)[:300])
            continue
        Path(a.out).write_text(text, encoding="utf-8")
        print(f"OK {entry[1]} finish={finish} chars={len(text)} usage={json.dumps(usage)[:300]}")
        return 0
    print("ALL FAILED\n  " + "\n  ".join(errors), file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

