"""Multi-provider progressive research runner (NVIDIA Integrate + OpenRouter).

PowerShell examples:
    python nvidia.py --models-list
    python nvidia.py NEMOTRON-ULTRA --list
    python nvidia.py NEMOTRON-ULTRA 1 --dry-run
    python nvidia.py --models OR-NEMOTRON-ULTRA,OR-FLINT 1 2 3 --progressive --resume
    python nvidia.py --models OR-DEEPSEEK-1214 --allow-paid 6 7 --progressive --resume
    python nvidia.py KIMI-PRO 1 --reasoning-effort high --context-file ../../atlas/papers/006_quantum_mechanics_and_gravity/000_general_relativity/docs/two_ships/paper.md

Dependencies: pip install requests python-dotenv
Credentials: NVIDIA_API_KEY and/or OPENROUTER_API_KEY in repository .env (or .ENV).
Paid OpenRouter models require --allow-paid.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import time
from pathlib import Path

DEFAULT_MODEL = "NEMOTRON-ULTRA"

NVIDIA_URL = "https://integrate.api.nvidia.com/v1/chat/completions"
OPENROUTER_URL = "https://openrouter.ai/api/v1/chat/completions"

MODELS = {
    # NVIDIA Integrate (free tier / NVIDIA_API_KEY)
    "KIMI-PRO": {
        "provider": "nvidia",
        "url": NVIDIA_URL,
        "key_env": "NVIDIA_API_KEY",
        "cost_class": "free",
        "id": "moonshotai/kimi-k3.1-pro",
        "max_tokens": 65536,
        "parameters": {"reasoning_effort": "max", "seed": 0},
    },
    "NEMOTRON-ULTRA": {
        "provider": "nvidia",
        "url": NVIDIA_URL,
        "key_env": "NVIDIA_API_KEY",
        "cost_class": "free",
        "id": "nvidia/nemotron-3-ultra-550b-a55b",
        "max_tokens": 16384,
        "parameters": {
            "temperature": 1,
            "top_p": 0.95,
            "chat_template_kwargs": {"enable_thinking": True},
        },
    },
    "NEMOTRON-SUPER-VL": {
        "provider": "nvidia",
        "url": NVIDIA_URL,
        "key_env": "NVIDIA_API_KEY",
        "cost_class": "free",
        "id": "nvidia/nemotron-3.5-super-vl-120b-a12b",
        "max_tokens": 16384,
        "parameters": {
            "temperature": 1,
            "top_p": 0.95,
            "seed": 42,
            "chat_template_kwargs": {"enable_thinking": True},
        },
    },
    "MINIMAX-FLASH": {
        "provider": "nvidia",
        "url": NVIDIA_URL,
        "key_env": "NVIDIA_API_KEY",
        "cost_class": "free",
        "id": "minimaxai/minimax-m3.1-flash",
        "max_tokens": 16384,
        "parameters": {"temperature": 1, "top_p": 0.95, "seed": 0},
    },
    "GLM-FLASH": {
        "provider": "nvidia",
        "url": NVIDIA_URL,
        "key_env": "NVIDIA_API_KEY",
        "cost_class": "free",
        "id": "z-ai/glm-5.3-flash",
        "max_tokens": 1024,
        "parameters": {
            "temperature": 0.5,
            "top_p": 1,
            "frequency_penalty": 0,
            "presence_penalty": 0,
            "seed": 0,
        },
    },
    "LAGUNA-XS": {
        "provider": "nvidia",
        "url": NVIDIA_URL,
        "key_env": "NVIDIA_API_KEY",
        "cost_class": "free",
        "id": "poolside/laguna-xs-2.1",
        "max_tokens": 8192,
        "parameters": {"temperature": 1, "top_p": 0.95},
    },
    # OpenRouter FREE (OPENROUTER_API_KEY)
    "OR-FLINT": {
        "provider": "openrouter",
        "url": OPENROUTER_URL,
        "key_env": "OPENROUTER_API_KEY",
        "cost_class": "free",
        "id": "recursive/flint-v1.1:free",
        "max_tokens": 32768,
        "parameters": {"temperature": 0},
    },
    "OR-NEMOTRON-VL": {
        "provider": "openrouter",
        "url": OPENROUTER_URL,
        "key_env": "OPENROUTER_API_KEY",
        "cost_class": "free",
        "id": "nvidia/nemotron-3.5-super-vl:free",
        "max_tokens": 32768,
        "parameters": {"temperature": 0},
    },
    "OR-NEMOTRON-ULTRA": {
        "provider": "openrouter",
        "url": OPENROUTER_URL,
        "key_env": "OPENROUTER_API_KEY",
        "cost_class": "free",
        "id": "nvidia/nemotron-3-ultra-550b-a55b:free",
        "max_tokens": 32768,
        "parameters": {"temperature": 0},
    },
    # OpenRouter PAID (OPENROUTER_API_KEY, requires --allow-paid)
    "OR-DEEPSEEK-1214": {
        "provider": "openrouter",
        "url": OPENROUTER_URL,
        "key_env": "OPENROUTER_API_KEY",
        "cost_class": "paid",
        "id": "deepseek/deepseek-v4.1-flash-1214",
        "max_tokens": 32768,
        "parameters": {"temperature": 0},
    },
    "OR-DEEPSEEK-1017": {
        "provider": "openrouter",
        "url": OPENROUTER_URL,
        "key_env": "OPENROUTER_API_KEY",
        "cost_class": "paid",
        "id": "deepseek/deepseek-v4.1-flash-1017",
        "max_tokens": 32768,
        "parameters": {"temperature": 0},
    },
    "OR-HY4-FLASH": {
        "provider": "openrouter",
        "url": OPENROUTER_URL,
        "key_env": "OPENROUTER_API_KEY",
        "cost_class": "paid",
        "id": "tencent/hy4-flash",
        "max_tokens": 32768,
        "parameters": {"temperature": 0},
    },
}

HERE = Path(__file__).resolve().parent


def find_repo_root() -> Path:
    for root in (HERE, *HERE.parents):
        if (root / ".git").exists():
            return root
    return HERE


def resolve_context_path(raw: str, repo_root: Path, input_dir: Path) -> Path:
    cand = Path(raw.strip())
    if cand.is_absolute() and cand.is_file():
        return cand
    for base in (input_dir, repo_root, Path.cwd()):
        p = (base / cand).resolve()
        if p.is_file():
            return p
    raise FileNotFoundError(f"Context file not found: {raw!r}")


def parse_prompts(src: str) -> tuple[list[dict], str]:
    section = re.search(
        r"^##[ \t]+(?:Prompts|Execute These Queries)[ \t]*\n(.*?)(?=^#{1,2}[ \t]|\Z)",
        src,
        re.M | re.S | re.I,
    )
    if not section:
        raise ValueError("Missing ## Prompts or ## EXECUTE THESE QUERIES")
    context_match = re.search(r"^(##[ \t]+CONTEXT[ \t]*\n.*)", src, re.M | re.S | re.I)
    inline_context = context_match.group(1).strip() if context_match else ""
    raw_prompts = re.findall(
        r"^###[ \t]+([^\n]+)\n(.*?)(?=^###[ \t]|\Z)",
        section.group(1),
        re.M | re.S,
    )
    prompts: list[dict] = []
    for title, body in raw_prompts:
        title = title.strip()
        cleaned = re.sub(r"(?:\n[ \t]*---[ \t]*)+\s*$", "", body.strip()).strip()
        if not cleaned:
            continue
        meta_context: list[str] = []
        meta_models: list[str] = []
        meta_chain: bool | None = None
        body_lines: list[str] = []
        in_header = True
        for line in cleaned.splitlines():
            if in_header and re.match(r"^Context:\s*", line, re.I):
                val = re.split(r":", line, maxsplit=1)[1].strip()
                meta_context.extend(x.strip() for x in val.split(",") if x.strip())
                continue
            if in_header and re.match(r"^Models?:\s*", line, re.I):
                val = re.split(r":", line, maxsplit=1)[1].strip()
                meta_models.extend(x.strip().upper() for x in val.split(",") if x.strip())
                continue
            if in_header and re.match(r"^Chain:\s*", line, re.I):
                val = re.split(r":", line, maxsplit=1)[1].strip().lower()
                meta_chain = val in ("true", "yes", "1")
                continue
            if in_header and not line.strip():
                continue
            in_header = False
            body_lines.append(line)
        prompts.append(
            {
                "title": title,
                "body": "\n".join(body_lines).strip(),
                "context_files": meta_context,
                "models": meta_models,
                "chain": meta_chain,
            }
        )
    if not prompts:
        raise ValueError("No prompts found")
    return prompts, inline_context


def load_completed_sections(output_path: Path) -> dict[str, str]:
    """Return {title: response_text} for runner sections whose receipt has Finish reason: stop."""
    completed: dict[str, str] = {}
    if not output_path.is_file():
        return completed
    text = output_path.read_text(encoding="utf-8", errors="replace")
    # Split only on runner-written section headers (followed by `- Model key:` or `- Model:`),
    # never on `## ` headings inside a model's response body.
    parts = re.split(r"(?m)^##[ \t]+(?=[^\n]+\r?\n\r?\n- Model(?: key)?: )", text)
    for part in parts[1:]:
        nl = part.find("\n")
        if nl == -1:
            continue
        title = part[:nl].strip()
        if "- Finish reason: stop" not in part:
            continue
        m_resp = re.search(r"### Response\s*\n(.*?)(?=\n### Receipt|\Z)", part, re.S)
        completed[title] = m_resp.group(1).strip() if m_resp else ""
    return completed


def build_prompt_text(
    prompt: dict,
    inline_context: str,
    cli_context_files: list[str],
    prior_outputs: list[tuple[str, str]],
    use_chain: bool,
    max_prior_chars: int,
    repo_root: Path,
    input_dir: Path,
) -> tuple[str, list[str]]:
    chunks = [prompt["body"]]
    used_files: list[str] = []
    if use_chain and prior_outputs:
        prior_blocks = []
        for p_title, p_text in prior_outputs:
            trimmed = p_text if len(p_text) <= max_prior_chars else p_text[:max_prior_chars] + "\n...[truncated]..."
            prior_blocks.append(f"### Prior Stage — {p_title}\n\n{trimmed}")
        chunks.append("## PRIOR STAGE OUTPUTS (for progressive derivation)\n\n" + "\n\n---\n\n".join(prior_blocks))
    ctx_list = list(prompt["context_files"]) + list(cli_context_files)
    seen: set[Path] = set()
    for raw in ctx_list:
        resolved = resolve_context_path(raw, repo_root, input_dir)
        if resolved in seen:
            continue
        seen.add(resolved)
        used_files.append(str(resolved))
        chunks.append(f"## CONTEXT FILE: {resolved.name}\n\n" + resolved.read_text(encoding="utf-8-sig", errors="replace").strip())
    if inline_context:
        chunks.append(inline_context)
    return "\n\n---\n\n".join(chunks), used_files


def make_payload(config: dict, body: str, system_prompt: str, max_output_tokens: int, reasoning_effort: str) -> dict:
    params = dict(config["parameters"])
    if reasoning_effort:
        if config["provider"] == "openrouter":
            params["reasoning"] = {"effort": reasoning_effort}
        elif "reasoning_effort" in params or config["id"].startswith("moonshotai/"):
            params["reasoning_effort"] = reasoning_effort
    messages = ([{"role": "system", "content": system_prompt}] if system_prompt else []) + [
        {"role": "user", "content": body}
    ]
    return dict(
        model=config["id"],
        messages=messages,
        max_tokens=max_output_tokens,
        stream=True,
        **params,
    )


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("model", nargs="?", default="", type=str.upper)
    p.add_argument("picks", nargs="*", type=int)
    p.add_argument("--models", default="", help="Comma-separated model keys to run/fallback across prompts.")
    p.add_argument("--models-list", action="store_true", help="Print all NVIDIA and OpenRouter model choices.")
    p.add_argument("--allow-paid", action="store_true", help="Authorize OpenRouter paid models.")
    p.add_argument("-i", "--input", type=Path, default=HERE / "prompts.md")
    p.add_argument("-o", "--output", type=Path, default=HERE / "nvidia_output.md")
    p.add_argument("--system-file", type=Path, default=None)
    p.add_argument("--context-file", action="append", default=[], help="Extra context markdown file (repeatable).")
    p.add_argument("--progressive", action="store_true", help="Pass completed prior prompt outputs into subsequent prompts.")
    p.add_argument("--max-prior-chars", type=int, default=20000, help="Per-stage char cap when chaining prior outputs.")
    p.add_argument("--resume", action="store_true", help="Skip prompts already marked Finish reason: stop in --output.")
    p.add_argument("--include-input", action="store_true", help="Write full assembled prompt body into --output.")
    p.add_argument("--reasoning-effort", choices=["low", "medium", "high", "max"], default="")
    p.add_argument("-l", "--list", action="store_true")
    p.add_argument("-d", "--dry-run", action="store_true")
    p.add_argument("--reset", action="store_true")
    p.add_argument("--timeout", type=int, default=3600)
    p.add_argument("--max-output-tokens", type=int, default=None)
    a = p.parse_args()

    if a.models_list:
        print(f"{'KEY':<20} {'PROVIDER':<11} {'COST':<6} {'MAX_TOK':>7}  MODEL ID")
        for k, cfg in MODELS.items():
            print(f"{k:<20} {cfg['provider']:<11} {cfg['cost_class']:<6} {cfg['max_tokens']:>7}  {cfg['id']}")
        return 0

    if a.timeout <= 0:
        p.error("Timeout must be positive")
    repo_root = find_repo_root()
    src = a.input.read_text(encoding="utf-8-sig")
    try:
        prompts, inline_context = parse_prompts(src)
    except ValueError as exc:
        p.error(str(exc))

    # Resolve CLI model list and numeric first positional prompt index
    picks = list(a.picks)
    explicit_models = False
    cli_models: list[str] = []
    if a.models:
        cli_models = [x.strip().upper() for x in a.models.split(",") if x.strip()]
        explicit_models = True
    elif a.model:
        if a.model.isdigit():
            picks = [int(a.model), *picks]
            cli_models = [DEFAULT_MODEL]
        else:
            cli_models = [a.model]
            explicit_models = True
    else:
        cli_models = [DEFAULT_MODEL]

    picks = picks or list(range(1, len(prompts) + 1))
    if any(i < 1 or i > len(prompts) for i in picks):
        p.error(f"Prompt index must be 1–{len(prompts)}")

    for m in cli_models:
        if m not in MODELS:
            p.error(f"Unknown model {m!r}; use --models-list")
    if a.list:
        for i, pr in enumerate(prompts, 1):
            assembled, used = build_prompt_text(
                pr, inline_context, a.context_file, [], False, a.max_prior_chars, repo_root, a.input.parent
            )
            tag = f" | chain={pr['chain']}" if pr["chain"] is not None else ""
            mtag = f" | models={','.join(pr['models'])}" if pr["models"] else ""
            print(f"{i:3}. {pr['title']} [{len(assembled):,} chars, {len(used)} ctx files{tag}{mtag}]")
        return 0

    system_prompt = a.system_file.read_text(encoding="utf-8-sig") if a.system_file else ""
    prior_outputs: list[tuple[str, str]] = []
    completed = {} if a.reset else load_completed_sections(a.output)

    if a.dry_run:
        for i in picks:
            pr = prompts[i - 1]
            mkeys = list(cli_models if explicit_models else (pr["models"] or cli_models))
            use_chain = a.progressive or bool(pr["chain"])
            body, used = build_prompt_text(
                pr, inline_context, a.context_file, prior_outputs, use_chain, a.max_prior_chars, repo_root, a.input.parent
            )
            for mk in mkeys:
                cfg = MODELS[mk]
                tok_cap = a.max_output_tokens or cfg["max_tokens"]
                if not 0 < tok_cap <= cfg["max_tokens"]:
                    p.error(f"Invalid --max-output-tokens={tok_cap} for {mk} (1–{cfg['max_tokens']})")
                pl = make_payload(cfg, body, system_prompt, tok_cap, a.reasoning_effort)
                print(
                    json.dumps(
                        {
                            "prompt_index": i,
                            "title": pr["title"],
                            "model_key": mk,
                            "provider": cfg["provider"],
                            "cost_class": cfg["cost_class"],
                            "url": cfg["url"],
                            "context_files": used,
                            "body_chars": len(body),
                            "payload_meta": {k: v for k, v in pl.items() if k != "messages"},
                        },
                        ensure_ascii=False,
                        indent=2,
                    )
                )
        return 0

    import requests
    from dotenv import load_dotenv

    for root in (HERE, *HERE.parents):
        env_file = next((root / name for name in (".env", ".ENV") if (root / name).is_file()), None)
        if env_file is not None:
            load_dotenv(env_file)
            break

    a.output.parent.mkdir(parents=True, exist_ok=True)
    if a.reset or not a.output.exists():
        a.output.write_text("# NVIDIA / OpenRouter Progressive Research Responses\n", encoding="utf-8")

    failures = 0
    for i in picks:
        pr = prompts[i - 1]
        title = pr["title"]
        if a.resume and title in completed:
            print(f"\n[{i}/{len(prompts)}] SKIP (already completed): {title}", flush=True)
            prior_outputs.append((title, completed[title]))
            continue

        mkeys = list(cli_models if explicit_models else (pr["models"] or cli_models))
        use_chain = a.progressive or bool(pr["chain"])
        body, used_files = build_prompt_text(
            pr, inline_context, a.context_file, prior_outputs, use_chain, a.max_prior_chars, repo_root, a.input.parent
        )

        succeeded = False
        for mk in mkeys:
            if mk not in MODELS:
                print(f"ERROR: unknown model key {mk!r}", file=sys.stderr)
                continue
            cfg = MODELS[mk]
            if cfg["cost_class"] == "paid" and not a.allow_paid:
                print(f"REFUSED: {mk} ({cfg['id']}) is paid; pass --allow-paid to authorize.", file=sys.stderr)
                continue
            key = os.getenv(cfg["key_env"])
            if not key:
                print(f"REFUSED: {cfg['key_env']} not set in .env for {mk}.", file=sys.stderr)
                continue
            tok_cap = a.max_output_tokens or cfg["max_tokens"]
            if not 0 < tok_cap <= cfg["max_tokens"]:
                print(f"ERROR: --max-output-tokens={tok_cap} out of range for {mk} (1–{cfg['max_tokens']})", file=sys.stderr)
                continue

            headers = {"Authorization": f"Bearer {key}", "Accept": "text/event-stream"}
            if cfg["provider"] == "openrouter":
                headers["X-Title"] = "omega-nvidia-progressive"
            pl = make_payload(cfg, body, system_prompt, tok_cap, a.reasoning_effort)
            start = time.monotonic()
            print(f"\n[{i}/{len(prompts)}] {mk} ({cfg['id']}, {len(body):,} chars) — {title}", flush=True)

            with a.output.open("a", encoding="utf-8") as f:
                f.write(
                    f"\n\n## {title}\n\n"
                    f"- Model key: `{mk}`\n"
                    f"- Model: `{cfg['id']}`\n"
                    f"- Provider: `{cfg['provider']}` ({cfg['cost_class']})\n"
                    f"- Request parameters: {json.dumps({k: v for k, v in pl.items() if k not in ('messages', 'model', 'stream')})}\n"
                    f"- Input chars: {len(body)}\n"
                    f"- Context files: {json.dumps(used_files)}\n"
                )
                if a.include_input:
                    f.write(f"\n### Input\n\n{body}\n")
                f.write("\n### Response\n\n")
                f.flush()
                finish = None
                usage = None
                response_id = None
                done = False
                collected: list[str] = []
                try:
                    with requests.post(cfg["url"], headers=headers, json=pl, stream=True, timeout=(30, a.timeout)) as r:
                        r.raise_for_status()
                        r.encoding = "utf-8"
                        for line in r.iter_lines(decode_unicode=True):
                            if not line or not line.startswith("data:"):
                                continue
                            data = line[5:].strip()
                            if data == "[DONE]":
                                done = True
                                break
                            event = json.loads(data)
                            if event.get("error"):
                                raise RuntimeError(str(event["error"]))
                            response_id = event.get("id") or response_id
                            usage = event.get("usage") or usage
                            for choice in event.get("choices", []):
                                delta = choice.get("delta") or {}
                                reasoning = delta.get("reasoning_content") or delta.get("reasoning")
                                if isinstance(reasoning, str):
                                    print(reasoning, end="", file=sys.stderr, flush=True)
                                content = delta.get("content")
                                if isinstance(content, str):
                                    print(content, end="", flush=True)
                                    f.write(content)
                                    f.flush()
                                    collected.append(content)
                                finish = choice.get("finish_reason") or finish
                    f.write(
                        f"\n\n### Receipt\n\n"
                        f"- Response ID: {response_id}\n"
                        f"- Finish reason: {finish}\n"
                        f"- SSE done: {done}\n"
                        f"- Duration: {time.monotonic() - start:.1f}s\n"
                        f"- Usage: {json.dumps(usage)}\n"
                    )
                    if finish == "stop" and "".join(collected).strip():
                        prior_outputs.append((title, "".join(collected)))
                        succeeded = True
                        break
                except KeyboardInterrupt:
                    f.write("\n\n**INTERRUPTED**\n")
                    return 130
                except Exception as exc:
                    print(f"\nERROR ({mk}): {exc}", file=sys.stderr)
                    f.write(f"\n\n**FAILED ({mk}):** {exc}\n")

        if not succeeded:
            failures += 1

    print(f"\nCompleted: {len(picks) - failures}/{len(picks)} | Output: {a.output.resolve()}")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
