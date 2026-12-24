"""Multi-provider progressive research runner (NVIDIA Integrate + OpenRouter).

Reads exclusively from `prompts.md` located in the same folder as this script.

Expected `prompts.md` format:
    # Research — Projection Obstruction

    ## Prompts

    ### Prompt 1 — Desc Slug for Prompt 1

    Prompt 1 body...

    ### Prompt 2 — Desc Slug for Prompt 2

    Prompt 2 body...

PowerShell examples:
    python nvidia.py --models-list
    python nvidia.py --list
    python nvidia.py NEMOTRON-ULTRA 1 --dry-run
    python nvidia.py --models OR-NEMOTRON-ULTRA,OR-FLINT 1 2 3 --progressive --resume
    python nvidia.py --models OR-DEEPSEEK-1214 --allow-paid 6 7 --progressive --resume
    python nvidia.py KIMI-PRO 1 --reasoning-effort high

Dependencies: pip install requests python-dotenv
Credentials: NVIDIA_API_KEY and/or OPENROUTER_API_KEY in .env (or .ENV) or environment.
Paid OpenRouter models require --allow-paid.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import copy
import json
import os
import re
import sys
import time
from dataclasses import dataclass
from pathlib import Path

DEFAULT_MODEL = "NEMOTRON-ULTRA"

NVIDIA_URL = "https://integrate.api.nvidia.com/v1/chat/completions"
OPENROUTER_URL = "https://openrouter.ai/api/v1/chat/completions"

MODELS: dict[str, dict] = {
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
PROMPTS_FILE = HERE / "prompts.md"
DEFAULT_OUTPUT = HERE / "nvidia_output.md"

_H1_RE = re.compile(r"^#[ \t]+(.+?)[ \t]*$")
_PROMPTS_H2_RE = re.compile(r"^##[ \t]+Prompts[ \t]*$", re.I)
_PROMPT_H3_RE = re.compile(
    r"^###[ \t]+Prompt[ \t]+(\d+)(?:[ \t]*(?:—|–|--|-|:)[ \t]*(.+?))?[ \t]*$",
    re.I,
)
_FENCE_RE = re.compile(r"^[ \t]*(`{3,}|~{3,})")
_TRAILING_HR_RE = re.compile(r"(?:\n[ \t]*(?:---+|\*\*\*+|___+)[ \t]*)+\s*$")


@dataclass(frozen=True)
class Prompt:
    number: int
    slug: str
    title: str
    body: str


def configure_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if callable(reconfigure):
            reconfigure(encoding="utf-8", errors="replace")


def parse_prompts(path: Path) -> tuple[str, list[Prompt]]:
    if not path.is_file():
        raise FileNotFoundError(f"Required input file not found: {path}")

    src = path.read_text(encoding="utf-8-sig").replace("\r\n", "\n").replace("\r", "\n")

    research_title = "Research"
    in_prompts_section = False
    fence_char: str | None = None
    fence_len = 0

    current_num: int | None = None
    current_slug = ""
    current_title = ""
    current_lines: list[str] = []
    prompts: list[Prompt] = []
    seen_numbers: set[int] = set()

    def flush_current() -> None:
        nonlocal current_num, current_slug, current_title, current_lines
        if current_num is None:
            return
        body = "\n".join(current_lines).strip()
        body = _TRAILING_HR_RE.sub("", body).strip()
        prompts.append(
            Prompt(
                number=current_num,
                slug=current_slug,
                title=current_title,
                body=body,
            )
        )
        current_num = None
        current_slug = ""
        current_title = ""
        current_lines = []

    for line in src.split("\n"):
        fence_match = _FENCE_RE.match(line)
        if fence_match:
            marker = fence_match.group(1)
            if fence_char is None:
                fence_char = marker[0]
                fence_len = len(marker)
            elif marker[0] == fence_char and len(marker) >= fence_len and line.strip() == marker:
                fence_char = None
                fence_len = 0
            if current_num is not None:
                current_lines.append(line)
            continue

        if fence_char is None:
            if not in_prompts_section:
                m_h1 = _H1_RE.match(line)
                if m_h1 and research_title == "Research":
                    research_title = m_h1.group(1).strip()
                    continue
                if _PROMPTS_H2_RE.match(line):
                    in_prompts_section = True
                continue

            m_h3 = _PROMPT_H3_RE.match(line)
            if m_h3:
                flush_current()
                num = int(m_h3.group(1))
                if num in seen_numbers:
                    raise ValueError(f"Duplicate prompt number in {path.name}: Prompt {num}")
                seen_numbers.add(num)
                current_num = num
                current_slug = (m_h3.group(2) or "").strip()
                current_title = line.lstrip("#").strip()
                continue

        if in_prompts_section and current_num is not None:
            current_lines.append(line)

    flush_current()

    if not in_prompts_section:
        raise ValueError(f"Missing '## Prompts' section in {path.name}")
    if not prompts:
        raise ValueError(f"No '### Prompt N — ...' entries found under '## Prompts' in {path.name}")

    return research_title, prompts


def load_completed_sections(output_path: Path) -> dict[str, str]:
    """Return {title: response_text} for runner sections whose final receipt has Finish reason: stop."""
    completed: dict[str, str] = {}
    if not output_path.is_file():
        return completed

    text = output_path.read_text(encoding="utf-8", errors="replace").replace("\r\n", "\n")
    parts = re.split(r"(?m)^##[ \t]+(?=[^\n]+\n\n- Model(?: key)?: )", text)
    for part in parts[1:]:
        nl = part.find("\n")
        if nl == -1:
            continue
        title = part[:nl].strip()
        receipt_idx = part.rfind("\n### Receipt\n")
        if receipt_idx == -1:
            continue
        receipt = part[receipt_idx:]
        if "- Finish reason: stop" not in receipt:
            continue
        resp_match = re.search(r"(?m)^### Response[ \t]*\n(.*)", part[:receipt_idx], re.S)
        if resp_match:
            body = resp_match.group(1).strip()
            if body:
                completed[title] = body
    return completed


def build_prompt_text(
    prompt: Prompt,
    prior_outputs: list[tuple[str, str]],
    use_chain: bool,
    max_prior_chars: int,
) -> str:
    if not use_chain or not prior_outputs:
        return prompt.body

    prior_blocks = []
    for p_title, p_text in prior_outputs:
        trimmed = (
            p_text
            if len(p_text) <= max_prior_chars
            else p_text[:max_prior_chars] + "\n...[truncated]..."
        )
        prior_blocks.append(f"### Prior Stage — {p_title}\n\n{trimmed}")

    return (
        f"{prompt.body}\n\n---\n\n"
        "## PRIOR STAGE OUTPUTS (for progressive derivation)\n\n"
        + "\n\n---\n\n".join(prior_blocks)
    )


def make_payload(
    config: dict,
    body: str,
    max_output_tokens: int,
    reasoning_effort: str,
) -> dict:
    params = copy.deepcopy(config["parameters"])
    if reasoning_effort:
        if config["provider"] == "openrouter":
            params["reasoning"] = {"effort": reasoning_effort}
        elif "reasoning_effort" in params or config["id"].startswith("moonshotai/"):
            params["reasoning_effort"] = reasoning_effort
    return {
        "model": config["id"],
        "messages": [{"role": "user", "content": body}],
        "max_tokens": max_output_tokens,
        "stream": True,
        **params,
    }


def load_env_files() -> None:
    from dotenv import load_dotenv

    for root in (HERE, *HERE.parents):
        for name in (".env", ".ENV"):
            env_file = root / name
            if env_file.is_file():
                load_dotenv(env_file, override=False)


def parse_cli_models_and_picks(
    parser: argparse.ArgumentParser,
    positionals: list[str],
    models_flag: str,
    available_numbers: list[int],
) -> tuple[list[str], list[int]]:
    raw_picks = list(positionals)
    if models_flag:
        if raw_picks and not raw_picks[0].isdigit():
            parser.error("Specify either a positional MODEL or --models, not both.")
        cli_models = [x.strip().upper() for x in models_flag.split(",") if x.strip()]
    elif raw_picks and not raw_picks[0].isdigit():
        cli_models = [raw_picks.pop(0).upper()]
    else:
        cli_models = [DEFAULT_MODEL]

    if not cli_models:
        parser.error("No models selected.")
    for m in cli_models:
        if m not in MODELS:
            parser.error(f"Unknown model {m!r}; use --models-list")

    picks: list[int] = []
    for tok in raw_picks:
        if not tok.isdigit():
            parser.error(f"Expected integer prompt number, got {tok!r}")
        picks.append(int(tok))

    if not picks:
        picks = list(available_numbers)
    else:
        valid = set(available_numbers)
        bad = [n for n in picks if n not in valid]
        if bad:
            parser.error(
                f"Unknown prompt number(s): {', '.join(map(str, bad))}. "
                f"Available in prompts.md: {', '.join(map(str, available_numbers))}"
            )

    return cli_models, picks


def main() -> int:
    configure_stdio()

    p = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("args", nargs="*", help="[MODEL] [PROMPT_NUMBER ...]")
    p.add_argument("--models", default="", help="Comma-separated model keys to try in fallback order.")
    p.add_argument("--models-list", action="store_true", help="Print all NVIDIA and OpenRouter model choices.")
    p.add_argument("--allow-paid", action="store_true", help="Authorize OpenRouter paid models.")
    p.add_argument("-o", "--output", type=Path, default=DEFAULT_OUTPUT, help="Output markdown path.")
    p.add_argument("--progressive", action="store_true", help="Chain prior completed prompt outputs into subsequent prompts.")
    p.add_argument("--max-prior-chars", type=int, default=20000, help="Per-stage char cap when chaining prior outputs.")
    p.add_argument("--resume", action="store_true", help="Skip prompts already marked Finish reason: stop in --output.")
    p.add_argument("--include-input", action="store_true", help="Write full assembled prompt body into --output.")
    p.add_argument("--reasoning-effort", choices=["low", "medium", "high", "max"], default="")
    p.add_argument("-l", "--list", action="store_true", help="List prompts parsed from prompts.md.")
    p.add_argument("-d", "--dry-run", action="store_true", help="Print request metadata without calling any API.")
    p.add_argument("--reset", action="store_true", help="Overwrite --output instead of appending.")
    p.add_argument("--timeout", type=int, default=3600, help="Read timeout in seconds.")
    p.add_argument("--max-output-tokens", type=int, default=None, help="Override model max_tokens.")
    a = p.parse_args()

    if a.models_list:
        print(f"{'KEY':<20} {'PROVIDER':<11} {'COST':<6} {'MAX_TOK':>7}  MODEL ID")
        for k, cfg in MODELS.items():
            print(f"{k:<20} {cfg['provider']:<11} {cfg['cost_class']:<6} {cfg['max_tokens']:>7}  {cfg['id']}")
        return 0

    if a.timeout <= 0:
        p.error("--timeout must be positive")
    if a.max_prior_chars <= 0:
        p.error("--max-prior-chars must be positive")

    try:
        research_title, prompts = parse_prompts(PROMPTS_FILE)
    except (FileNotFoundError, ValueError) as exc:
        p.error(str(exc))

    by_number = {pr.number: pr for pr in prompts}
    ordered_numbers = [pr.number for pr in prompts]

    cli_models, picks = parse_cli_models_and_picks(p, a.args, a.models, ordered_numbers)

    if a.list:
        print(f"# {research_title} ({PROMPTS_FILE.name})")
        for pr in prompts:
            status = f"{len(pr.body):,} chars" if pr.body else "EMPTY"
            print(f"  {pr.number:3}. {pr.title} [{status}]")
        return 0

    completed = {} if a.reset else load_completed_sections(a.output)
    outputs_by_num: dict[int, tuple[str, str]] = {
        pr.number: (pr.title, completed[pr.title])
        for pr in prompts
        if pr.title in completed
    }

    def prior_for(prompt_num: int) -> list[tuple[str, str]]:
        return [
            outputs_by_num[n]
            for n in ordered_numbers
            if n < prompt_num and n in outputs_by_num
        ]

    if a.dry_run:
        for num in picks:
            pr = by_number[num]
            if not pr.body:
                p.error(f"Prompt {num} ({pr.title}) has an empty body in {PROMPTS_FILE.name}")
            priors = prior_for(num)
            body = build_prompt_text(pr, priors, a.progressive, a.max_prior_chars)
            for mk in cli_models:
                cfg = MODELS[mk]
                tok_cap = a.max_output_tokens or cfg["max_tokens"]
                if not 0 < tok_cap <= cfg["max_tokens"]:
                    p.error(f"Invalid --max-output-tokens={tok_cap} for {mk} (1–{cfg['max_tokens']})")
                pl = make_payload(cfg, body, tok_cap, a.reasoning_effort)
                print(
                    json.dumps(
                        {
                            "research_title": research_title,
                            "input_file": str(PROMPTS_FILE),
                            "prompt_number": pr.number,
                            "title": pr.title,
                            "model_key": mk,
                            "provider": cfg["provider"],
                            "cost_class": cfg["cost_class"],
                            "url": cfg["url"],
                            "progressive": a.progressive,
                            "prior_stages_attached": [t for t, _ in priors] if a.progressive else [],
                            "body_chars": len(body),
                            "payload_meta": {k: v for k, v in pl.items() if k != "messages"},
                        },
                        ensure_ascii=False,
                        indent=2,
                    )
                )
        return 0

    import requests

    load_env_files()

    a.output.parent.mkdir(parents=True, exist_ok=True)
    if a.reset or not a.output.exists():
        a.output.write_text(
            f"# {research_title} — Responses\n\n- Input: `{PROMPTS_FILE.name}`\n",
            encoding="utf-8",
        )

    failures = 0
    total_selected = len(picks)
    for idx, num in enumerate(picks, 1):
        pr = by_number[num]
        title = pr.title

        if not pr.body:
            print(f"\n[{idx}/{total_selected}] ERROR: Prompt {num} ({title}) has an empty body.", file=sys.stderr)
            failures += 1
            continue

        if a.resume and title in completed:
            print(f"\n[{idx}/{total_selected}] SKIP (already completed): {title}", flush=True)
            outputs_by_num[num] = (title, completed[title])
            continue

        priors = prior_for(num)
        body = build_prompt_text(pr, priors, a.progressive, a.max_prior_chars)

        succeeded = False
        for mk in cli_models:
            cfg = MODELS[mk]
            if cfg["cost_class"] == "paid" and not a.allow_paid:
                print(f"REFUSED: {mk} ({cfg['id']}) is paid; pass --allow-paid to authorize.", file=sys.stderr)
                continue
            key = os.getenv(cfg["key_env"])
            if not key:
                print(f"REFUSED: {cfg['key_env']} not set for {mk}.", file=sys.stderr)
                continue
            tok_cap = a.max_output_tokens or cfg["max_tokens"]
            if not 0 < tok_cap <= cfg["max_tokens"]:
                print(
                    f"ERROR: --max-output-tokens={tok_cap} out of range for {mk} (1–{cfg['max_tokens']})",
                    file=sys.stderr,
                )
                continue

            headers = {"Authorization": f"Bearer {key}", "Accept": "text/event-stream"}
            if cfg["provider"] == "openrouter":
                headers["X-Title"] = "omega-nvidia-progressive"
            pl = make_payload(cfg, body, tok_cap, a.reasoning_effort)
            start = time.monotonic()
            print(f"\n[{idx}/{total_selected}] {mk} ({cfg['id']}, {len(body):,} chars) — {title}", flush=True)

            with a.output.open("a", encoding="utf-8") as f:
                f.write(
                    f"\n\n## {title}\n\n"
                    f"- Model key: `{mk}`\n"
                    f"- Model: `{cfg['id']}`\n"
                    f"- Provider: `{cfg['provider']}` ({cfg['cost_class']})\n"
                    f"- Request parameters: {json.dumps({k: v for k, v in pl.items() if k not in ('messages', 'model', 'stream')})}\n"
                    f"- Input chars: {len(body)}\n"
                )
                if a.progressive:
                    f.write(f"- Prior stages: {json.dumps([t for t, _ in priors])}\n")
                if a.include_input:
                    f.write(f"\n### Input\n\n{body}\n")
                f.write("\n### Response\n\n")
                f.flush()

                finish: str | None = None
                usage = None
                response_id: str | None = None
                done = False
                collected: list[str] = []

                try:
                    with requests.post(
                        cfg["url"],
                        headers=headers,
                        json=pl,
                        stream=True,
                        timeout=(30, a.timeout),
                    ) as r:
                        if not r.ok:
                            detail = r.text[:1000].strip()
                            raise RuntimeError(f"HTTP {r.status_code} {r.reason}: {detail}")
                        r.encoding = "utf-8"
                        for line in r.iter_lines(decode_unicode=True):
                            if not line or not line.startswith("data:"):
                                continue
                            data = line[5:].strip()
                            if not data:
                                continue
                            if data == "[DONE]":
                                done = True
                                break
                            try:
                                event = json.loads(data)
                            except json.JSONDecodeError:
                                continue
                            if event.get("error"):
                                raise RuntimeError(str(event["error"]))
                            response_id = event.get("id") or response_id
                            usage = event.get("usage") or usage
                            for choice in event.get("choices") or []:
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
                    full_response = "".join(collected).strip()
                    if finish == "stop" and full_response:
                        outputs_by_num[num] = (title, full_response)
                        completed[title] = full_response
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

    print(f"\nCompleted: {total_selected - failures}/{total_selected} | Output: {a.output.resolve()}")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
