
# PowerShell examples:
# 
#     # Execute all prompts using Ultra V2
#     python run.py --model ULTRA
# 
#     # Execute all prompts using Max
#     python run.py --model MAX
# 
#     # Execute only prompt 1
#     python run.py --model ULTRA 1
# 
#     # Execute prompts 1, 3 and 5
#     python run.py --model MAX 1 3 5
# 
#     # Short model switch
#     python run.py -m MAX 2
# 
#     # List available prompts without API calls
#     python run.py --list
# 
#     # Inspect exactly what will be sent
#     python run.py -m ULTRA 1 --dry-run
# 
#     # Use another input file
#     python run.py -m MAX --input research.md
# 
#     # Use another output file
#     python run.py -m ULTRA --output ultra_results.md
# 
#     # Start with a clean output file
#     python run.py -m MAX --reset
# 
#     # Display help
#     python run.py --help

# Dependencies:
# 
#     pip install openai python-dotenv

# Credentials:

#    Repository-root .ENV containing:
#        FUGU_BASE_URL
#        FUGU_API_KEY
#        FUGU_MODEL      (optional)

# Each prompt is an independent API request.
# No accumulated history or additional context is transmitted.

import argparse
import os
import re
import sys
import threading
import time

from pathlib import Path
from dotenv import load_dotenv
from openai import OpenAI


# ============================================================
# COMMAND-LINE SWITCHES
# ============================================================

MODELS = {
    "MAX": "fugu-max-v1.0",
    "ULTRA": "fugu-ultra-v2.0",
}

parser = argparse.ArgumentParser(
    description="Standalone Fugu research prompt runner",
    epilog=__doc__,
    formatter_class=argparse.RawDescriptionHelpFormatter,
)

parser.add_argument(
    "picks",
    nargs="*",
    type=int,
    help="Prompt numbers to execute; default: all",
)

parser.add_argument(
    "-m", "--model",
    type=str.upper,
    choices=MODELS.keys(),
    help="MAX or ULTRA; default: FUGU_MODEL or ULTRA",
)

parser.add_argument(
    "-i", "--input",
    type=Path,
    default=Path("prompts.md"),
    help="Input Markdown file",
)

parser.add_argument(
    "-o", "--output",
    type=Path,
    default=Path("output.md"),
    help="Output Markdown file",
)

parser.add_argument(
    "-l", "--list",
    action="store_true",
    help="List prompts without making API calls",
)

parser.add_argument(
    "-d", "--dry-run",
    action="store_true",
    help="Display exact API inputs without executing",
)

parser.add_argument(
    "--reset",
    action="store_true",
    help="Overwrite output instead of appending",
)

parser.add_argument(
    "--timeout",
    type=int,
    default=3600,
    help="API timeout in seconds",
)

parser.add_argument(
    "--max-output-tokens",
    type=int,
    default=None,
    help="Optional maximum output-token budget",
)

args = parser.parse_args()


# ============================================================
# LOAD PROMPTS
# ============================================================

src = args.input.read_text(encoding="utf-8-sig")

# Accept either:
# ## Prompts
# ## EXECUTE THESE QUERIES

section = re.search(
    r"^##[ \t]+(?:Prompts|Execute These Queries)[ \t]*\n"
    r"(.*?)(?=^#{1,2}[ \t]|\Z)",
    src,
    re.MULTILINE | re.DOTALL | re.IGNORECASE,
)

if not section:
    raise RuntimeError(
        "Missing ## Prompts or ## EXECUTE THESE QUERIES"
    )

prompts = []

for title, body in re.findall(
    r"^###[ \t]+([^\n]+)\n"
    r"(.*?)(?=^###[ \t]|\Z)",
    section.group(1),
    re.MULTILINE | re.DOTALL,
):
    # Remove trailing Markdown separators.
    body = re.sub(
        r"(?:\n[ \t]*---[ \t]*)+\s*$",
        "",
        body.strip(),
    ).strip()

    if body:
        prompts.append((title.strip(), body))

if not prompts:
    raise RuntimeError("No prompts found")

picks = args.picks or list(range(1, len(prompts) + 1))

if any(i < 1 or i > len(prompts) for i in picks):
    parser.error(f"Prompt index must be 1-{len(prompts)}")

if args.max_output_tokens is not None:
    if args.max_output_tokens <= 0:
        parser.error("--max-output-tokens must be positive")

if args.timeout <= 0:
    parser.error("--timeout must be positive")


# ============================================================
# LIST PROMPTS — NO API CALLS
# ============================================================

if args.list:
    for i, (title, prompt) in enumerate(prompts, 1):
        print(f"{i:3}. {title} [{len(prompt):,} chars]")

    raise SystemExit(0)


# ============================================================
# DRY RUN — NO API CALLS
# ============================================================

if args.dry_run:
    for i in picks:
        title, prompt = prompts[i - 1]

        print(f"\n{'=' * 60}")
        print(f"{title} | {len(prompt):,} characters")
        print(f"{'=' * 60}\n")
        print(prompt)

    raise SystemExit(0)


# ============================================================
# REPOSITORY ROOT AND CREDENTIALS
# ============================================================

ROOT = next(
    (
        p for p in (Path.cwd(), *Path.cwd().parents)
        if (p / ".git").exists()
    ),
    None,
)

if ROOT is None:
    raise RuntimeError("Repository root not found")

ENV = ROOT / ".ENV"

if not ENV.is_file():
    raise RuntimeError(f"Missing environment file: {ENV}")

load_dotenv(ENV)

MODEL = (
    MODELS[args.model]
    if args.model
    else os.getenv("FUGU_MODEL", MODELS["ULTRA"])
)

MODEL = MODELS.get(MODEL.upper(), MODEL)

base = os.environ["FUGU_BASE_URL"].rstrip("/")

if not base.endswith("/v1"):
    base += "/v1"

client = OpenAI(
    api_key=os.environ["FUGU_API_KEY"],
    base_url=base,
    timeout=args.timeout,
    max_retries=0,
)


# ============================================================
# OUTPUT INITIALIZATION
# ============================================================

out = args.output
out.parent.mkdir(parents=True, exist_ok=True)

if args.reset or not out.exists():
    out.write_text(
        "# Research Responses\n",
        encoding="utf-8",
    )

print(f"\nModel:      {MODEL}")
print(f"Input:      {args.input.resolve()}")
print(f"Output:     {out.resolve()}")
print(f"Repository: {ROOT}")
print(f"Prompts:    {picks}")
print(f"Timeout:    {args.timeout}s")
print(f"Output cap: {args.max_output_tokens or 'Provider default'}")

# ============================================================
# ELAPSED TIME / HEARTBEAT
# ============================================================

HEARTBEAT_SECONDS = 15


def format_elapsed(seconds):
    seconds = int(seconds)
    hours, remainder = divmod(seconds, 3600)
    minutes, seconds = divmod(remainder, 60)

    return f"{hours:02d}:{minutes:02d}:{seconds:02d}"


def heartbeat(stop_event, prompt_start, session_start, prompt_index):
    while not stop_event.wait(HEARTBEAT_SECONDS):
        now = time.monotonic()

        prompt_elapsed = format_elapsed(now - prompt_start)
        total_elapsed = format_elapsed(now - session_start)

        print(
            f"\n[TIMER] Prompt {prompt_index} | "
            f"Elapsed: {prompt_elapsed} | "
            f"Total: {total_elapsed} | Running...",
            file=sys.stderr,
            flush=True,
        )

# ============================================================
# EXECUTE INDEPENDENT PROMPTS
# ============================================================

failures = 0

for i in picks:
    title, prompt = prompts[i - 1]
    start = time.monotonic()

    print(
        f"\n[{i}/{len(prompts)}] {MODEL} — {title}"
        f" [{len(prompt):,} chars]\n",
        flush=True,
    )

    request = {
        "model": MODEL,
        "input": prompt,
    }

    if args.max_output_tokens is not None:
        request["max_output_tokens"] = args.max_output_tokens

    try:
        with out.open("a", encoding="utf-8") as f:

            f.write(
                f"\n\n## {title}\n\n"
                f"- Model: `{MODEL}`\n"
                f"- Input characters: {len(prompt)}\n\n"
                f"### Input\n\n{prompt}\n\n"
                f"### Response\n\n"
            )
            f.flush()

            with client.responses.stream(**request) as stream:

                for event in stream:
                    if event.type == "response.output_text.delta":
                        print(event.delta, end="", flush=True)
                        f.write(event.delta)
                        f.flush()

                response = stream.get_final_response()

            elapsed = time.monotonic() - start

            f.write(
                f"\n\n### Receipt\n\n"
                f"- Response ID: {response.id}\n"
                f"- Status: {response.status}\n"
                f"- Duration: {elapsed:.1f}s\n"
                f"- Usage: {response.usage}\n"
            )

        print(
            f"\n\n{response.status}: {elapsed:.1f}s",
            flush=True,
        )

        if response.status != "completed":
            failures += 1

    except KeyboardInterrupt:
        print("\nInterrupted. Partial output preserved.")

        with out.open("a", encoding="utf-8") as f:
            f.write("\n\n**INTERRUPTED**\n")

        raise SystemExit(130)

    except Exception as exc:
        failures += 1
        elapsed = time.monotonic() - start

        print(f"\nERROR: {exc}", flush=True)

        with out.open("a", encoding="utf-8") as f:
            f.write(
                f"\n\n**FAILED:** {exc}\n"
                f"\nDuration: {elapsed:.1f}s\n"
            )


# ============================================================
# SUMMARY
# ============================================================

print(f"\n{'=' * 60}")
print(f"Completed: {len(picks) - failures}/{len(picks)}")
print(f"Failures:  {failures}")
print(f"Output:    {out.resolve()}")

"""
FUGU STANDALONE PROMPT RUNNER

PowerShell examples:

    # Execute all prompts using Ultra V2
    python run.py --model ULTRA

    # Execute all prompts using Max
    python run.py --model MAX

    # Execute only prompt 1
    python run.py --model ULTRA 1

    # Execute prompts 1, 3 and 5
    python run.py --model MAX 1 3 5

    # Short model switch
    python run.py -m MAX 2

    # List available prompts without API calls
    python run.py --list

    # Inspect exactly what will be sent
    python run.py -m ULTRA 1 --dry-run

    # Use another input file
    python run.py -m MAX --input research.md

    # Use another output file
    python run.py -m ULTRA --output ultra_results.md

    # Start with a clean output file
    python run.py -m MAX --reset

    # Display help
    python run.py --help

Dependencies:

    pip install openai python-dotenv

Credentials:

    Repository-root .ENV containing:
        FUGU_BASE_URL
        FUGU_API_KEY
        FUGU_MODEL      (optional)

Each prompt is an independent API request.
No accumulated history or additional context is transmitted.
"""

import argparse
import os
import re
import sys
import threading
import time

from pathlib import Path
from dotenv import load_dotenv
from openai import OpenAI


# ============================================================
# COMMAND-LINE SWITCHES
# ============================================================

MODELS = {
    "MAX": "fugu-max-v1.0",
    "ULTRA": "fugu-ultra-v2.0",
}

parser = argparse.ArgumentParser(
    description="Standalone Fugu research prompt runner",
    epilog=__doc__,
    formatter_class=argparse.RawDescriptionHelpFormatter,
)

parser.add_argument(
    "picks",
    nargs="*",
    type=int,
    help="Prompt numbers to execute; default: all",
)

parser.add_argument(
    "-m", "--model",
    type=str.upper,
    choices=MODELS.keys(),
    help="MAX or ULTRA; default: FUGU_MODEL or ULTRA",
)

parser.add_argument(
    "-i", "--input",
    type=Path,
    default=Path("prompts.md"),
    help="Input Markdown file",
)

parser.add_argument(
    "-o", "--output",
    type=Path,
    default=Path("output.md"),
    help="Output Markdown file",
)

parser.add_argument(
    "-l", "--list",
    action="store_true",
    help="List prompts without making API calls",
)

parser.add_argument(
    "-d", "--dry-run",
    action="store_true",
    help="Display exact API inputs without executing",
)

parser.add_argument(
    "--reset",
    action="store_true",
    help="Overwrite output instead of appending",
)

parser.add_argument(
    "--timeout",
    type=int,
    default=3600,
    help="API timeout in seconds",
)

parser.add_argument(
    "--max-output-tokens",
    type=int,
    default=None,
    help="Optional maximum output-token budget",
)

args = parser.parse_args()


# ============================================================
# LOAD PROMPTS
# ============================================================

src = args.input.read_text(encoding="utf-8-sig")

# Accept either:
# ## Prompts
# ## EXECUTE THESE QUERIES

section = re.search(
    r"^##[ \t]+(?:Prompts|Execute These Queries)[ \t]*\n"
    r"(.*?)(?=^#{1,2}[ \t]|\Z)",
    src,
    re.MULTILINE | re.DOTALL | re.IGNORECASE,
)

if not section:
    raise RuntimeError(
        "Missing ## Prompts or ## EXECUTE THESE QUERIES"
    )

prompts = []

for title, body in re.findall(
    r"^###[ \t]+([^\n]+)\n"
    r"(.*?)(?=^###[ \t]|\Z)",
    section.group(1),
    re.MULTILINE | re.DOTALL,
):
    # Remove trailing Markdown separators.
    body = re.sub(
        r"(?:\n[ \t]*---[ \t]*)+\s*$",
        "",
        body.strip(),
    ).strip()

    if body:
        prompts.append((title.strip(), body))

if not prompts:
    raise RuntimeError("No prompts found")

picks = args.picks or list(range(1, len(prompts) + 1))

if any(i < 1 or i > len(prompts) for i in picks):
    parser.error(f"Prompt index must be 1-{len(prompts)}")

if args.max_output_tokens is not None:
    if args.max_output_tokens <= 0:
        parser.error("--max-output-tokens must be positive")

if args.timeout <= 0:
    parser.error("--timeout must be positive")


# ============================================================
# LIST PROMPTS — NO API CALLS
# ============================================================

if args.list:
    for i, (title, prompt) in enumerate(prompts, 1):
        print(f"{i:3}. {title} [{len(prompt):,} chars]")

    raise SystemExit(0)


# ============================================================
# DRY RUN — NO API CALLS
# ============================================================

if args.dry_run:
    for i in picks:
        title, prompt = prompts[i - 1]

        print(f"\n{'=' * 60}")
        print(f"{title} | {len(prompt):,} characters")
        print(f"{'=' * 60}\n")
        print(prompt)

    raise SystemExit(0)


# ============================================================
# REPOSITORY ROOT AND CREDENTIALS
# ============================================================

ROOT = next(
    (
        p for p in (Path.cwd(), *Path.cwd().parents)
        if (p / ".git").exists()
    ),
    None,
)

if ROOT is None:
    raise RuntimeError("Repository root not found")

ENV = ROOT / ".ENV"

if not ENV.is_file():
    raise RuntimeError(f"Missing environment file: {ENV}")

load_dotenv(ENV)

MODEL = (
    MODELS[args.model]
    if args.model
    else os.getenv("FUGU_MODEL", MODELS["ULTRA"])
)

MODEL = MODELS.get(MODEL.upper(), MODEL)

base = os.environ["FUGU_BASE_URL"].rstrip("/")

if not base.endswith("/v1"):
    base += "/v1"

client = OpenAI(
    api_key=os.environ["FUGU_API_KEY"],
    base_url=base,
    timeout=args.timeout,
    max_retries=0,
)


# ============================================================
# OUTPUT INITIALIZATION
# ============================================================

out = args.output
out.parent.mkdir(parents=True, exist_ok=True)

if args.reset or not out.exists():
    out.write_text(
        "# Research Responses\n",
        encoding="utf-8",
    )

print(f"\nModel:      {MODEL}")
print(f"Input:      {args.input.resolve()}")
print(f"Output:     {out.resolve()}")
print(f"Repository: {ROOT}")
print(f"Prompts:    {picks}")
print(f"Timeout:    {args.timeout}s")
print(f"Output cap: {args.max_output_tokens or 'Provider default'}")

# ============================================================
# ELAPSED TIME / HEARTBEAT
# ============================================================

HEARTBEAT_SECONDS = 15


def format_elapsed(seconds):
    seconds = int(seconds)
    hours, remainder = divmod(seconds, 3600)
    minutes, seconds = divmod(remainder, 60)

    return f"{hours:02d}:{minutes:02d}:{seconds:02d}"


def heartbeat(stop_event, prompt_start, session_start, prompt_index):
    while not stop_event.wait(HEARTBEAT_SECONDS):
        now = time.monotonic()

        prompt_elapsed = format_elapsed(now - prompt_start)
        total_elapsed = format_elapsed(now - session_start)

        print(
            f"\n[TIMER] Prompt {prompt_index} | "
            f"Elapsed: {prompt_elapsed} | "
            f"Total: {total_elapsed} | Running...",
            file=sys.stderr,
            flush=True,
        )

# ============================================================
# EXECUTE INDEPENDENT PROMPTS
# ============================================================

failures = 0

for i in picks:
    title, prompt = prompts[i - 1]
    start = time.monotonic()

    print(
        f"\n[{i}/{len(prompts)}] {MODEL} — {title}"
        f" [{len(prompt):,} chars]\n",
        flush=True,
    )

    request = {
        "model": MODEL,
        "input": prompt,
    }

    if args.max_output_tokens is not None:
        request["max_output_tokens"] = args.max_output_tokens

    try:
        with out.open("a", encoding="utf-8") as f:

            f.write(
                f"\n\n## {title}\n\n"
                f"- Model: `{MODEL}`\n"
                f"- Input characters: {len(prompt)}\n\n"
                f"### Input\n\n{prompt}\n\n"
                f"### Response\n\n"
            )
            f.flush()

            with client.responses.stream(**request) as stream:

                for event in stream:
                    if event.type == "response.output_text.delta":
                        print(event.delta, end="", flush=True)
                        f.write(event.delta)
                        f.flush()

                response = stream.get_final_response()

            elapsed = time.monotonic() - start

            f.write(
                f"\n\n### Receipt\n\n"
                f"- Response ID: {response.id}\n"
                f"- Status: {response.status}\n"
                f"- Duration: {elapsed:.1f}s\n"
                f"- Usage: {response.usage}\n"
            )

        print(
            f"\n\n{response.status}: {elapsed:.1f}s",
            flush=True,
        )

        if response.status != "completed":
            failures += 1

    except KeyboardInterrupt:
        print("\nInterrupted. Partial output preserved.")

        with out.open("a", encoding="utf-8") as f:
            f.write("\n\n**INTERRUPTED**\n")

        raise SystemExit(130)

    except Exception as exc:
        failures += 1
        elapsed = time.monotonic() - start

        print(f"\nERROR: {exc}", flush=True)

        with out.open("a", encoding="utf-8") as f:
            f.write(
                f"\n\n**FAILED:** {exc}\n"
                f"\nDuration: {elapsed:.1f}s\n"
            )


# ============================================================
# SUMMARY
# ============================================================

print(f"\n{'=' * 60}")
print(f"Completed: {len(picks) - failures}/{len(picks)}")
print(f"Failures:  {failures}")
print(f"Output:    {out.resolve()}")

raise SystemExit(1 if failures else 0)