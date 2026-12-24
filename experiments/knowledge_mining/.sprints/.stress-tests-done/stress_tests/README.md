# Stress tests — Monkey script & pipeline verification

Short, runnable questions used to:

- **Stress the system** without expecting it to break (e.g. first-year calculus).
- **Track lower-tier LLMs** — confirm Monkey, Jester, and any cheaper models are doing their job.
- **Tease out diamonds** — answers that survive Jester and compress cleanly are candidates for curriculum / crystallizer.

## Format

Each test is a markdown file with optional YAML frontmatter:

- `id`, `title`, `tier`, `topic`, `probe`, `expected` (for scripts).
- Question body (for humans and prompts).
- Plain-text version for APIs.
- Expected answer and pass/fail criteria.
- “How to run” (Diamond Press, education pipeline, or manual).

## Index

| Id   | Title                          | Tier              | Topic   |
|------|--------------------------------|-------------------|---------|
| 001  | Polynomial limits at ±∞       | first_year_calculus | limits |

## Running

### Python script (Diamond Press)

From repo root: `python scripts/run_stress_test.py 001 --no-run` | `001 --dry-run` | `001` (live). Use `--dry-run-model "local-500M-2.5GB"` to label which model would run (non-hallucinatable). Prints phase_history including `model_used` per phase.

### Manual

- **Single question:** Open the `.md` file; copy “Question” or “Plain-text version” into your pipeline’s task/prompt; compare output to “Expected answer” and “Pass/fail criteria”.
- **Automation (future):** Script can read frontmatter, send plain-text to pipeline, and check output against `expected` and criteria.
