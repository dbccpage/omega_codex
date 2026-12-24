--- yaml
title: ooutwire_master_run_everything_scripts_document
file_name: ooutwire_master_run_everything_scripts_document.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/.000/ooutwire_master_run_everything_scripts_document.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# 🔧 ooutwire — Master Run-Everything Scripts Document

> **One document. Every command you need.** Copy-paste into PowerShell from the repo root:
> `C:\Users\a343o\source\repos\anomalon`


---

## NEW ENTRIES OOUTWIRE MADE MANUALLY THAT NEED TO BE INTEGRATED INTO THIS DOCUMENT
"C:\Users\a343o\source\repos\anomalon\anomalon_kernel\application\services\omega_impulse.py"


scripts/add_sovereign_headers.py - supports --dry-run, --group=<name>

python scripts/build_lambda_taxonomy.py

**External Knowledge Parser**
# Print extracted text to terminal
python anomalon_kernel/application/services/external_knowledge_parser.py paper.pdf
# Save to a file
python anomalon_kernel/application/services/external_knowledge_parser.py paper.pdf -o paper.md
# HTML works too
python anomalon_kernel/application/services/external_knowledge_parser.py page.html -o page.md
# Old batch mode still works (backward compatible)
python anomalon_kernel/application/services/external_knowledge_parser.py --batch

---

. The Theoretical Fix (API Plumbing)
To run the full plumbing from a prompt file, use the following sequence:

A. Translation Layer
Translate raw prompts into theoretic specifications.

Tool: anomalon_kernel.omega_py.prompt_theoretic_translator
Function: translate_prompt_file_to_theoretic(input_path, output_path)

---

"""Omega Impulse: the curiosity drive at the apex of the autopoietic ladder.

Sits above Rust, above Python. Looks at the Lambda Registry's gaps,
searches the world for novel problems in those domains, and synthesizes
prompts for the Diamond Press to generate new morphisms.

The loop:
  Registry gaps → World search → Prompt synthesis → Diamond Press →
  Curator → Registry → (detect new gaps) → ...

This is the structural coupling between the system and its environment.
The system doesn't "want" to learn — it simply IS the process that
fills gaps when they exist. The impulse is the gap.

Usage:
  python -m anomalon_kernel.application.services.omega_impulse
  python -m anomalon_kernel.application.services.omega_impulse --max-prompts 5
  python -m anomalon_kernel.application.services.omega_impulse --dry-run
"""

---
Created 
scripts/build_lambda_taxonomy.py
 — a scanner that reads all 10 scattered sources and generates one canonical JSON at  .codex/lambda_taxonomy.json


## Table of Contents

1. [AI Coding Assistants](#ai-coding-assistants)
2. [Ollama (Local LLMs)](#ollama-local-llms)
3. [GPU & Hardware](#gpu--hardware)
4. [Git & GitHub](#git--github)
5. [Rust — Build & Check](#rust--build--check)
6. [Python — Knowledge Pipeline](#python--knowledge-pipeline)
7. [Python — Omega Engine](#python--omega-engine)
8. [Python — Governance & Auditing](#python--governance--auditing)
9. [Python — Stress Testing](#python--stress-testing)
10. [Python — Evolution System](#python--evolution-system)
11. [PowerShell — Repo Utilities](#powershell--repo-utilities)

---

## AI Coding Assistants

### Claude Code

```powershell
# Standard launch
claude --dangerously-skip-permissions

# Force Opus model
claude --model claude-opus-4-6 --dangerously-skip-permissions

```

### NotebookLM MCP Integration

Notebook ID: `44e92c11-8808-4142-87ed-cc73065e4d80`
<https://notebooklm.google.com/notebook/44e92c11-8808-4142-87ed-cc73065e4d80>

The MCP server `notebooklm` is installed in local Claude Code config. Starts via
`npx notebooklm-mcp@latest` on new sessions. First use requires Google account
browser auth (use a dedicated account, not primary).

Sources:

- <https://github.com/PleasePrompto/notebooklm-mcp>
- <https://github.com/jacob-bd/notebooklm-mcp-cli>

---

## Ollama (Local LLMs)

### Models On My Machine

| Model | Size |
|-------|------|
| codegemma:2b | 2B |
| llama3.2:latest | 3B |
| qwen2.5:0.5b | 0.5B |
| gemma3:1b | 1B |
| gemma3:4b | 4B |
| gemma3:12b | 12B |
| gemma3:27b | 27B |

```powershell
# Check what's loaded in VRAM right now
ollama ps

# List all downloaded models
ollama list

# Pull a new model
ollama pull gemma3
ollama pull nomic-embed-text

# Load / interact with a model
ollama run codegemma:2b
ollama run llama3.2:latest
ollama run qwen2.5:0.5b
ollama run gemma3:27b
```

---

## GPU & Hardware

```powershell
# Check GPU status and VRAM usage
nvidia-smi

# Force specific GPU (if multi-GPU)
$env:CUDA_VISIBLE_DEVICES = "0"
```

---

## Git & GitHub

### Daily Sync Workflow

After a PR is merged and the remote branch deleted:

```powershell
# Fetch, prune stale remotes, switch to main, pull latest
git fetch --prune origin
git checkout main
git pull origin main

# Delete all merged local branches (cleanup)
git branch --merged main | Select-String -NotMatch '^\*' | ForEach-Object { $_.Line.Trim() } | ForEach-Object { git branch -d $_ }

# Verify: should show only * main
git branch -v
```

### New Feature Branch

```powershell
git checkout -b feat/your-feature-name
# ... make changes ...
git add -A
git commit -m "feat: description of changes"
git push origin feat/your-feature-name

# Create PR via GitHub CLI
gh pr create --title "feat: title" --body "Description" --base main
```

### Quick Status Check

```powershell
git status --short
git log --oneline -10
```

---

## Rust — Build & Check

All Rust commands run from `anomalon_kernel/omega_core/`.

```powershell
# Required env var for PyO3 builds
$env:PYO3_USE_ABI3_FORWARD_COMPATIBILITY = "1"

# Type-check only (fast, no linking)
cargo check

# Full build
cargo build

# Run tests (NOTE: tests that link PyO3 will fail with STATUS_DLL_NOT_FOUND
# outside a Python process — this is expected, not a bug)
cargo test --lib

# Run the Governance Checker binary
cargo run --bin governance_checker -- --registry "..\..\.intelligence\.knowledge\.hardened_lambdas\lambda_registry.jsonl" --adjacency "..\..\.codex\lookup\lambda_adjacency_graph.json"

# Run the Reactor
cargo run --bin run_reactor

# Run the Conformal engine
cargo run --bin run_conformal
```

---

## Python — Knowledge Pipeline

### Internal Knowledge Pipeline Pre-Parser

python -m anomalon_kernel.application.services.prep_normalizer

python -m anomalon_kernel.application.services.prep_normalizer --dry-run

python -m anomalon_kernel.application.services.prep_normalizer --file path/to/file.json

### External Knowledge Parser (design_rules_document_v000 §4)

Walks `.cognition/.external_knowledge_raw_data_source/` and converts every parseable file
(`.md`, `.txt`, `.html`, `.sql`, `.csv`, `.py`, `.xml`, `.pdf`) into JSONL entries stored in
`.intelligence/.knowledge/.external_knowledge/`. **Files that cannot be parsed are deleted.**
Output is one JSONL file per domain (e.g. `ext_programming_sql.jsonl`).

```powershell
# Dry run — preview what gets parsed/deleted, no files changed
python -m anomalon_kernel.application.services.external_knowledge_parser --dry-run

# Full run — parse, write JSONL, delete unparseable files
python -m anomalon_kernel.application.services.external_knowledge_parser

# Quiet mode — suppress per-file output
python -m anomalon_kernel.application.services.external_knowledge_parser --quiet
```

### Consolidate Intelligence

Merges individual JSONL files from `.intelligence/.knowledge/.external_knowledge/` into
the combined universal basis vectors.

```powershell
python scripts/consolidate_intelligence.py
python scripts/consolidate_universal_basis.py
```

### Crystallize Cognition

Converts raw cognition data into crystallized vectors for the knowledge graph.

```powershell
python scripts/crystallize_cognition.py
python scripts/crystallize_registry.py
```

---

## Python — Omega Engine

### Parse a Problem Set

Runs the Omega Engine perception layer on a problem file, outputting the category-theory
representation.

```powershell
python -m anomalon_kernel.application.engines.python.omega_engine perceive `
  --file "anomalon_kernel\.cognition\.anomalon_problem_sets\problem_000000001_causal_set_theory.md" `
  --json
```

### Run the Omega Engine

```powershell
python scripts/run_omega.py
```

### Run the Librarian

```powershell
python scripts/run_librarian.py
```

---

## Python — Governance & Auditing

### Python Governance Checker

Validates `lambda_registry.jsonl` and `lambda_adjacency_graph.json` against Meta9 rules.
Safe to run — does NOT mutate anything.

```powershell
python -m anomalon_kernel.domain.lambdas.governance_checker `
  --registry "anomalon_kernel\.intelligence\.knowledge\.hardened_lambdas\lambda_registry.jsonl" `
  --adjacency "anomalon_kernel\.codex\lookup\lambda_adjacency_graph.json"

# Write report to file
python -m anomalon_kernel.domain.lambdas.governance_checker `
  --registry "anomalon_kernel\.intelligence\.knowledge\.hardened_lambdas\lambda_registry.jsonl" `
  --adjacency "anomalon_kernel\.codex\lookup\lambda_adjacency_graph.json" `
  --out governance_report.json
```

---

## Python — Stress Testing

Run a stress test through the Diamond Press (Monkey → Jester → Sentinel → Audit).

```powershell
# Run test 001 (live: Kernel + Anthropic)
python scripts/run_stress_test.py 001

# Mock invoker, no API calls
python scripts/run_stress_test.py 001 --dry-run

# Label dry-run with a specific model
python scripts/run_stress_test.py 001 --dry-run --dry-run-model "local-500M-2.5GB"

# Run by path
python scripts/run_stress_test.py path/to/test.md
```

### Stress Test Format

Each test is a markdown file with optional YAML frontmatter:
`id`, `title`, `tier`, `topic`, `probe`, `expected`.

| Id  | Title                    | Tier                | Topic  |
|-----|--------------------------|---------------------|--------|
| 001 | Polynomial limits at ±∞ | first_year_calculus | limits |

---

## Python — Evolution System

### Self-Evolution Hyper Meta Scan

```powershell
# Inspect assembled context (no LLM call, no cost)
python engines/evolution/hyper_meta_prompts/driver.py --dry-run -v

# Run one round
python engines/evolution/hyper_meta_prompts/driver.py --max-rounds 1

# Full recursive loop with Opus
python engines/evolution/hyper_meta_prompts/driver.py --model claude-opus-4-20250514

# Resume from round 3
python engines/evolution/hyper_meta_prompts/driver.py --start-round 3
```

---

## PowerShell — Repo Utilities

### Export All Files to CSV

```powershell
# Git-tracked files only (with size + modification time)
git -C "C:\Users\a343o\source\repos\anomalon" ls-files |
  ForEach-Object {
    $item = Get-Item (Join-Path "C:\Users\a343o\source\repos\anomalon" $_) -ErrorAction SilentlyContinue
    if ($item) { [PSCustomObject]@{ Path = $_; Size = $item.Length; Modified = $item.LastWriteTime } }
  } | Export-Csv "anomalon_file_list.csv" -NoTypeInformation
```

```powershell
# All files (excluding .venv, .git, node_modules, __pycache__)
Get-ChildItem -Path "C:\Users\a343o\source\repos\anomalon" -Recurse -File -ErrorAction SilentlyContinue -Exclude "*.pyc" |
  Where-Object { $_.FullName -notmatch '\\(\.venv|\.git|node_modules|__pycache__)\\' } |
  Export-Csv -Path "anomalon_file_list.csv" -NoTypeInformation
```

### Count Files by Extension in a Directory

```powershell
Get-ChildItem -Recurse -File "path\to\directory" |
  Group-Object Extension |
  Sort-Object Count -Descending |
  Format-Table Count, Name -AutoSize
```

---

## Key Directory Map (design_rules_document_v000)

| Directory | Purpose |
|-----------|---------|
| `.intelligence/.knowledge/` | All JSONL training data |
| `.intelligence/.knowledge/.hardened_lambdas/` | `lambda_registry.jsonl` + `hardened_lambdas.jsonl` |
| `.intelligence/.knowledge/.universal_basis/` | `universal_basis.jsonl` + per-domain basis files |
| `.intelligence/.knowledge/.external_knowledge/` | Parsed external knowledge JSONL |
| `.intelligence/.knowledge/.promoted_prompts/.prompt_cache/` | `curator_journal.jsonl`, `prompt_fitness.jsonl`, `hardened_prompt_cache.jsonl` |
| `.intelligence/.promoted_prompts/` | Promoted prompt morphisms |
| `.cognition/.external_knowledge_raw_data_source/` | Raw files to be parsed (your uploads go here) |
| `.cognition/.internal_kernel_knowledge_raw_data_source/` | Kernel-generated knowledge files |
| `.vault/.forge_transcripts/` | ALL transcripts (Omega Engine, Retinue, Curator) |
| `.vault/.ooutwire/.000/` | Design rules and this document |
