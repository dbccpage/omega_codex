--- yaml
title: ooutwire_master_run_everything_scripts_document
file_name: ooutwire_master_run_everything_scripts_document.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/ooutwire_master_run_everything_scripts_document.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# ooutwire_master_run_everything_scripts_document.md

## Claude Code

- claude --dangerously-skip-permissions

- claude --model claude-opus-4-6 --dangerously-skip-permissions

@notebooklm-mcp "44e92c11-8808-4142-87ed-cc73065e4d80"
https://notebooklm.google.com/notebook/44e92c11-8808-4142-87ed-cc73065e4d80

### NotebookLM with Claude Code

**Installed** 
The MCP server notebooklm has been added to your local Claude Code config. It will start via npx notebooklm-mcp@latest when you begin a new session.

On first use it will need browser authentication with your Google account to access NotebookLM. The project recommends using a dedicated Google account
rather than your primary one, since it automates browser interactions.

Sources:
- https://github.com/PleasePrompto/notebooklm-mcp
- https://github.com/jacob-bd/notebooklm-mcp-cli
- https://agentnativedev.medium.com/automate-google-notebooklm-from-your-ai-agent-with-notebooklm-mcp-3c513a37396a
  
  
## OLLAMA
**Pull Models**
ollama pull gemma3

**What Models Currently Loaded**
ollama ps

**Models On My Machine**
ollama list

- codegemma:2b
- llama3.2:latest
- qwen2.5:0.5b 
- gemma3:1b  
- gemma3:4b  
- gemma3:12b
- gemma3:27b

** Load Model**
ollama run llama3.2:latest
ollama run qwen2.5:0.5b 
gemma3:1b  
gemma3:4b  
gemma3:12b
gemma3:27b
ollama pull nomic-embed-text
ollama run codegemma:2b

nvidia-smi
set CUDA_VISIBLE_DEVICES=0

model_router.py - entry point to the Diamond Press

## Powershell
**Get All Directories and Files**
- Run this directly in PowerShell (not through bash):

  git -C "C:\Users\a343o\source\repos\anomalon" ls-files |
    ForEach-Object {
      $item = Get-Item (Join-Path "C:\Users\a343o\source\repos\anomalon" $_) -ErrorAction SilentlyContinue
      if ($item) { [PSCustomObject]@{ Path = $_; Size = $item.Length; Modified = $item.LastWriteTime } }
    } | Export-Csv "C:\Users\a343o\source\repos\anomalon\anomalon_file_list.csv" -NoTypeInformation

- or...

  Get-ChildItem -Path "C:\Users\a343o\source\repos\anomalon" -Recurse -File -ErrorAction SilentlyContinue -Exclude "*.pyc" |
    Where-Object { $_.FullName -notmatch '\\(\.venv|\.git|node_modules|__pycache__)\\' } |
    Export-Csv -Path "C:\Users\a343o\source\repos\anomalon\anomalon_file_list.csv" -NoTypeInformation

### Omega Engine Parser Prompt into Category Theory Version of Prompt
python -m anomalon_kernel.application.engines.python.omega_engine perceive --file "C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.cognition\.anomalon_problem_sets\problem_000000001_causal_set_theory.md" --json

## Git and GitHub


## Run the System Self-Evolution Hyper Meta Scan

### Inspect what context gets assembled (no LLM call, no cost)
python engines/evolution/hyper_meta_prompts/driver.py  --dry-run -v

### Run one round
python engines/evolution/hyper_meta_prompts/driver.py  --max-rounds 1

### Full recursive loop with Opus
python  engines/evolution/hyper_meta_prompts/driver.py  --model claude-opus-4-20250514

### Resume from round 3
python engines/evolution/hyper_meta_prompts/driver.py  --start-round 3


## Run a stress test through the Diamond Press (Monkey → Jester → Sentinel → Audit).
python scripts/run_stress_test.py 001                                                 # run test 001 (live: Kernel + Anthropic)
python scripts/run_stress_test.py 001 --dry-run                                       # mock invoker, no API calls
python scripts/run_stress_test.py 001 --dry-run --dry-run-model "local-500M-2.5GB"    # label for dry-run
python scripts/run_stress_test.py path/to/test.md                                     # run by path


## python engines/evolution/hyper_meta_prompts/driver.py


## python engines/evolution/hyper_meta_prompts/driver.py

### LIST
[
    "anomalon_kernel/domain/void.py",
    "anomalon_kernel/domain/result.py",
    "anomalon_kernel/infrastructure/morphism.py",
    "anomalon_kernel/infrastructure/sovereign_impossible_constructs.py",
    "anomalon_kernel/gates/profunctor_gate.py",
    "anomalon_kernel/invariant/witness.py",
    "anomalon_kernel/invariant/bedrock.py",
    "anomalon_kernel/invariant/coend_calculus.py",
    "anomalon_kernel/invariant/heyting.py",
    "anomalon_kernel/engines/omega_assignment.py",
    "anomalon_kernel/engines/omega_morphism.py",
]

## Here are your scripts. Run them like this:

Librarian Engine
powershell
python scripts/run_librarian.py                 # Dry-run (scan + classify, no writes)
python scripts/run_librarian.py --write        # Actually write frontmatter to files
python scripts/run_librarian.py --push         # Push to Neo4j after cataloguing


Omega Engine
powershell
python scripts/run_omega.py classify           # Full codebase invariant sweep
python scripts/run_omega.py classify --json    # JSON output
python scripts/run_omega.py prompts            # Sweep .prompts/ directory
python scripts/run_omega.py prompts --fix      # Auto-fix missing frontmatter
python scripts/run_omega.py manifold           # View violation manifold
python scripts/run_omega.py perceive "your prompt here"  # Test prompt geometry


python -m anomalon_kernel.omega_py.prompt_theoretic_translator <input_file> <output_file>

PS C:\Users\a343o\source\repos\anomalon> python green_evolution.py --mission calculus_stimulus.md 




## STRESS TEST PROCESS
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

From repo root: `python scripts/run_stress_test.py 001 --no-run` | `001 --dry-run` | `001` (live). Use `--dry-run-model "qwen2.5:0.5b  "` to label which model would run (non-hallucinatable). Prints phase_history including `model_used` per phase.

### Manual

- **Single question:** Open the `.md` file; copy “Question” or “Plain-text version” into your pipeline’s task/prompt; compare output to “Expected answer” and “Pass/fail criteria”.
- **Automation (future):** Script can read frontmatter, send plain-text to pipeline, and check output against `expected` and criteria.
