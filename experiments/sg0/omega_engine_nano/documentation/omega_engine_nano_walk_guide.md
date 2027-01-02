# LLM Quick-Start Guide: Running a New Walk with `omega_engine_nano`

**AuthorityEffect:** None.  
**Purpose:** Concise operational prompt/guide for an LLM starting a new research Walk with `omega_engine_nano`, tracking failures and new obstructions cleanly, and producing reproducible bundle outputs.

---

## 1. Environment & Plan Input

Run from the repository root (`omega_codex_1`) with:

```powershell
$env:PYTHONPATH = "experiments/sg0"
# For live OpenRouter credential resolution via Woland, include repo roots:
# $env:PYTHONPATH = ".;omega_engine;omega_engine/moscow;experiments/sg0"
```

Create a declarative `nano.plan/v1` JSON manifest (always pass `--plan <path/to/plan.json>`; the legacy `DEFAULT_PLAN` path in `cli.py` is not present in the checkout):

```json
{
  "schema": "nano.plan/v1",
  "question": "Short statement of the walk's governing demand.",
  "steps": [
    {
      "number": 1,
      "basin": "Operad",
      "assignment": "Concrete step task.",
      "deliverable": "Expected typed output.",
      "blind": false,
      "dependencies": []
    }
  ]
}
```

Valid `basin` values: `Symbol Game`, `Antibody`, `Operad`, `Cross-examination`.

---

## 2. Standard Walk Workflow (Preview → Offline → Live → Bundle)

1. **Preview the prompt package (zero calls, zero cost):**

   ```powershell
   py -3.12 -m omega_engine_nano.code.cli preview --plan <plan.json> --steps 1
   ```

   (Use `preview-next --plan <plan.json> --ledger <ledger.jsonl>` when resuming an existing ledger.)

2. **Run an offline smoke check with bundle emission:**

   ```powershell
   py -3.12 -m omega_engine_nano.code.cli offline `
     --plan <plan.json> --ledger <ledger.jsonl> --steps 1 `
     --bundle-dir <bundle_dir> --bundle-prefix <prefix> --lean-package <PkgName>
   ```

3. **Run live on OpenRouter (budget-fenced):**

   ```powershell
   py -3.12 -m omega_engine_nano.code.cli openrouter `
     --plan <plan.json> --ledger <ledger.jsonl> `
     --model deepseek/deepseek-v4.1-flash-1214 `
     --max-usd 1.00 --max-call-usd 0.10 --steps <N> `
     --bundle-dir <bundle_dir> --bundle-prefix <prefix> --lean-package <PkgName>
   ```

   - **Standard defaults:** `$0.10` max per step, `$1.00` max per walk/campaign, default output token max set to each model's advertised endpoint maximum (`sys.maxsize` capped to endpoint limit and remaining budget).
   - **Model conventions:** Default `deepseek/deepseek-v4.1-flash-1214`; fallback `tencent/hy4.1-flash`; default free model `nvidia/nemotron-3.5-super-vl:free`.
   - **Resume:** Re-run with the same `--ledger` path; settled calls are replayed and execution continues from the next pending step.

4. **Replay or regenerate a bundle later (zero provider calls):**

   ```powershell
   py -3.12 -m omega_engine_nano.code.cli replay `
     --ledger <ledger.jsonl> --bundle-dir <bundle_dir> --bundle-prefix <prefix>
   ```

---

## 3. Expected Outputs from a Common Run

- **Hash-linked ledger (`<ledger>.jsonl`):** Append-only reservation and settlement rows recording `request`, `status`, `cost_usd`, `verification`, and `provider_receipt`.
- **Walk bundle (`--bundle-dir`, emitted by `walk_bundle.py`):**
  - `prompts/` & `responses/`: LF-normalized YAML files with `sha256` and `prompt_sha256` links.
  - `antibodies/`, `operads/`, `rules/`, `patterns/anti/`, `patterns/helpful/`, `skills/`, `antiskills/`: Flat 9-key (`ARTIFACT_KEYS_9`) or 11-key (`ARTIFACT_KEYS_11` with `kind` and `dual`) JSON records.
  - `ddc.jsonl`: ANA-008-DDC operational tape over `E, R, C, I, Λ, D, M, T` (`letter`, `after`, `witness`, `authority_effect: "None"`).
  - `uts.jsonl`: ANA-002-MOSCOW trace rows (uncomputed `perception`/`sbe` metrics remain `null`).
  - `uns.md`: 7-Act Unified Narrative System report (`Act I` through `Act VII`).
  - `walk_catalog_summary.json`: Call, artifact, DDC step, and UTS counts.
  - `lean4/`: Unproved Lean 4.35.0 obligation scaffold (`lean-toolchain`, `lakefile.toml`, `Obligations.lean` with zero `sorry`/`admit`/custom `axiom`). **Do not run `lake build` during the walk.**

---

## 4. Tracking Failures & New Obstructions

- **Budget / contract halts (`STOP_STATUSES`):** `cost_overrun`, `model_mismatch`, `input_overrun`, `output_overrun`, `outcome_unknown`. Never bypass or erase reservations; inspect the last settled row in `<ledger>.jsonl` before resuming or adjusting caps.
- **Malformed replies & DDC violations:** Recorded honestly as `malformed` / `TapeRuleViolation` (`EmptyTape`, `UnknownLetter`, `LetterAfterTerminal`, `RefusalAbsorbing` after `M`).
- **Capturing new obstructions:** Record any reproducible failure as a candidate in `antibodies/` with an explicit `scope` (trigger), `evidence` (counterexample), and benign control in `open_obligations` / `dual`, keeping `CHECKED` host checks distinct from unverified `REPORTED` or `CONJECTURE` claims.
