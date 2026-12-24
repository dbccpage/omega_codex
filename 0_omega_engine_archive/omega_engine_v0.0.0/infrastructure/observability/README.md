--- yaml
title: observability_readme
file_name: README.md
file_location: ~/anomalon/anomalon_kernel/infrastructure/observability/README.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# CPS (Call Path Spec) observability

Collector writes to `.artifacts/call_path/<trace_id>.cps.json` (from repo root). JSON logs under `.artifacts/logs/` (adjust if different).

**Parallel-safe:** The collector groups events by `trace_id`, sorts by `step` (then timestamp), dedupes adjacent identical edges, and writes one CPS per trace with atomic rename. Use `--logs` with globs to process multiple JSONL files (e.g. from parallel pytest workers).

For a **field-by-field explanation** of the CPS JSON, see [cps_schema_guide.md](cps_schema_guide.md).

---

## How to run validation locally

All commands from **repo root**; no extra tools—normal Python.

### Method 1 — Collector with built-in validation

**Single file (positional):**

```bash
LOG=$(ls -t .artifacts/logs/*.jsonl 2>/dev/null | head -1)
python -m anomalon_kernel.infrastructure.observability.cps_collector \
  "$LOG" .artifacts/call_path \
  --validate anomalon_kernel/infrastructure/observability/cps.schema.json
```

**Multiple files / globs (parallel-safe, one CPS per trace_id):**

```bash
python -m anomalon_kernel.infrastructure.observability.cps_collector \
  --logs .artifacts/logs/**/*.jsonl \
  --out .artifacts/call_path \
  --validate anomalon_kernel/infrastructure/observability/cps.schema.json
```

Exit 0 success, 1 no inputs, 2 schema failure.

### Method 2 — Validate a single CPS file with jsonschema

```bash
CPS=$(ls -t .artifacts/call_path/*.cps.json 2>/dev/null | head -1)
python -m jsonschema -i "$CPS" anomalon_kernel/infrastructure/observability/cps.schema.json
```

Exit 0 = valid; non-zero = validation error.

### Method 3 — Stand-alone validator (one or many CPS files)

```bash
python -m anomalon_kernel.infrastructure.observability.cps_validate \
  --schema anomalon_kernel/infrastructure/observability/cps.schema.json \
  --cps ".artifacts/call_path/*.cps.json"
```

Exit 0 = all valid; 2 = at least one failed.

### Makefile (convenience)

```bash
make cps-validate          # validate latest CPS (no collect)
make cps-collect-validate  # collect from logs (if any) then validate all CPS
```

---

## Validate with JSON Schema (quick reference)

```bash
CPS_FILE=$(ls -t .artifacts/call_path/*.cps.json | head -1)
python -m jsonschema -i "$CPS_FILE" anomalon_kernel/infrastructure/observability/cps.schema.json
```

## Quick content checks (jq)

**A. Required hop sequence**

```bash
jq -r '.edges | map(.from) | (.[0:4] == ["meta10.start","meta10.decision","meta9.pipeline","adapter.scan.call"]) as $early and (index("kernel.scan.enter") != null) as $k1 and (index("kernel.functor.U") != null) as $k2 and (index("kernel.rule.run") != null) as $k3 and (index("kernel.bus.publish") != null) as $k4 and $early and $k1 and $k2 and $k3 and $k4' "$CPS_FILE"
```

**B. Steps non-decreasing**

```bash
jq '.edges | map(.step) as $s | reduce range(1; ($s|length)) as $i (true; . and ($s[$i] >= $s[$i-1]))' "$CPS_FILE"
```

**C. Verdict allowed (DIAMOND / GOO / COAL)**

```bash
jq -r '.verdict.value' "$CPS_FILE" | grep -E '^(DIAMOND|GOO|COAL|Diamond)$'
```

**D. Clean (no violations/duplicates, wiring_ok)**

```bash
jq '(.layer_violations|length==0) and (.duplicates|length==0) and (.wiring_ok==true)' "$CPS_FILE"
```

## Collector with built-in validation

From repo root (exit 0 success, 1 no inputs, 2 schema failure):

```bash
python -m anomalon_kernel.infrastructure.observability.cps_collector \
  path/to/trace.jsonl .artifacts/call_path \
  --validate anomalon_kernel/infrastructure/observability/cps.schema.json
```

Stand-alone validator (all CPS files in a directory):

```bash
python -m anomalon_kernel.infrastructure.observability.cps_validate \
  --schema anomalon_kernel/infrastructure/observability/cps.schema.json \
  --cps ".artifacts/call_path/*.cps.json"
```

## CI gate

From repo root:

```bash
make cps-validate
```

Collect from logs then validate (when `.artifacts/logs/**/*.jsonl` exist):

```bash
make cps-collect-validate
```

GitHub Actions (produce CPS, validate schema, enforce cleanliness):

```yaml
- name: Produce CPS (wiring test)
  run: python -m pytest anomalon_kernel/testing/test_wiring.py -v
- name: Collect and validate CPS
  run: make cps-collect-validate
- name: Enforce wiring cleanliness
  run: |
    python - <<'PY'
    import glob, json, sys
    bad = []
    for f in glob.glob(".artifacts/call_path/*.cps.json"):
        j = json.load(open(f))
        if not (j.get("wiring_ok") and not j.get("layer_violations") and not j.get("duplicates")):
            bad.append(f)
    if bad:
        print("Bad CPS:", *bad, sep="\n")
        sys.exit(1)
    print("CPS OK")
    PY
```

Build fails if: no CPS file, schema invalid, layer_violations/duplicates non-empty, or wiring_ok is false.
