---
title: Courage Solve Pipeline Architecture
status: Reference
location: courage/application/solve.py + omega_core/src/ascent/algebra/lambdas/
---

# Courage Solve Pipeline — Complete Architecture

> The 7-Act pipeline from prompt to verdict.
> Entry: `run_omega.py --mode solve` → `solve.py:solve()`

---

## Pipeline Overview

```
  PROMPT
    │
    ▼
┌──────────────────────────────────────────────────────────────┐
│  ACT I — PERCEPTION                                         │
│                                                              │
│  L079 perceive() ──→ PromptGeometry                         │
│    • prompt_class: Proof | Algorithm | DataStructure | ...   │
│    • morphism_type: Iso | Mono | Epi | Endo | Natural       │
│    • fingerprint: SHA256(prompt)                             │
│                                                              │
│  L097 sbe_density_matrix() ──→ DensityMatrix JSON           │
│    • purity, entropy_bits, h1_defect                         │
│    • nonzero_eigenvalues, coherence                          │
│    • sign_field (±1 vector, 28-dim default)                  │
│                                                              │
│  L108 courage_load_antibodies() ──→ Immune memory           │
│    • Loads .compost.json + gardener antibodies               │
│    • Exponential decay: weight = freq * e^(-ln2 * age/10)   │
│    • Formats as <IMMUNE> RDSA block                          │
│                                                              │
│  L108 tower_projection() ──→ <TOWER_CONTEXT> block  [NEW]   │
│    • Extracts domain tags from prompt keywords               │
│    • Scores lambda relevance via tag intersection            │
│    • Returns top-5 lambdas with briefs + operators           │
└──────────────────────────────────────────────────────────────┘
    │
    ▼
┌──────────────────────────────────────────────────────────────┐
│  ACT II — THE RETINUE DEBATE                                │
│                                                              │
│  BEGEMOT (Generator, Gemini, temp=0.9)                       │
│    System = QUIP + <TOWER_CONTEXT> + instruction + <IMMUNE>  │
│    Produces N candidates (default 3)                         │
│                                                              │
│  KOROVIEV (Critic, Gemini, temp=0.3)                         │
│    Reviews all candidates                                    │
│    Selects best, provides critique                           │
│    Sees geometry-only QUIP (no constraint: directive)        │
│                                                              │
│  WOLAND (Validator, Gemini, temp=0.1)                        │
│    Validates against original prompt                         │
│    Checks logical consistency                                │
│    Sees geometry-only QUIP                                   │
└──────────────────────────────────────────────────────────────┘
    │
    ▼
┌──────────────────────────────────────────────────────────────┐
│  ACT III — MARGARITA (Static Analysis)                       │
│                                                              │
│  L108 courage_static_analysis() ──→ 7 regex checks          │
│    • unsafe blocks, non-termination risk, file I/O           │
│    • network exfil, shell/env, obfuscation                   │
│    • unbounded mutability                                    │
│                                                              │
│  Goo gate: SBE purity < threshold → Goo status              │
└──────────────────────────────────────────────────────────────┘
    │
    ▼
┌──────────────────────────────────────────────────────────────┐
│  ACT IV — HEALING (Iterative Refinement)                     │
│                                                              │
│  L164 everett_branch_and_heal() ──→ Z₂ cohomology healing   │
│    • A₂₀ lattice: 21 vertices, 210 edges, β₁=190            │
│    • CDCL clause learning from frustrated edges              │
│    • Gauge-native healing: flip signs to reduce H¹           │
│                                                              │
│  L064 multiscale_heal() ──→ RG coarse-graining       [NEW]  │
│    • Block-spin: 21→7 vertices                               │
│    • Greedy heal at coarse scale                             │
│    • Lift solution back to fine lattice                      │
│                                                              │
│  Healing loop (max_rounds, typically 3):                     │
│    1. Measure SBE purity                                     │
│    2. If purity < threshold: send code + critique to Gemini  │
│    3. Extract healed code                                    │
│    4. Re-measure purity                                      │
│    5. Track purity trajectory                                │
└──────────────────────────────────────────────────────────────┘
    │
    ▼
┌──────────────────────────────────────────────────────────────┐
│  CONSECRATION GATE (3-Turn Lock)                             │
│                                                              │
│  L108 courage_consecration_gate() ──→ per-turn pass/fail     │
│                                                              │
│  Turn 1 — Episteme (Structure):                              │
│    • purity ≥ 0.85                                           │
│    • H¹ = 0 (no frustrated edges)                            │
│    • entropy ≤ 1.0 bits                                      │
│    • top-2 eigenvalue concentration ≥ 80%                    │
│                                                              │
│  Turn 2 — Aletheia (Truth):                                  │
│    • No `sorry` (excluding `// sorry`)                       │
│    • No `todo!()` or `unimplemented!()`                      │
│    • ≥ 20 lines of code                                      │
│                                                              │
│  Turn 3 — Curious (Interesting):                             │
│    • fn_count ≥ 2                                            │
│    • Has doc comments (`///` or `//!`)                        │
│    • struct/enum count tracked                               │
│                                                              │
│  All 3 open → candidate for CRYSTALLIZED                     │
│  Aletheia pass + purity ≥ 0.60 → COAL promotion      [NEW]  │
│  Otherwise → COMPOSTED                                       │
└──────────────────────────────────────────────────────────────┘
    │
    ▼
┌──────────────────────────────────────────────────────────────┐
│  ACT V — THE FINAL VERDICT (Master Judge)                    │
│                                                              │
│  MASTER (Gemini, temp=0.1)                                   │
│    Input: prompt + best code + critique + validation         │
│    Output JSON: verdict, epistemic_value, quality, reason    │
│    Binary: CRYSTALLIZED or COMPOSTED                         │
│                                                              │
│  Coal-tier promotion check:                                  │
│    If COMPOSTED but Aletheia pass + purity ≥ 0.60 → COAL    │
└──────────────────────────────────────────────────────────────┘
    │
    ▼
┌──────────────────────────────────────────────────────────────┐
│  ACT VI — THE INTERN'S REPORT                                │
│                                                              │
│  Integrity checks:                                           │
│    • Trace file exists                                       │
│    • Compost dir consistent with verdicts                    │
│                                                              │
│  Motif mining (courage_motif_mining):                        │
│    • Scans trace JSONL for recurring failure modes            │
│    • count ≥ 3 → antibody_active                             │
│    • count = 2 → near_synthesis                              │
│    • count = 1 → monitoring                                  │
└──────────────────────────────────────────────────────────────┘
    │
    ▼
┌──────────────────────────────────────────────────────────────┐
│  ACT VII — ABADONNA (Integration)                            │
│                                                              │
│  If PROMOTED/CRYSTALLIZED:                                   │
│    • Write code to target location                           │
│    • Update Tower registry                                   │
│                                                              │
│  Always:                                                     │
│    • Write narrative markdown (.narrative.md)                 │
│    • Append trace (unified_oe_trace.jsonl)                   │
│    • Append curator journal                                  │
│    • Write compost if COMPOSTED                              │
└──────────────────────────────────────────────────────────────┘
```

---

## Gate Survival Analysis

5 sequential gates, each with ~60% pass rate:

| Gate | Pass Rate | Cumulative | What it tests |
|------|-----------|------------|---------------|
| SBE Goo | ~85% | 85% | Basic structure (purity > 0.3) |
| Margarita | ~90% | 76% | No unsafe/exfil/obfuscation |
| Koroviev Sieve | ~60% | 46% | Logical quality |
| Consecration | ~40% | 18% | Full 3-turn lock |
| Master | ~50% | 9% | Final binary verdict |

**Coal-tier promotion** rescues solutions at ~18% → ~30% effective throughput by preserving structurally sound code that fails Episteme thresholds.

---

## Python ↔ Rust Bridge Reference

### Fully Wired (PyO3)

| Function | Lambda | Purpose |
|----------|--------|---------|
| `perceive(prompt)` | L079 | Prompt → PromptGeometry |
| `sbe_density_matrix(text, dim)` | L097 | Text → density matrix JSON |
| `sbe_config_default()` | L097 | Default SBE config |
| `choose_solve_path(geo_json)` | L161 | Route to solve path |
| `everett_branch_and_heal(signs, n)` | L164 | Many-worlds healing |
| `courage_load_antibodies(...)` | L108 | Load immune memory |
| `courage_format_immune_block(...)` | L108 | Format <IMMUNE> block |
| `courage_static_analysis(code)` | L108 | 7 regex safety checks |
| `courage_consecration_gate(...)` | L108 | 3-turn lock evaluation |
| `courage_ablation_study(...)` | L108 | Eigenvalue classification |
| `courage_rotation_hint(...)` | L108 | Perpendicular approach hints |
| `courage_hamiltonian_antibodies(...)` | L108 | H¹-based antibodies |
| `courage_torsion_ratio(...)` | L108 | Purity/tail ratio |
| `courage_motif_mining(...)` | L108 | Trace failure pattern mining |
| `tower_projection(prompt, geo?, k?)` | L108 | **[NEW]** Prompt → relevant lambdas |

### Implemented in Rust, NOT Yet Wired

| Module | Lambda | Purpose | Priority |
|--------|--------|---------|----------|
| `quip.rs` | L098 | Quantum-Inspired Prompt fragments | HIGH |
| `forge.rs` | L161 | Evolutionary morphism pool | HIGH |
| `lambda_locator.rs` | L121 | Lambda search by tags/name | MEDIUM |
| `similarity.rs` | L122 | Cosine similarity on fingerprints | MEDIUM |
| `immune.rs` polyreactivity | L108 | Aho-Corasick steric hindrance | LOW |
| `multiscale_heal` | L064 | **[NEW]** RG coarse-graining | MEDIUM |

---

## File Map

| File | Lines | Role |
|------|-------|------|
| `courage/scripts/run_omega.py` | ~100 | CLI entry, mode dispatch |
| `courage/application/solve.py` | ~1700 | Main 7-act pipeline |
| `omega_core/src/lib.rs` | ~139 | PyO3 module registration |
| `omega_core/src/ascent/.../l079/` | — | Prompt geometry (perceive) |
| `omega_core/src/ascent/.../l097/` | — | SBE (density matrices) |
| `omega_core/src/ascent/.../l108/` | — | Courage bridge + immune + tower |
| `omega_core/src/ascent/.../l161/` | — | Forge + solve router |
| `omega_core/src/ascent/.../l164/` | — | Everett (many-worlds) |
| `omega_core/src/ascent/.../l166/` | — | MERA (tensor renormalization) |
| `omega_core/src/ascent/.../l064/` | — | RG flow + coarse-graining |
