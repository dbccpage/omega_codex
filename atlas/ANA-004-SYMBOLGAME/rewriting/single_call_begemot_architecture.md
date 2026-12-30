# Single-Call Begemot Architecture

## Current State vs. Proposed

| | Current (3-call) | Proposed (1-call) |
| -- | -- | -- |
| LLM calls | 3 per round | 1 per round |
| Variance source | LLM temperature sampling | Everett branching on sign field |
| Candidate count | 3 raw outputs | N branches (born amplitude weighted) |
| API cost | 3× | 1× |
| Diversity mechanism | Random temperature noise | Geometric: orthogonal Hodge components |

---

## What's Actually Available in `anomalon_core`

From inspection:

- `everett_branch_and_heal(sign_field, max_heal_sweeps)` → JSON of branches with H¹ and amplitudes ✅
- `mera_coarse_grain(rho_data, dim, layers)` → coarse-grained density matrix ✅  
- `mera_coarse_grain_boundary(entropy, layers)` → bulk volume ✅
- `courage_build_sign_field(code, dim)` → sign field from code hash ✅
- `sbe_density_matrix(text)` → full density matrix ✅
- `tower_projection(prompt, geo_json, n)` → `n` relevant tower lambdas ✅

**NOT yet available:**

- Lefschetz Thimble contour deformation (L029 stub)
- QUIP `FragmentBasis` projection (partial — SBE exists but semantic decomposition not exposed)
- Coalgebraic MCTS direct exposure (runs internally in `everett_branch_and_heal` but branch code not extractable)

---

## The Implementable Now Plan

Given what's real today, here is the architecture that works:

### Step 1: Single Begemot LLM call

```python
raw_response = call_gemini(prompt, system=begemot_system, ...)
base_code, _ = _extract_code(raw_response)
```

### Step 2: Build sign field and run Everett

```python
from anomalon_core import courage_build_sign_field, everett_branch_and_heal
sign_field = courage_build_sign_field(base_code, 28)
everett_json = json.loads(everett_branch_and_heal(sign_field, 12))
# Returns: winner branch with H¹=0, amplitude, cdcl clauses learned
```

### Step 3: MERA coarse-grain to extract structural variants

```python
from anomalon_core import sbe_density_matrix, mera_coarse_grain
dm_json = json.loads(sbe_density_matrix(base_code))
rho_flat = [row for row in dm_json['full_matrix']]  # 28×28
# Coarse grain at 1, 2, 3 layers → different resolutions of the same code
variants = []
for layers in [1, 2, 3]:
    cg_flat, new_dim = mera_coarse_grain(rho_flat, 28, layers)
    # Each layer strips syntactic noise → exposes different structural core
    variants.append((layers, cg_flat, new_dim))
```

### Step 4: Generate targeted fix prompts from MERA variants

Each MERA coarse-grained matrix highlights different structural features.
Use those features to generate *surgical* healing prompts — without calling the LLM again.
Instead feed to CDCL clause learning inside Everett.

### Step 5: Return winner + all branch candidates

```python
# Everett winner is the H¹=0 branch with highest amplitude
# MERA variants are structurally diverse candidates
# All derived from ONE LLM call
candidates = [base_code] + [extract_mera_variant(v) for v in variants]
```

---

## Why MERA Generates Real Diversity

MERA coarse-graining at different depths extracts genuine structural differences:

- **Layer 1 (shallow):** Strips whitespace/token noise. Reveals type structure.
- **Layer 2 (medium):** Strips surface API calls. Reveals module architecture.  
- **Layer 3 (deep):** Strips all implementation detail. Reveals pure algorithm skeleton.

These are NOT the same as temperature-based sampling. They are orthogonal projections of the same semantic content — the multiverse structure you described.

---

## What MERA Cannot Do Yet

The `mera_coarse_grain` function returns a modified density matrix, not modified *code*.

To complete the loop we need: **inverse projection** — given a coarse-grained density matrix, generate the code that would have produced it. This is the missing piece.

Options:

1. **Use the coarse-grained matrix as a QUIP injection** — pass it as additional system context to a targeted Woland healing call
2. **Use Everett to generate the code variants** — the Everett arena already stores branch sign fields; run `courage_build_sign_field` in reverse (code → sign → mutate sign → generate healing prompt from mutated sign)
3. **Build `mera_reconstruct`** in Rust — add a PyO3 function that takes a coarse-grained density matrix and returns the canonical text with that structure

Option 1 is doable now. Options 2 and 3 are the proper long-term path.

---

## Implementation Plan (Phased)

### Phase 1 (Now — 1 session)

- Reduce `n_begemots` to 1 in config
- After the single call: run `everett_branch_and_heal` immediately
- Pass Everett winner to Koroviev/Woland instead of the raw output
- Run MERA at 1-2 layers, pass coarse-grained entropy as context to healing

### Phase 2 (Next session)

- Add MERA variant context injection into healing prompts
- Build `get_mera_structural_fingerprint(code)` → returns structural description string
- Use fingerprint deltas between MERA layers as targeted healing instructions

### Phase 3 (Rust work)

- Build `mera_reconstruct(rho_flat, dim) -> String` — canonical code skeleton
- Build `lefschetz_critical_points(sign_field) -> Vec<SignField>` — true multiverse seeds
- Wire Coalgebraic MCTS to output extractable branch code snippets

---

## Expected Outcome

| Metric | Before | After Phase 1 |
| -------- | -------- | --------------- |
| LLM calls per round | 3 | 1 |
| API cost | 3× | 1× |  
| Candidate quality | Random temperature noise | Geometrically-healed (H¹=0) |
| Healing rounds needed | 2-3 | 1 (pre-healed by Everett) |
| Pipeline time | ~6-8 min | ~3-4 min |

The key insight: Everett already does the work of finding contradiction-free variants. We are currently throwing away that work and asking the LLM to redo it via temperature sampling. Routing the Everett winner directly to Koroviev eliminates the redundant calls.
