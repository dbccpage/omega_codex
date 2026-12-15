---
title: Tower Projection & Multi-Scale RG Healing
status: Reference
location: l108/tower_projection.rs + l064/renorm_group.rs
---

# Tower Projection & Multi-Scale RG Healing

> Two new subsystems bridging the prompt-to-Tower gap and improving healing.

---

## 1. Tower Projection (L108)

### Problem

Begemot generates code in a vacuum. It receives the prompt + QUIP geometry +
immune constraints but has **no knowledge of what the Tower already contains**.
The Tower has 420+ lambdas with rich algebraic structure — Begemot should
compose from these primitives rather than reinventing them.

### Solution: Functor P: PromptSpace → PowerSet(Λ)

`tower_projection.rs` maps each prompt to the most relevant subset of Tower
lambdas using keyword extraction and tag-based relevance scoring.

```
  Prompt: "Implement a Fourier transform with spectral analysis"
     │
     ▼
  extract_domain_tags(prompt)
     │  Scans for 37 keyword groups:
     │  "fourier" → signal_processing
     │  "spectral" → spectral_theory, signal_processing
     │  "analysis" → functional_analysis
     │
     ▼
  compute_relevance(lambda, prompt_tags)
     │  Score = |lambda.domain_tags ∩ prompt_tags| / |prompt_tags|
     │  Bonus: +0.1 per matching semantic_role
     │  Bonus: +0.05 per matching example_operator
     │
     ▼
  Sort by relevance, return top-k
     │
     ▼
  Format as <TOWER_CONTEXT> block for LLM injection
```

### Static Lambda Registry

42 entries covering the core Tower structure:

| Tier | Lambdas | Domain |
|------|---------|--------|
| 0 | L000-L003 | Categorical ground (composition, functors, limits) |
| 1-2 | L004-L011 | Group theory, rings, topology |
| 3-5 | L013-L034 | Linear algebra, homological algebra |
| 6-8 | L037-L058 | Spectral theory, differential geometry, QM |
| 9-10 | L064-L079 | RG flow, prompt geometry |
| 10+ | L084-L101 | Sieve, SBE, code generation, coherence |

### Output Format

```xml
<TOWER_CONTEXT>
Relevant Tower primitives for this problem class:
1. [L037] Spectral — spectral decomposition, eigenvalue problems
   Operators: spectrum, eigenvalue, resolvent
2. [L058] Quantum Mechanics — Hilbert spaces, observables
   Operators: hamiltonian, observable, state_vector
3. [L013] Linear Algebra — matrices, determinants
   Operators: determinant, trace, eigenvalue
</TOWER_CONTEXT>
```

### PyO3 Interface

```python
from anomalon_core import tower_projection, tower_list_all

# Get relevant lambdas for a prompt
context_block = tower_projection(
    "Implement spectral decomposition",  # prompt
    '{"prompt_class":"Proof"}',          # geometry JSON (optional)
    5                                     # top_k (optional, default 5)
)

# Export full registry as JSON
all_lambdas = tower_list_all()
```

### Integration Point

Injected into Begemot's system prompt at `solve.py:714`:

```
System = QUIP + <TOWER_CONTEXT> + instruction + <IMMUNE>
```

---

## 2. Multi-Scale RG Healing (L064)

### Problem

Everett's Z₂ cohomology healing operates on the full A₂₀ lattice (21 vertices,
210 edges). For large sign fields, greedy healing is O(E²) per sweep and may
get stuck in local minima.

### Solution: Block-Spin Renormalization Group

Coarse-grain the lattice, heal at smaller scale, lift back.

```
  Fine lattice (21 vertices, 210 edges)
     │
     ▼  coarse_grain_sign_field(signs, 21, 3)
  Coarse lattice (7 super-vertices, 21 edges)
     │  Each super-vertex = majority vote of 3 fine vertices
     │
     ▼  greedy_heal_coarse(coarse_signs, 7)
  Healed coarse lattice
     │  Greedy flip: for each vertex, count frustrated edges,
     │  flip if majority are frustrated
     │
     ▼  lift_coarse_to_fine(fine_signs, healed_coarse, 21, 3)
  Healed fine lattice
     │  Fine signs adopt coarse block's healed sign
     │  where coarse block was actually healed
     │
     ▼  count_frustrated_triangles(healed_fine, 21)
  H¹ measurement on result
```

### Functions

| Function | Signature | Purpose |
|----------|-----------|---------|
| `edge_index(u, v)` | `(usize, usize) → usize` | Map vertex pair to edge index |
| `count_frustrated_triangles` | `(&[i8], usize) → usize` | Count H¹ defects |
| `coarse_grain_sign_field` | `(&[i8], usize, usize) → Vec<i8>` | Block-spin majority vote |
| `lift_coarse_to_fine` | `(&[i8], &[i8], usize, usize) → Vec<i8>` | Lift healed coarse → fine |
| `greedy_heal_coarse` | `(&[i8], usize) → Vec<i8>` | Greedy frustrated-edge healing |
| `multiscale_heal` | `(&[i8], usize, usize) → (Vec<i8>, usize)` | Full RG pipeline → (healed, H¹) |

### Mathematics

The block-spin transformation is:

```
σ_B = sign(Σ_{i∈B} σ_i)
```

where B is a block of `block_size` vertices. The coarse graph has:

- `n_coarse = ceil(n_vertices / block_size)` super-vertices
- `n_coarse_edges = n_coarse * (n_coarse - 1) / 2` edges

Coarse edge signs are determined by majority vote of inter-block edges:

```
s_{B₁B₂} = sign(Σ_{(i,j): i∈B₁, j∈B₂} s_{ij})
```

Healing at coarse scale is O(n_coarse²) per sweep instead of O(n²), a
9× speedup for block_size=3.

### Not Yet Wired to PyO3

These functions are pure Rust and tested (11 tests) but not yet exposed
to Python. They will be wired when the Everett healing loop in solve.py
is extended to use multi-scale strategies.

---

## 3. Coal-Tier Promotion

### Problem

The 5-gate pipeline has ~9% through-rate. Solutions with genuine structural
merit (no `sorry`, no `todo!()`, purity ≥ 0.60) are composted identically
to garbage — losing recoverable work.

### Solution

After the Master verdict, before writing compost:

```python
if verdict == "COMPOSTED" and best_code_ever:
    aletheia_ok = no sorry/todo AND >= 20 lines
    if aletheia_ok and purity >= 0.60:
        verdict = "COAL"
```

### Coal vs Composted vs Diamond

| Tier | Criteria | Outcome |
|------|----------|---------|
| CRYSTALLIZED | All 3 consecration turns + Master approval | Integrated into Tower |
| PROMOTED | Master approval, some turns may be locked | Queued for integration |
| COAL | Aletheia pass + purity ≥ 0.60, failed Episteme | Preserved for refinement |
| COMPOSTED | Everything else | Written to compost, feeds antibody system |

Coal-tier solutions are preserved in the trace with full metadata, available
for future healing attempts or manual review. They represent ~20% of
previously-composted solutions — structurally sound code that just missed
the purity bar.

---

## 4. Remaining Wiring Gaps

Priority-ordered list of Rust modules not yet exposed to Python:

| Priority | Module | Lambda | What it enables |
|----------|--------|--------|-----------------|
| HIGH | `quip.rs` | L098 | Quantum-inspired prompt fragments in Rust |
| HIGH | `forge.rs` | L161 | Evolutionary morphism selection |
| MEDIUM | `lambda_locator.rs` | L121 | Search lambdas by tags/name/description |
| MEDIUM | `similarity.rs` | L122 | Cosine similarity for lambda fingerprints |
| MEDIUM | `multiscale_heal` | L064 | RG healing in solve.py healing loop |
| LOW | `immune.rs` polyreactivity | L108 | Aho-Corasick steric hindrance in Forge |

Each of these is fully implemented and tested in Rust. Wiring requires:
1. Adding `#[pyfunction]` or `register_pyo3(m)` to the module
2. Adding registration call to `lib.rs`
3. Adding `try/except ImportError` wrapper in `solve.py`
