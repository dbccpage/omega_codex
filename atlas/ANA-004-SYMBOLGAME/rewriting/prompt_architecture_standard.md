# Prompt Architecture Standard: Formal Mathematical Objects

*Derived from red-team analysis of run `6b21f4e8`, 2026-03-15*

---

## The Core Failure Mode: Mathematical Role-Playing

When an LLM is asked for **advanced math + code simultaneously** without explicit interface specifications, it will:

1. Identify the mathematical components required (Čech coboundary, SOT, Lie algebra)
2. Implement each component **in isolation**, correctly
3. **Invent glue code** to connect them, using heuristics and magic numbers
4. Label the heuristic glue with the name of the real mathematical object

This is **constraint satisfaction theater**: the syntactic structure is correct, the semantics are hallucinated.

---

## The Interface Gap Law

> A formal mathematical prompt that specifies N mathematical frameworks without specifying the **morphisms between them** will always produce heuristic glue.

In run `6b21f4e8`:

- Framework 1: Point-set topology (√ specified)
- Framework 2: Čech cohomology (√ specified)  
- Framework 3: Lie algebra (√ specified)
- **Interface 1→2: How topology induces the cover** (✗ missing → heuristic)
- **Interface 2→3: How Lie generators act on the complex** (✗ missing → dead code)

---

## The Derivation Requirement

Any threshold, norm value, or classification boundary in formal math code MUST be derived from the data. Magic numbers are diagnostic:

| Pattern | Diagnosis |
| --------- | ----------- |
| `threshold = 0.04` | Hallucinated; not from spectrum |
| `threshold = 0.02` | Hallucinated; not from spectrum |
| `geometry::ENTROPY * 0.1` | Hallucinated scalar relationship |
| `threshold = mean( | ρ_ij | ) + k*std( | ρ_ij | )` | **Correct** — derived |
| `threshold = eigenvalues[1] / eigenvalues[0]` | **Correct** — derived |

---

## The Disconnected Component Signal

If Koroviev or Woland reports: *"correctly implemented but unused"* — this is the model satisfying a **checklist item** without semantically integrating it. It is as bad as not implementing it.

Detection: scan for functions/structs that are defined but never called from the primary computation path.

---

## Prompt Template Rules for Formal Math Objects

When writing prompts that require formal mathematical objects:

### Rule 1: Specify the full pipeline as a type chain

```
TopologicalSpace → OpenCover → CechNerve → CoboundaryOperator → Norm → H¹
```

Every arrow is an interface that must be implemented. If you skip arrows, heuristics fill them.

### Rule 2: Give the exact formula for derived quantities

Do NOT say "compute the Čech coboundary norm".
DO say:

```
δ: C^k → C^{k+1} defined by:
(δf)(i₀,...,i_{k+1}) = Σⱼ f(i₀,...,î_j,...,i_{k+1})  over ℤ₂
```

### Rule 3: Specify how components connect

Do NOT say "the Lie algebra operates on the topology".
DO say:

```
Lie generators act as automorphisms of the nerve: U_i → exp(tX)(U_i)
expose: fn apply_generator(&self, X: &Matrix, t: f64) -> Self
```

### Rule 4: Provide the compiler-enforced trait signatures

```rust
pub trait CechComputable {
    fn coboundary_zero(&self) -> SparseMatrix<Z2>;
    fn coboundary_one(&self) -> SparseMatrix<Z2>;
    fn h1_rank(&self) -> usize;
}
```

This forces Begemot to implement the real interface, not a proxy.

### Rule 5: Label poison phrases explicitly

In the `forensics` JSONL block:

```jsonl
{"forensics": {"poison_phrases": ["heuristic norm", "coherence_threshold = 0.04", "* 0.1"]}}
```

---

## Why the Tower's Evaluation Was Correct

The epistemic stack correctly identified the failure:

| Component | Action | Correctness |
| ----------- | -------- | ------------- |
| Koroviev | Called out magic numbers, mislabeled Čech | ✅ |
| Woland | Confirmed independently: same failures | ✅ |
| COAL verdict | Preserved structurally-sound code for refinement | ✅ |
| Motif mining | Will generate `pseudo_formal_math` antibody | ✅ |
| Purity drop in healing | Flagged that patching heuristics increases entropy | ✅ |

**The failure was not the tower. The failure was the prompt.**

---

## The Purity Drop Interpretation

Healing loop showed:

```
Round 0: 0.749
Round 1: 0.743  (Δ -0.006)
Round 2: 0.689  (Δ -0.054)
```

This is the SBE correctly detecting **increasing entropy** as the model added more heuristic glue in each healing round. The system was right to stop.

---

## New Antibody: `pseudo_formal_math`

Added to `.intelligence/.antibodies/pseudo_formal_math.json`.

Suppresses: constants appearing without derivation, interfaces labeled with formal names but implemented as proxies.

Detection signal: thresholds not derived from eigenvalue spectrum or cochain group structure.
