---
date: 2026-02-21T21:30:00Z
branch: feat/omega-suggestions-and-terminology
session_type: research_development
topics:
  - FSP Phase 009
  - Papers 002A/B/C completion
  - Scaling hypotheses
  - Thermodynamic limits
  - DSA obstruction ontology
  - Coboundary norm vs sheaf distance
status: archived
model: claude-opus-4-5-20250820
---

# Conversation Export: 2026-02-21 — FSP Scaling Ontology Fork

## Summary

This session completed Papers 002A (Obstruction Invariance), 002B (Obstruction Filtration v1.1), and 002C (Dynamics on Graded Complex), receiving red-team approval as a "load-bearing middle layer." The session then pivoted to scaling hypotheses for thermodynamic limits, where a critical ontological fork was discovered: the coboundary norm I(σ) = Σ||δσ|| measures spatial inhomogeneity, not the DSA obstruction (global non-extendability). This distinction reshapes the scaling program.

## Key Outcomes

1. **Papers 002A/B/C declared load-bearing:**
   - 002A: l¹/H¹ separation, obstruction persistence theorem
   - 002B: Graded cochain complex, degree separation (C⁰ vs C¹)
   - 002C: Dynamics — I(σ) flows continuously, [ω] is locally constant
   - Red-team verdict: "No structural contradiction left across these three papers"

2. **Scaling hypotheses formalized (H1-H5):**
   - H1: Extensive obstruction for local gapped systems
   - H2: Mean-field collapse for infinite-range interactions
   - H3: Sign-free suppression of obstruction density
   - H4: Orbit-obstruction correlation
   - H5: Boundary vs bulk obstruction

3. **H1 attacked and collapsed:**
   - Translation-invariant states have identical single-site marginals
   - Therefore I(σ) = 0 for homogeneous phases
   - Exponential decay of correlations ≠ edge variation in marginals
   - H1 as written is FALSE

4. **Ontological fork identified:**
   - I(σ) = Σ||δσ|| measures spatial inhomogeneity
   - DSA obstruction is about global non-extendability (sheaf distance)
   - These are DIFFERENT quantities
   - For homogeneous states: I = 0 but correlations can be extensive

5. **Three functionals distinguished:**
   - I(σ): Coboundary norm (inhomogeneity) — zero for homogeneous
   - Δ(σ): Sheaf distance (marginal feasibility) — the true DSA obstruction
   - I_corr: Correlation strength (entanglement density) — O(N) in gapped phases

6. **Fork resolution:**
   - DSA theorem uses Δ (global non-extendability under CPTP)
   - Papers 002A/B/C used I (coboundary norm)
   - For thermodynamic scaling, need I_corr or Δ, not I

## Files Created

- `anomalon_kernel/docs/reference/fsp/papers/golden_python/002c_dynamics_on_graded_complex.md` — Paper 2c v1.0

## Files Modified

- `anomalon_kernel/docs/reference/fsp/phases/phase_009.md` — Added Section B.10 (Paper 2c), B.11 (renamed), updated Appendix C

## Critical Technical Results

### The Ontological Fork

**Question:** In DSA, when I > 0, is that because:
- (A) Neighboring local states differ spatially?
- (B) Mean-field-generated local data cannot arise from any global CPTP evolution?

**Answer:** (B) — DSA is fundamentally about failure of global extendability.

**Implication:** I(σ) = Σ||δσ|| is NOT the DSA obstruction. It's a related diagnostic that measures spatial smoothness, which coincides with the true obstruction in some regimes but diverges in homogeneous phases.

### Functional Comparison

| Functional | Definition | Homogeneous gapped phase | Interpretation |
|------------|------------|-------------------------|----------------|
| I(σ) | Σ_{edges} ‖σ(b) - σ(a)‖ | 0 | Spatial inhomogeneity |
| Δ(σ) | inf_ρ Σ_x ‖σ(x) - Tr_{Λ\x}(ρ)‖ | 0 (exact marginals) | Sheaf distance |
| I_corr | Σ_{edges} ‖ρ_{ab} - ρ_a ⊗ ρ_b‖ | O(N) | Correlation strength |

### Implications for 002D (Scaling Paper)

Paper 002D must:
1. Distinguish the three functionals explicitly
2. Use I_corr for correlation scaling (extensive in gapped phases)
3. Clarify that DSA uses Δ, not I
4. State that I(σ) is zero for homogeneous phases — this is not a bug, it's what I measures

## Research Provenance

This session continues FSP Phase 009 research. The ontological fork discovered here is significant: it clarifies what the presheaf coboundary program actually measures versus what DSA claims. The resolution allows the scaling program to proceed with correct foundations rather than building on a conflation.

## Next Steps

1. Reformulate scaling hypotheses using I_corr (correlation strength)
2. Build Paper 002D with the corrected ontology
3. Distinguish I (inhomogeneity) from Δ (sheaf distance) throughout the paper hierarchy

---

*Archived by /export-conversation skill on 2026-02-21*
