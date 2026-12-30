# Recovery report, round 1

AuthorityEffect: None.

Every line of 25 source files (6.1 MB, 120,292 lines) was read once and given a
disposition: 2,170 claims in [RECOVERY_LEDGER.jsonl](RECOVERY_LEDGER.jsonl).
113 theorems and countermodels are in Lean (core only, no imports). They cover
39 ledger claims directly. The rest is **dug out, not yet proved**.

## Landed in Lean

| File | What it proves |
|---|---|
| [001](../../lean4/RepresentationAndDemand.lean) | A rule from report to acceptable answer exists iff every fibre has a common answer. The operation-closed core of a relation, and the source definition that was wrong. |
| [002](../../lean4/ObstructionAndRepair.lean) | A minimal certificate J for common answers W satisfies \|J\| ≤ \|Y\| − \|W\|, sharp; lower and upper bounds on an unknown demand set; abstraction that commutes with constructors certifies inexpressibility. |
| [003](../../lean4/LocalGlobal.lean) | When compressing answers hides a conflict; all proper subfamilies compatible without joint compatibility. |
| [004](../../lean4/AcquisitionAndCapability.lean) | Value of queries is not submodular (over F₂); queries of size < k never see an order-k interaction; information is not construction. |
| [005](../../lean4/RetentionAndReconstruction.lean) | Fewest side labels = the fibre width; a retention map serves every future demand iff it is injective. |
| [006](../../lean4/ComputationAndImplementation.lean) | Two words have equal matcher transition maps iff equal occurrence counts in every two-sided context; no fixed-width border summary handles disjoint `00`, two states do. |
| [007](../../lean4/QuantumRepresentation.lean) | Same read-out, different after H, in exact integers. No quantum postulate claimed. |
| [009](../../lean4/RepresentationDiscovery.lean) | Full relabeling freedom forces constant verdicts; eliminating a star centre leaves the pairwise language; a diamond with one sign flipped loses its coupling. |
| [010](../../lean4/VerificationAndAuthority.lean) | Local certificates compose iff the local conclusions jointly entail the goal. |

Already in `fm/lean` and not restated: single-valued factorization
(`recoverable_iff_fiberConstant`), greatest closed refinement
(`thetaFam_largest`), the three-criterion Helly failure (`helly_pairwise_share`).

## Worth building next (not in Lean)

1. **Pseudometric closure**: the greatest pseudometric under given bounds gives
   exact prediction intervals (v2 10129–10215, 11975).
2. **Support-core correspondence** for retention and necessity (v3.1 FL157, FL130, FL142).
3. **Local-energy synthesis certificates**: exposed-face criterion and convex–affine
   duals (v4 FL317, FL318, FL324, FL325).
4. **Repair selection as set-valued factorization** with a hypergraph-colouring
   minimum (v3 F345, F352, F363).
5. **Latent interface types** from composition evidence: union-find feasibility,
   minimum types = chromatic number (v3.1).
6. **Exact minimal context extension** k_min = dim Q(ker A) (Gemini high).
7. **Residual width** k_min = ⌈log₂ max_a |d(r⁻¹a)|⌉ and generators of size O(log n)
   against 2ⁿ observed classes (AlephIR discussion): directly relevant to AlephIR.

## False in the sources

| Claim | Problem |
|---|---|
| FL182 certificate composition | Refuted; repaired by FL189 (now in 010). |
| `congruenceCore` in extracted_mathematics.lean | Words range over all functions; not the greatest congruence (001). The file does not compile as one unit. |
| "Nontrivial orbits give nonconstant invariants" | Needs two orbits on one side (009). |
| Holonomy criterion on the diamond | Refuted; repair proved only for ±1 signs (009). |
| FL269 identity and its Lean | False (v4 4851; caught in FL283, FL291). |
| Ω(2ⁿ) encoding bound | Refuted inside v2. |
| T_ctx_R "coarsest", T_new_overlap "iff" | Both false with countermodels (v2 16154, 16178); found by the reader, **not yet in Lean**. |
| Harness in the `1_hy` response | Crashes; its baseline returns 0 (run by the reader). |

The full list, with line numbers, is in [READER_NOTES.md](READER_NOTES.md).

## Limits

- Dispositions are a **first pass** by Sonnet readers. Only rows with a `checked`
  entry are machine checked.
- Cross-document deduplication is not done. 41 rows are marked
  `has-later-correction` and need a second look.
- Error claims in the notes were checked by hand unless they say otherwise.
- Historical Lean snippets and Python receipts were mostly **not** rebuilt or rerun.
- Missing from the sources themselves:
  - `foundations_review_0.md` stops mid-sentence; Lean files 3–5 are absent.
  - v4 names Review 002 (FL238–255) and Review 004 (FL299–315); only summary rows exist.
  - The last prompt in v1 has an empty response.
  - The synthesis file ends mid-script.
