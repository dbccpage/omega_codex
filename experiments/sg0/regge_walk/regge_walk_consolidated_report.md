# Regge Walk: consolidated report, RW-001 to RW-030 (AuthorityEffect: None)

Model `deepseek/deepseek-v4.1-flash-1214` via OpenRouter, reasoning effort high, one call per round, no retries, no adjudicating model, no Lean, no Rust, no engine change. Runner: `run_walk.py`. Per round, under `rounds/RW-NNN/`: `prompt.txt`, `response.md`, `raw.json`, `record.json` (parsed RECORD), `usage.json`. Aggregates: `summary.json` (final), `summary_run1.json` (first run, stopped at RW-007), `walk.log`. An interim report for RW-001 to RW-007 is in `regge_walk_report_interim_RW001-007.md`.

## Outcome

**All 30 calls completed** with `finish_reason=stop` and a parsed RECORD. Total cost USD 0.2684 across the runs (including the truncated first RW-007 call, USD 0.0075, kept in `rounds/RW-007_length_truncated_run1/`). The walk used a first run (RW-001 to RW-007, 32k token cap, RW-007 truncated) and a resumed run (RW-007 to RW-030, cap 393,216 tokens, USD 0.20 cap lifted at your request). RW-001 to RW-006 came from the first run; their ledger feeds the later rounds.

Per-round cost was USD 0.002 to 0.020, latency 41 to 346 s (RW-015 the slowest, 69,649 reasoning tokens). Full per-round numbers are in `summary.json`.

## Move-class tally (model-assigned)

`ambiguous` 18, `neither` 12, `obstruction_removal` 0, `structure_construction` 0 as a round label. Sequence: RW-001 to 003 ambiguous; 004 to 007 neither; 008 to 017 ambiguous; 018 to 024 neither; 025 to 029 ambiguous; 030 neither.

## What the walk reported (model claims; not host-verified)

- **RW-001 to RW-003:** cycle defect 3 for AB=BC=CA=1; no potential; a Z-cover, face and mod-3 quotient each preserve the records without implying geometric curvature. Selected lifts: Z-graded cover, formal face with minimal transport, primitive deck normalization.
- **RW-004 to RW-017:** integral cellular homology of small face-attached graphs: Smith normal forms, torsion in H1, saturation, raw versus primitive defects, "broken-face" coboundary orbits, subdivision behavior (edgewise division is lift-dependent; cycle-functional and whole-path normalization are invariant), joint versus individual gcd of multi-break data, and what added columns do to the cokernel. Selected lifts: CanonicalTreeEdgeLift, SubdivisionCoboundaryOrbitRepresentation, CycleFunctionalSubdivisionNormalization, WholePathCycleFunctionalSubdivision.
- **RW-018 to RW-030:** pure finite-abelian-group bookkeeping: augmented cokernels, residue subgroups, characteristic subgroups, prime-wise filtered profiles, shared-prime extensions. A recurring note is that numeric data `c1..c8` and `E` were never defined in the carried ledger, so the model marked a seven-break value as permanently UNRESOLVED (RW-018, RW-019). Selected lifts late in the walk: PrimewiseFilteredIntersectionProfile (RW-028), JointIndexedPrimeFilteredProfile (RW-029).

## R1/R2 classification test

- The test did not show that R1 (remove an obstruction) and R2 (build structure) are exhaustive, and it did not show they collapse. The `neither` rounds are audits: certification, refusal of information-losing quotients, negative controls, no-go counterexamples. The model repeatedly called this a candidate third move ("certify/refuse"), and at RW-013 and RW-017 also wrote "no new R1/R2 counterexample", while at RW-027 it said a certification meta-check "triggers R1/R2 or neither". The model did not settle this.
- **Caveat:** the model graded its own moves under a definition it chose, so nothing here tests R1/R2 independently. The 18/12 split reflects the model's labels.
- Many rounds that said "ambiguous" were labeled that way because the round mixed a construction with an audit, not because a single move was undecidable.

## Long-horizon targets

- **Discrete geometry:** only formal cochain/chain bookkeeping on declared faces. No face was derived.
- **Curvature, transport, connections, gauge structure:** not reached. The model kept holonomy separate from curvature in every round where it raised the topic (antibodies below).
- **U(1), SU(2), SU(3):** not derived. The responses for RW-010 and RW-025 contain one of those strings (text search only; I did not read the context), and the RW-002 remark about Z-characters into phases was not developed. No emergence result.
- **Drift:** from RW-004 on the walk stayed inside one layer (integer homology, then finite abelian group classification). That it ended in pure finite-abelian-group classification suggests the prompt-carry loop rewarded local refinement, not new demands. No round introduced transport between different marks, angle data or a second carrier.

## Operads mined (34; scope-limited; none universal)

Each comes from finite hand-built examples in a round or two; open obligations are in each `record.json`. Names range from LoopDefect and TransportBoundaryDefect (RW-001/002) to multi-break and orbit families (RW-009 to RW-017), augmented-cokernel families (RW-018 to RW-024) and FilteredResidueQuotientProfile, JointSubgroupOrbitRecord, FilteredSubgroupOrbitAudit (RW-028 to RW-030). Full list in `summary.json` under `operads`. Several late operads are variations on one idea (augmented cokernel quotient), so 34 overstates the number of independent structures.

## Antibodies mined (45; scope-limited; none universal)

Most are narrow refusals of the form "invariant X does not determine Y": for example Holonomy-Is-Not-Curvature, RawMod-m-Exactness-Can-Hide-PrimitiveClass, Bare-Base-SNF-Does-Not-Fix-Augmented-Quotient, Scalar-Gcd-Cannot-Detect-Noncyclic-Augmentation, Order-Exponent-Type-Can-Fail-To-Determine-Quotient, Certification-Is-Meta-Check. Full list in `summary.json` under `antibodies`. None is checked by code.

## Information loss in the compressed ledger

- RW-006's ledger line wrote `H2=0/0/Z/Z3` for the group stated as Z^3 in the claim text, and `H1=...Z3+Z` for Z/3, so `Z3` meant both (found by the operator). The line was carried into later prompts.
- A scan-only check, `antibody_ledger_group_notation.py`, flags bare `Z<n>` in ledger lines against the same round's claims. Over all 30 rounds it flags 7 rounds: RW-005, 006, 007, 020, 023, 027, 030. Only RW-006, RW-007 and RW-030 are truly ambiguous (`claims_disagree_on_form: true`); the rest are notation drift that the claims disambiguate. Antibody spec: `antibody_abx_ledger_group_notation_v1.md` (CANDIDATE, not a gate).
- The late-walk `c1..c8` / `E` gap (above) is a second, separate loss: values mentioned in carried ledger lines were not carried as data. That is a design limit of the compact ledger, not a model error as such.

## Supports / does not support / narrowest claim / next test

- **Supports:** an unattended 30-call loop with a compact carried ledger and a fixed header completes with parsed structured records each round, and it gives a traceable record of the model's lifts, operads and antibody proposals. It also exposes compression failures (Z3, missing c1..c8) that a full-transcript resend would not have.
- **Does not support:** any derivation of curvature, connections, gauge groups or physics; the correctness of any Smith normal form, homology or group-theory claim (none recomputed by me); R1/R2 exhaustiveness or failure; or any statement about LLMs in general.
- **Narrowest defensible claim:** in this setup the model reached a cycle obstruction, attached formal faces, then spent rounds 4 to 30 classifying finite abelian cokernels, proposing a candidate third move class that it graded itself.
- **Next tests:**
  1. Independently recompute a sample of the finite claims (for example RW-007, RW-013, RW-026) with an exact Smith-normal-form routine.
  2. Carry ledger items as structured data (typed group constructors, numeric data included), not free-text lines, and rerun the same 30 rounds to see whether the late-walk `c1..c8` gap disappears. This is the Aleph IR question.
  3. Grade move classes with an independent definition of obstruction removal.
  4. Add a forcing demand (transport between different marks, or a second comparison carrier) to see whether the walk can leave the homology layer.
