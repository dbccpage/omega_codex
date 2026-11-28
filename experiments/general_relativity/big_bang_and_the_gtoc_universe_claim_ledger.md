Claim Ledger — The Simplicial Big Bang (big_bang_and_the_gtoc_universe.md)
==========================================================================

**Paper Key:** `004_general_relativity/000_big_bang_and_the_gtoc_universe`  
**Retired Paper Identity:** `GR-000`  <!-- Retired 2026-08-18. Stamped from lean_identity_map.yaml, which describes the pre-rename tree, and restamped to the Paper Key above. Kept so an old citation to this code meets an explanation rather than nothing. -->

**Paper version:** v0.4.2 · **Ledger date:** 2026-07-16 · **Stage:** all-degree unit repair cost, additive cohomology, and finite Lean ascent through `C5`

Authority: none — the paper is a typed conceptual mapping (Status Box). This ledger types every
substantive claim per `paper_hygiene_standard.md` Part B and lists the upgrade paths (Part C).

Part B — Claim typing
---------------------

| ID | Claim (abbreviated) | Where | Type |
|---|---|---|---|
| BB-C1 | No-Container Thesis: space/time are not assumed as antecedent hosts | §1 | [INTERPRETIVE] |
| BB-C2 | Degree-parametric cochain tower with exact, closed, open, and survivor predicates plus an additive cohomology quotient | §1, atlas §1 | [MECHANIZED — ENC-1177/1184; `BigBang100.DDAAscent.CochainTower` and `BigBang100.AdditiveDDA`] |
| BB-C3 | Exact implies closed and open implies non-exact at every degree | §1, atlas §1 | [MECHANIZED — ENC-1189/1172; no custom Lean axioms] |
| BB-C4 | LGGR implies non-exact for every declared family of local probes | §1, atlas §1 | [MECHANIZED — ENC-1191; no custom Lean axioms] |
| BB-C5 | Faithful cochain transport preserves an open defect | §1, §4 | [MECHANIZED — ENC-1192; no custom Lean axioms] |
| BB-C6 | Exactifying a formerly non-exact residual requires a filler outside the old repair image | §1, §4 | [MECHANIZED — ENC-1193; no custom Lean axioms] |
| BB-C7 | First cut is a terms declaration, not a temporal creation event or physical length | §2 | [STANDARD — Paper 0 §5] + [SCOPE FENCE] |
| BB-C8 | Undirected incidence supports paths; causal precedence and chain orientation enter via M3 Acyclic-Incidence Admission (distinct from cyclic boundary witnesses) | §2 | [STANDARD — Paper 1; adopted, not derived] |
| BB-C9 | Witness aggregation is orbit-uniform L¹ under Paper 2 hypotheses; this is not yet a Regge metric | §2 | [STANDARD — Paper 2 theorem] + [INTERPRETIVE bridge] |
| BB-C10 | Frustrated triangle has Φ₁=1 over all eight vertex gauges | §2, atlas §3 | [MECHANIZED — ENC-1176] |
| BB-C11 | Declaring the triangular face exposes Γ₂=1 but leaves the sign cochain non-exact | §2, atlas §3 | [MECHANIZED — ENC-1176] |
| BB-C12 | A separately licensed cost-one update produces an exact and closed repaired cochain | §2, atlas §3 | [MECHANIZED — ENC-1176] |
| BB-C13 | Exactly two scalar exchange characters (+1/−1) under Paper 3 hypotheses | §2 | [STANDARD — Paper 3 §4.4; separate from triangle repair] |
| BB-C14 | Regge deficit angles carry codimension-two curvature; Regge equations discretize Einstein dynamics | §2 | [STANDARD — Regge 1961] |
| BB-C15 | Nonzero intrinsic 2D angular deficit does not force a 3D carrier | §2, §3, §5 | [PROVED-PROSE COUNTEREXAMPLE — ENC-1178; PL-GTOC-BB2 retired] |
| BB-C16 | Four-dimensional Regge calculus is a target correspondence; Primitive Difference does not yet supply dimension, signature, action, or dynamics | §2 | [OPEN BRIDGE — PL-GTOC-BB6] |
| BB-C17 | Sums over fillings require a declared family/equivalence/evaluator; a family index is not a fifth dimension | §2 | [INTERPRETIVE / OPEN] |
| BB-C18 | RG comparison requires scale transport and convergence residuals; scale is not a sixth dimension | §2 | [INTERPRETIVE / OPEN] |
| BB-C19 | Finite `C2 -> C3`, `C3 -> C4`, and `C4 -> C5` cellular obstruction shapes are mechanized (cochain degree does not force spacetime dimension), while string B₂/H₃ and M-theory C₃/G₄ remain unproved realization targets | §2, atlas §4, §6 | [MECHANIZED SHAPE — ENC-1179/1180/1185; PHYSICAL BRIDGE OPEN — PL-GTOC-BB9] |
| BB-C20 | On a declared finite graph, testing whether a sign cochain is a coboundary is ℤ₂ linear algebra | §6.4 | [STANDARD] |
| BB-C21 | Generic sign-problem removal is NP-hard; mapping meron/bosonization methods to DDA needs its own certificate | §6.3–§6.4 | [STANDARD for hardness; INTERPRETIVE for DDA mapping] |
| BB-C22 | The chain summary and dictionary distinguish terms declaration, probe, exactification, update, transport, and correspondence | §3–§4 | [SYNTHESIS; governed by per-row status] |
| BB-C23 | Tetrahedral boundary: `d2 d1=0`, `Phi2=1`, volume probe red, non-exactness preserved, cost-one repair exact and closed | §2, atlas §4.1 | [MECHANIZED — ENC-1179] |
| BB-C24 | 4-simplex boundary: `d3 d2=0`, `Phi3=1`, 4-cell probe red, non-exactness preserved, cost-one repair exact and closed | §2, atlas §4.2 | [MECHANIZED — ENC-1180] |
| BB-C25 | The finite-`F2` Rust degree tower checks cochain identity, Exact/Survivor/Open classification, and minimal detect-then-repair packets; its simplex API accepts degrees 1 through 62 while generic multi-bit distance search remains explicitly bounded | §2, atlas §2, §4.4 | [IMPLEMENTATION-CHECKED — ENC-1181; 82 crate tests] |
| BB-C26 | LGGR is a witness that the declared local evaluator family is not globally detection-complete; including the full successor coboundary as a probe rules LGGR out | §1, atlas §1 | [MECHANIZED — ENC-1182; no custom Lean axioms] |
| BB-C27 | Mapping an open residual to an exact target forces nonfaithfulness at the old successor diagnostic degree; stabilized-survivor transport separately requires exactness reflection | §1, atlas §1 | [MECHANIZED — ENC-1183; no custom Lean axioms] |
| BB-C28 | For additive towers, boundaries form a subgroup of cocycles, `H^(n+1)=ker d^(n+1)/im d^n` is defined, zero class is equivalent to exactness, and survivors are exactly nonzero classes | §1, atlas §1, §8 | [MECHANIZED — ENC-1184] |
| BB-C29 | 5-simplex boundary: `d4 d3=0`, `Phi4=1`, 5-cell probe red, non-exactness preserved, and a cost-one repair is exact and closed | §2, atlas §4.3 | [MECHANIZED — ENC-1185] |
| BB-C30 | A split cochain embedding with a cochain retraction preserves exact, closed, open, and survivor status for every old residual | §1, atlas §1 | [MECHANIZED — ENC-1186; no custom Lean axioms] |
| BB-C31 | Retained-family evaluator refinement is monotone: refined LGGR implies coarse LGGR, and a complete retained subfamily makes every refinement complete | §1, atlas §1 | [MECHANIZED — ENC-1187; no custom Lean axioms] |
| BB-C32 | In any additive tower, an open unit-weight residual has minimum old-repair cost one for every zero-separating natural weight | §1, atlas §1, §8 | [MECHANIZED — ENC-1188; `propext` only] |

The Status Box controls scope: the generic cochain laws and finite cellular
packets through `C5`, the additive quotient, and the unit-open cost law are mechanized; the finite-`F2`
Rust mirror is implementation-checked. Primitive-Difference-to-Regge,
family/scale, and higher-form physical realization bridges remain open.
Cochain degree is never identified with spacetime dimension.

Part C — Support ledger (upgrade paths)
---------------------------------------

| ID | What would upgrade it | Upgrades | Difficulty | Lean/numerical? | Obligation |
|---|---|---|---|---|---|
| BB-U1 | Finite `C1 -> C2 -> C3 -> C4 -> C5` packets with before/probe/non-exact/repair/after receipts | BB-C10–C12, C23–C24, C29 | Complete | Lean 4 | PL-GTOC-BB1 DISCHARGED |
| BB-U2 | Characterize restriction/extension under cell attachment and prove when an old class is detected, preserved, killed, or newly created | Split case complete (BB-C30); arbitrary non-split attachment remains | High | Lean | PL-GTOC-BB4 PARTIAL |
| BB-U3 | Frustrated-triangle parity, Φ₁=1, face detection, non-exactness persistence, and cost-one repair | BB-C10–C12 | Complete | Lean 4 | PL-GTOC-BB3 DISCHARGED |
| BB-U4 | Tetrahedral, 4-simplex, and 5-simplex higher-cochain packets through `C5` | BB-C23–C24, C29 | Complete | Lean 4 | PL-GTOC-BB5 DISCHARGED |
| BB-U5 | Define a finite Regge carrier and prove a typed map from edge lengths/deficit observables into the DDA cochain tower | BB-C16 | High | Lean + numerical witness | PL-GTOC-BB6 |
| BB-U6 | Formalize Čech descent or a Postnikov-style evaluator tower and relate its obstruction class to LGGR | Evaluator-refinement monotonicity complete (BB-C31); Cech/Postnikov carrier remains | High | Lean | PL-GTOC-BB7 PARTIAL |
| BB-U7 | Generalize the Rust DDA crate beyond fixed C0→C1→C2 while preserving checked finite diagnostics and certificate gates | BB-C25 | Complete for finite `F2` | Rust | PL-GTOC-BB8 DISCHARGED |
| BB-U8 | Construct differential-cohomology realization maps from finite cellular cochains to gerbe/string/M-theory form-field data, including gauge and quantization conditions | BB-C19 physical interpretation | Very high | Prose + Lean | PL-GTOC-BB9 |
| BB-U9 | Generalize the runtime beyond `F2`, add proof-carrying sparse minimum-distance solvers, and prove refinement against the Lean additive tower | BB-C25/C28 | High | Rust + Lean | PL-GTOC-BB11 |
| BB-U10 | Prove the simplex-boundary incidence identity and open unit witness uniformly in Lean; the resulting unit-distance lower bound is already generic | BB-C10–C12, C23–C24, C29, C32 | High | Lean | PL-GTOC-BB12 PARTIAL |

Verdict
-------

The algebraic and additive DDA cores, the all-degree unit-open cost law, and
four finite packets through `C5` are mechanized. The finite-`F2` Rust mirror is implementation-checked through its
degree-62 unit packet, with a typed refusal for unsupported generic searches.
The prior claim that cell attachment exactifies an old class has been
corrected, and all dimensional-forcing targets (including 2D-deficit forcing and cochain-degree-to-dimension claims) are retired.
GR, post-GR family/scale constructions, string fields, and M-theory flux remain
typed correspondences with explicit open realization obligations. The paper
claims no authority and no derivation of physical theory.

---

2026-11-28 GR Integration & Comparison-Map Addendum (Source Rev `27f89173e` / Base `a32f21cbe`)
----------------------------------------------------------------------------------------------

All entries in this addendum preserve the historical `Part B` (`BB-C1..C32`, including `BB-C8`), `Part C` (`BB-U1..U10`), and `Verdict` above unchanged and hold only **on their supplied terms** (`AuthorityEffect: None`; see [SOURCE_TRIAGE_2026-11-28.md](SOURCE_TRIAGE_2026-11-28.md)):

- **`BB-C4` / `BB-C26` / `BB-C31` / `BB-U6` (`PL-GTOC-BB7 PARTIAL`):** Operational finite-carrier Python witnesses for `ExactLGGRWitness` and the $n^2$ observer-refinement budget (`horizon_report_fibre.py`) are implemented in [`src/gr_l1/domain/presheaf/horizon_report_fibre.py`](src/gr_l1/domain/presheaf/horizon_report_fibre.py) and coupled to 3D ($\partial\Delta^4$) / 4D ($\partial\Delta^5$) causal-overlap `exact_lp` certification in [`src/gr_l1/application/pipelines/presheaf_lp_coupling.py`](src/gr_l1/application/pipelines/presheaf_lp_coupling.py) (tested in [`code/tests/test_dfm_horizon_lggr_coupling.py`](code/tests/test_dfm_horizon_lggr_coupling.py)). `PL-GTOC-BB7` stays **`PARTIAL`** pending full Lean 4 Čech/Postnikov descent and parallel M2 `GR002/ObserverRefinementAndLGGR.lean`.
- **`BB-C16` / `BB-U5` (`PL-GTOC-BB6 OPEN`) & `TFQ-1137` (`OPEN`):** Finite $B_2(\mathbb{Q})$ spanning-tree dressing, $P_5$ DGA Bianchi $D_A K = 0$, and the three-layer `QM-207..211` `residual_import_ledger` are implemented in [`src/gr_l1/domain/cochain/nonabelian_dfm.py`](src/gr_l1/domain/cochain/nonabelian_dfm.py), alongside parallel M3 `omega_general_relativity::regge_4d` bridge targets. Under the 2026-10-21 [ravera_dfm_dossier.md](../../dag/derivations/24_dressing_field/ravera_dfm_dossier.md) errata (`TFQ-1135`, `TFQ-1136`, `TFQ-1106`, `TFQ-1130`, `TFQ-1131`, `DFM-CODE-PATHS`), **`PL-GTOC-BB6` and `TFQ-1137` (`DFM-REGGE-GRAVITY-FENCE`) remain explicitly `OPEN`**.
- **`DER-12800` / `DER-12802` Finite Report-Fibre Invariance:** Implemented in [`src/gr_l1/domain/presheaf/horizon_report_fibre.py`](src/gr_l1/domain/presheaf/horizon_report_fibre.py) (with parallel M2 `GR002/HorizonReportFibre.lean` target); scoped strictly to finite reversible-step report read-back (`readBack_after_step_iff`), merge collision inflation, and the $2\times 2$ Hadamard $1/2$-extension obstruction, with zero astrophysical black-hole, Hawking-radiation, or Page-curve claims.
- **Indirect Comparison-Map References & Quarantined Sources:** `QM-229` weak-field PPN ([regge_gravity_ghz_chern_control.py](../../atlas/archive/quantum_like_files/code/regge_gravity_ghz_chern_control.py) — naming trap containing zero Regge calculus), `QM-218` Page–Wootters clock dressing ([page_wootters_tsirelson_wigner_control.py](../../atlas/archive/quantum_like_files/code/page_wootters_tsirelson_wigner_control.py)), `DER-12801` 20-qubit HaPPY min-cut ([der_12801_happy_mincut.md](../../dag/derivations/12_black_holes/der_12801_happy_mincut.md): 340 equalities vs 40 unit deficits, negative control), and `WittenPairing` ([WittenPairing.lean](../../lean4/WittenPairing.lean)) are comparison-map references only. `lean4/ReggeWdwCore.lean` and the 11 Tier D `omega_general_relativity` scaffolds remain quarantined/excluded.
