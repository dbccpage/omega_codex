# ANA-666 differential ledger

AuthorityEffect: None. Actions: KEEP / STRENGTHEN / GENERALIZE / INTEGRATE /
REFUTE / REJECT / DEFER. Relationship is statement-level where read;
name match alone was not treated as equivalence. "Existing" = current main
target unless a path is given. Evidence class in Value: [kernel-historical]
= receipt/PR claim, not re-run; [read] = statement inspected this run;
[shape] = census only.

## A. PR #1499 / Aleph.patch / Aleph.md / receipt / PFP016Audit

| Candidate | Existing declaration | Relationship | Value | Action |
|---|---|---|---|---|
| Aleph.patch as a whole | main @ a66b2e00 | PR #1499 merged=true; 6/11 files byte/size-identical on main, experiments/alephir 5 files removed since | Re-applying would duplicate/regress [read] | REJECT (do not apply) |
| sameFuture_joint (PFP016FutureFaithfulness:136) | Aleph.Core.«1.5.FaithfulNormalization» (`joint_future`, historical `AlephCore/Future.joint_future`); paper front section | Distinct statements: finite table+rational cost+decided Bool vs all-word partial-automaton iff, no cost/bound. Both on main; paper already cross-states | Composition law, no label-coverage premise [kernel-historical] | KEEP (both; do not identify) |
| finite_refinement_bound / finite_stabilization_bound (fm ObservationalAdequacy:407/420) | Aleph.Dynamics.largest/stableFuture; AIR-C02 PAPER_PROOF | fm version is the computable bound m−c; target Dynamics is semantic largest-fixed-point, no bound. AIR-C02 still says "formalize" — stale vs fm+ANA-051 owners | Closes AIR-C02 formalization gap by reference [read] | INTEGRATE (ledger cross-ref; no copy) |
| mergeable_iff, stable_iff_fixed, horizon_complete, finite_fixed | AlephCore.IR.IR3Automaton.sound_merge_iff_future | Semantic merge criterion vs decided finite procedure; horizon needs label coverage, mergeable does not | Decidability + sharp horizon [kernel-historical] | KEEP in ANA-051 owner |
| GBQNF gbqnf_exact_witness_repairs; DHNF dhnf_decomposition_unique (NormalForms) | AlephCore.Dual.Cycle exactness/period; Aleph.Chains | Router iff for supplied witness / component uniqueness under Hodge hyps; neither existence. Target Cycle is 3-edge integer exactness — different terms | Drafts closed [kernel-historical] | KEEP in NormalForms owner; paper ref exists |
| Γ38 word round trip + futureGate/word_replay (PFP016Replay) | AlephCore.IR.SymbolGame refusal/PartialSection; SG-AIR-01/02 | Wire/replay gate vs semantic refusal laws; gate checks supplied word only | Executable separation certificate [kernel-historical] | KEEP; STRENGTHEN SG-AIR pinned-4.33 replay |
| PFP016Audit.kernel_agreement / refusal_agreement | AlephCore.Kernel.Retains; AlephCore.IR.SymbolGame.partialAutomaton | Iff.rfl definitional agreements across 4 owners (Retains=Refines=KernelRefines=FiberConstant) — proves same judgement, not same owner | Cross-owner identity evidence; no home on main since alephir removal | INTEGRATE (rehoming decision needed; do not duplicate owners) |
| PFP016Audit.no_largest / no_natural_representative | Aleph.Dynamics.largest (fixed table) | Bare-prohibition countermodels: no greatest safe quotient / no equivariant representative. Does not contradict largest for fixed dynamics — different demand | Boundary fence for "coarsest" claims [read] | INTEGRATE into paper/ledger as countermodel rows |
| PFP016Audit.repair_breaks_step + delayed_refusal/countdown | Aleph.Models obstructions; paper front section (prose) | Three-state involution: repairing collision breaks stability; sharp delay instance only, general lower bound is paper argument | Fixture [kernel-historical] | KEEP fixture; DEFER general bound |
| disabled-cost merge (inert guards) | AlephIR refusal laws | Disabled-edge costs invisible to kernel; enabling separates. Kernel forgets disabled costs/names/multiplicities | Loss inventory [read] | INTEGRATE into loss/limit prose |
| Aleph.md declaration ledger (§1 table, §4 NF audit, §8 five obstructions) | paper_claim_ledger (no rows for these) | Surviving copy only (experiments/alephir gone); NF decisions BQNF…MFNF, B rejected, C deferred | Only record of NF audit + next obstructions | INTEGRATE (adopt into target docs or ledger; fix dangling link) |
| receipt.txt 69 axiom audits + hashes | README build claim vs changelog "unverified" | Historical receipt at head 5434b4c; target has since moved (Future.lean, Part IV) | Provenance, not current receipt | KEEP as historical; STRENGTHEN by fresh pinned replay |
| Exporter/pack accounting (28 records, JSON 1.60MB→250KB) | AIR-C05/C07/C08 inventory counts | Record equality only; no proof regeneration; single-record control grew | Bounded compression evidence | DEFER (no NF claim) |
| Legacy PFP 169 / Supplement 74 sorry warnings | ANA-051 reconstruction census (183/87 code sorry in attachments) | Counts differ by source version; both nonzero | Fence: legacy bundles not certified | REFUTE any "PFP/Supplement checked" reading |

## B. Existing target internal differentials

| Candidate | Existing declaration | Relationship | Value | Action |
|---|---|---|---|---|
| CORE-EXT-LATER / LaterDemand.lean links | AlephCore.Kernel.every_binary_demand_factors_iff_injective (Core:427), AlephIR.later_demand_absorbed | Theorem absorbed, file deleted, links stale | Claim survives | INTEGRATE (fix links) |
| ONE-SAY…GRM HOST_CHECKED Rust evidence | historical `code/one` absent at `a66b2e00`; later consolidated into `src/aleph/src/mark.rs` & `finite_models.rs` (2026-12-27) | Lean half present, Rust consolidated in `src/aleph` | Ledger updated to `src/aleph` | INTEGRATED (2026-12-27) |
| ALEPH-C14 evidence paths | historical `docs/observation_construction.py` / `code/observation_construction.py` (retired 2026-12-27; canonical target: `src/aleph/src/observation_construction.rs`) | Consolidated into `src/aleph` | — | INTEGRATE (path fix) |
| CORE-EXT-RES / CORE-EXT-RING evidence | docs/fugu_one_residue_*, one_ring_* absent | MODEL_REPLY/UNCOMPILED rows with dangling evidence | External, not host | DEFER (restore or mark evidence lost) |
| AIR-C02 coarsest stable quotient PAPER_PROOF | fm finite bound + ANA-051 sameFuture (above) | Formalized elsewhere, ledger not updated | — | INTEGRATE cross-ref |
| AIR-C03 B1–B6 / AIR-C04 MDL conjecture | AlephIR packets (IR1–IR4 facets only) | Wire contract, scorer, shard unimplemented; facets are semantic, not wire | Design record | DEFER |
| SG-AIR-01/02/03 | AlephCore.IR.SymbolGame; ANA-051 GrammarRewriting (182 cases) | Elaborated 4.35.0 only; link lean/lean/ broken | Interface laws | STRENGTHEN pinned 4.33 replay |
| AlephIR *_absorbed bridges | Aleph.Models/Auth/Capacity originals | Several Iff.rfl restatements; absorption is definitional unfolding, not compression | Navigation only | KEEP, do not count as new results |
| Part IV R02/Q09/Q10/T03, Q13/T01/T02 open | Consolidation/Aleph.Models theorems | Prose-only ledger coverage; no ID rows | Refutations valuable | INTEGRATE (ID rows) |
| docs/merged_final.md | AIR-C05/C07 counts; paper Part III | Merged archive with float computations, unreplayed claims | Provenance | KEEP as archive; REJECT as evidence |
| docs/MUSE_IR_005_oracle.py in tree | changelog: "stays out of the commit" | Custody contradiction | Sealed key exposure question | DEFER to owner decision |
| README "both commands exit 0" | changelog/ledger "combined build unverified" | Direct contradiction | Receipt integrity | STRENGTHEN (fresh replay decides) |

## C. gemini.md

| Candidate | Existing declaration | Relationship | Value | Action |
|---|---|---|---|---|
| Kimi N1 module (AlephIR_N1: LLR/FLR, RREF certs, bounded re-entry, detection/repair orthogonality) | Aleph.FiniteReport LLR (fm, per receipt llr_decode_rows); AlephIR IR1 packet | Embedded Lean, uncompiled here; LLR already has fm owner — name overlap, statement equivalence unchecked | Possible N1 contract | DEFER (extract+compile vs fm owner before any claim) |
| Mistral ReportLift spine / four IR facets attach | AlephIR IR1–IR4; AlephCore.Kernel.Factors | Design proposal; facets exist semantically, ReportLift algebra absent | Architecture candidate | DEFER |
| "Why files should not simply be concatenated" | merged_aleph_0_wtv4.lean; docs/merged_final.md | Directly applicable warning, borne out by both concatenations | Method fence | KEEP (as policy) |
| Constructive total decoding needs positive data | AlephCore.Kernel.total_factorization (Classical); realized_fiber_decode_iff | Agrees with existing split: quotient decoder constructive, total needs surjectivity/inhabited | Boundary restatement [read] | KEEP existing; REJECT duplicate |
| Eschaton residue (BQNF incremental verification, reciprocal recognition, Tower regression, Γ38 park) | NormalForms BQNF; AlephIR | Research directions, partly superseded by PR #1499 NF audit | Agenda | DEFER |
| CleanSubMark / CW0Core + 7 pillars (Sequential, Contextual CHSH, Causal OCB/switch, SignClock, Horizon, MixedObstruction) | One.FiniteTests (CHSH/Tsirelson/PR), AlephCore.Transport, One.TOEV0, Aleph.Models.Cosmos | Overlapping finite controls; embedded, uncompiled; pillar claims broader (OCB, switch) than target fixtures | Candidate fixtures | DEFER (compile standalone; compare statement-by-statement vs FiniteTests/Transport) |
| TOEv0 facade (Prompt 10) | One.TOEV0 (20 decls) | Same name, different content — name match != equivalence | — | REJECT identification; DEFER content |
| One.IR05 (IR-0+IR-5 extension) | AlephIR IR1–IR4 | New facets proposed, no owner | — | DEFER |

## D. fugu.md (20 prompts; prose + embedded Lean, no axiom prints)

| Candidate | Existing declaration | Relationship | Value | Action |
|---|---|---|---|---|
| P1 least stable quotient / P2 conservative refinement + naive-repair counterexamples | Aleph.Dynamics.largest; fm/ANA-051 sameFuture; repair_breaks_step | Largely settled by PR #1499 owners; counterexamples parallel three-state fixture | Historical | KEEP existing; REJECT re-derivation |
| P3 costed lift/forget, additive-minimality counterexamples | Aleph.Erasure.optimal; Aleph.Models.Criteria; MinimumRepair | Cost hierarchy vs supplied-list optimum; additive minimality refuted in prose | Boundary | DEFER formalization |
| P4 realized decoder (quotient uniqueness, extension iff) | AlephCore.Kernel.realized_fiber_decode_iff, total_factorization | Same split, embedded version unchecked | Duplicate candidate | REJECT duplicate; KEEP Core owner |
| P5 retraction defect / homology | AlephCore.Dual.Cycle; NormalForms GBQNF/DHNF | Topological framing vs finite cochain owners; smallest extension destroying class unformalized | — | DEFER |
| P6 minimal retention hitting-set algorithm | Aleph.Erasure.Cl/complete/trimSafe/optimal | Exact algorithm claim vs existing retention laws; minimal≠minimum distinction matches trimSafe≠optimal | Possible strengthening | DEFER (statement compare) |
| P7 changing demand families | sameFuture_joint (fixed table) | Demand change on fixed T settled; action/label/cost change = Aleph.md obstruction 3, open | — | DEFER |
| P8 generative normal form / P9 generator discovery | Aleph.Algebra.Gen/saturation/finiteUse | Saturation is pointwise Nat generators, not typed-hole synthesis (Aleph.md §1) | Scope fence | REFUTE identification; DEFER |
| P10 certified rewrite quotient / P16 partiality-quiescence lattice | PFP.Rewriting.newman; AlephCore.IR.SymbolGame refusal | Confluence+preservation vs refusal semantics; implication lattice unformalized in target | Candidate | DEFER |
| P11 boundary quotient repair (integer NF, residual minimization) | NormalForms BQNF/GBQNF; Cycle period | Overlaps NF audit decisions | — | DEFER vs NF audit |
| P12 mixed obstruction join countermodel | AlephCore.Kernel.Joint/joint_least; Consolidation.joint | Join incompatibility vs least static refinement — different demand (stability) | Countermodel candidate | DEFER |
| P13 evidence composition | Auth self-receipt; HostReplay.no_false_acceptance (ANA-051) | Trace/check/grant separation already owned | — | KEEP existing |
| P14 Γ38 encoding (Dyck framing, unique decoding) | SymbolGame.Packets word_roundtrip (ANA-051) | Flat fragment already proved; DAG-sharing claim broader | — | KEEP existing; DEFER DAG part |
| P15 minimal semantic alphabet / glyph≠generator | Aleph.Models.WordModel glyphCount, S_not_monotone | Parallel finite results in target | — | DEFER compare |
| P17 obstruction-directed search | — | Heuristic, no owner | — | DEFER |
| P18 repair vs extension capacity bounds | Aleph.Capacity counting_forces_minimal_lift; TwoRules.Extension (ANA-051) | Capacity necessity partly owned; minimal generator bound unformalized | Candidate | DEFER |
| P19 canonicalization without global carrier (descent obstructions O0/O1/O2) | ComponentBoundary; AlephCore.LocalCuts reunion/gauge | Local-to-global gluing vs five-path boundary fixture | Candidate | DEFER |
| P20 minimal generative calculus | Aleph.Algebra saturation | As P8 | — | DEFER |

## E. gemini_alpha_ir.md

| Candidate | Existing declaration | Relationship | Value | Action |
|---|---|---|---|---|
| "Pure lift/forget over rewrite fails" five proofs | AlephIR refusal/PartialSection; LocalCuts permission_matters | Critique consistent with existing refusal/permission terms | Boundary argument | KEEP as critique; REJECT as new theorem |
| AlephCore/RewriteBoundary.lean (historical uncompiled sketch; Refused.Reach persistence, split_mono, colliding writings) | AlephCore.IR.SymbolGame.refusal_blocks_merge/decoder; Future.joint_future | Embedded sketch, uncompiled; persistence-under-reach not in target (target is one-step/future equivalence) | Candidate strengthening | DEFER (extract+compile) |
| IR-1 sub-Mark local-cut VM (Rust skeleton) | AlephCore.LocalCuts; omega_engine/alephir stages | Skeleton vs existing LocalCuts semantics; no equivalence shown | — | DEFER |
| Four irreducible primitives below Mark | AlephCore.Fence Mark/Fieldless; CORE-MRK-08 | Conflicts with One refusal to derive Mark; design claim | — | REJECT as One consequence; DEFER as IR design |

## F. merged_aleph_0_wtv4.lean

| Candidate | Existing declaration | Relationship | Value | Action |
|---|---|---|---|---|
| Whole file as module | fm/lean/Aleph estate; ANA-051 lean | Concatenation: 2,245 imports, 36,823 decls, 2,836 duplicated names; invalid single module | Index/search corpus only | REJECT as source; KEEP as index |
| Declared sorry/axiom freedom | census: hits are prose only | No code sorry/axiom found by shape scan; not elaboration | Weak positive | DEFER (segment + compile per owner) |
| Overlap with target (Aleph.*, One.* names) | historical `lean4/AlephCore/*` (retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/*`) (670 decls) | Same namespaces, provenance unestablished; equivalence unchecked | Duplicate-owner risk | DEFER segmentation vs fm/ANA-051/ANA-666 owners |

## Top gaps (coordinator)

1. No current build/axiom receipt: README vs changelog contradiction;
   SG-AIR + combined package need pinned 4.33.0 replay.
2. experiments/alephir removal orphaned Aleph.md/PFP016Audit/receipt;
   paper link dangles; cross-owner agreements have no home.
3. Ledger missing rows: finite-future front section, Part IV IDs,
   NF audit decisions, no_largest/no_natural_representative countermodels;
   AIR-C02 stale; ONE-* Rust evidence absent; ~30 stale links.
4. gemini/fugu/alpha_ir embedded Lean (934 decl-shaped lines total)
   unextracted/uncompiled — every INTEGRATE candidate there is DEFER
   until standalone compile + statement compare vs owners.
5. fm/lean/Aleph and ANA-051 bodies largely unfetched in this slice;
   merged file segmentation owed before any duplicate-owner claim.


## Completion pass (Slice C, 2026-12-17)

Checked sequentially against main `a66b2e00` (PR #1509 base; head
`81f8d82a`): target directory, `lean4/` (historical path, retired 2026-12-27), `lean4/AlephCore/` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/`), `code/` (historical path, retired 2026-12-27), `docs/`
listings; `experiments/alephir` absent; ANA-051 `lean/` listing
(GrammarRewriting at `lean/GrammarRewriting.lean`, not `lean/lean/`);
`lean4/lean-toolchain` (historical path, retired 2026-12-27; canonical target: `fm/lean/lean-toolchain`) = `leanprover/lean4:v4.33.0`; parent directory has no
ANA-667/ANA-668 (consolidated into ANA-666 Parts II/III) and does have
`CANONICAL_ALEPH_ALIGNMENT.md` and `README.md`; `fm/lean/Aleph` Mark,
Relation, and README present. A GitHub 429 then stopped further fetches:
ANA-051 `lean/normal_forms/` contents were **not** re-verified this pass and
the NormalForms owner reference stands on the earlier audit only.

Resolved in the staged docs: LaterDemand links repointed to
`AlephCore/Core.lean` owner; alephir receipt commit-pinned historical
(`5434b4cd`) and downgraded; GrammarRewriting link fixed; observation
evidence repointed to `docs/observation_construction.py` embedded tests;
Rust `code/one`, fugu residue, one-ring transcript, and retired `docs/`
records downgraded to historical (transcript blob `27712263…` retained);
README build contradiction resolved by downgrading exit-0 to a historical
receipt (combined build unverified); SG-AIR labelled 4.35.0-only against
the 4.33.0 pin; AIR-C02 cross-referenced to fm/ANA-051 owners; Part IV and
NF/no-largest rows added to the ledger as provenance only.

Still open: fresh pinned combined build and SG-AIR 4.33.0 replay;
`docs/MUSE_IR_005_oracle.py` custody (in tree vs changelog "stays out of
the commit") — owner decision; PFP016Audit/NF-audit rehoming; embedded
gemini/fugu/alpha_ir Lean remains DEFER until extracted and compiled.

## Final integration (2026-12-17)

Supersedes the "still open" build items above. The three DifferentialAudit
modules (FutureKernel 2,190 lines/101 theorems, RepairBoundaries
1,639/114, NormalFormCountermodels 1,104/79) import the package owners
(`One.Core`, `One.Aleph`, `AlephCore.Future`, `AlephCore.LocalCuts`, historical `lean4/AlephCore/*` paths retired 2026-12-27 -> `fm/lean/Aleph/Core/*`); parallel
`Refines`/`FiberConstant`/`Factors`/`Reach`/`UTerm`/`AuthorityEffect`
definitions deleted. Remaining local copies are the fm/lean Pfp and
ObservationalAdequacy shapes, not importable from this package (zero
dependencies in `lakefile.toml`) — aliasing owed if fm/lean becomes a
dependency. Historical `lean4/AlephCore.lean` (retired 2026-12-27; canonical target: `fm/lean/Aleph/Core.lean`) now imports all three modules plus 17 axiom
principals. Receipt on a local mirror (package sources as fetched from
main; not repo CI): final-repair receipt 2026-12-17 supersedes —
`lake build AlephCore` exit 0 at pinned 4.33.0, 12 linter warnings (11 in
`AlephCore/Future.lean`, historical path retired -> `fm/lean/Aleph/Core/1.5.FaithfulNormalization.lean`), no errors; 139 `#print axioms` principals in
historical `AlephCore.lean` (retired -> `fm/lean/Aleph/Core.lean`) only {propext, Classical.choice, Quot.sound}, no sorryAx;
stale `kernel_agreement` principal repaired to
`kernel_retains_no_obstruction`. Not pushed. Before wiring,
`lake build AlephCore` built 13 jobs and produced no DifferentialAudit oleans —
the aggregate import was the missing piece. SG-AIR-01/02 pinned 4.33.0
replay discharged by this build (axiom-free); SG-AIR-03 remains
4.35.0-only. DA-12 rehomed in RepairBoundaries. Python: finite-model
tests 8/8 run directly (no pytest in environment);
`docs/observation_construction.py` split from
`docs/test_observation_construction.py` in the final repair (tests were
concatenated, mid-file `__future__`); `py_compile` exit 0, 9/9 direct. `pr-fast` stale paths
(`anomalon.omega_engine…pr_fast_gate`, `omega_engine/crates_rs`) confirmed
in the workflow text in the local mirror; absence on current main not
re-verified this pass; pre-existing, unrelated. Still open: repo CI
replay, SG-AIR-03, RREF uniqueness shape obligation
(`RREFUniquenessObligation`; truncated row-space invariant
`spanW_rowEquivalent` now proved; checker completeness / certificate
existence / production separate), fm aliasing, `AlephCore/Future.lean` lints,
MUSE_IR_005 custody, NF-audit rehoming (DA-11), embedded
gemini/fugu/alpha_ir DEFER.


## Closure census (2026-12-18, HEAD c51b680f)

Source identity verified byte-for-byte against HEAD blobs; base `a66b2e00`.
Fresh pinned Lean 4.33.0 `lake build AlephCore` exit 0. The original
"135 new theorems" claim was off by one (comment-line grep artifact):
audit stage 134 theorems; HEAD modules Future/RepairBoundaries/
NormalFormCountermodels contain 344 theorems / 481 declarations, of which
343 theorems / 480 declarations are introduced vs base (106 defs, 12
structures, 12 inductives, 7 abbrevs; aliases are only the 7 abbrevs).
133 FutureKernel declarations relocated into `AlephCore.Future`; the orphan
`AlephCore/DifferentialAudit/FutureKernel.lean` still exists at HEAD unimported
and deletion is owed (connector cannot delete). 139 axiom principals in
`AlephCore.lean` verified. Full axiom audit of all 343 introduced theorems:
94 axiom-free, 114 depend on Classical.choice, sorryAx 0, no other axioms.
Decoder uniqueness closed: `AlephCore.Future.total_unique_iff_surjective_or_subsingleton`.
Adversarial controls in `AlephCore/DifferentialAudit/RegressionControls.lean`
(27 theorems, 21 guards) + `docs/test_regression_controls.py` (6/6).
Receipt-vs-authority remains convention, not typed: claimed-effect receipts
construct; no gate rejects them. RREF soundness/completeness/existence/
uniqueness/production remain separate; uniqueness conditional on
`RREFUniquenessObligation`. SG-AIR-03 replayed CHECKED at 4.33.0
(182/0). Oracle custody tombstone in change log; key treated exposed,
rotation owner's call. NF provenance DA-11 adopted historical (BQNF–MFNF,
B rejected, C deferred; no promotion). fm/lean local copies are
shape-verbatim, non-importable zero-dependency boundary; aliasing owed if
fm becomes a dependency, statement similarity is not definitional equality.
