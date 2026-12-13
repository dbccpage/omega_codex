# Kimi Aleph Review 1–650 — Adversarial Triage

**AuthorityEffect: None.** Companion to `Kimi_Aleph_Review_1-650.md` (unedited).
Base: main `cf80c893245e0de65906f4d519d406d766444569`. Kimi covered 650 of the
then-694 top-level numbered Aleph files, source-level only, no build run.
This triage enumerates every lettered §2 issue (split by distinct sub-target),
distinct §3 defect/overclaim assertions, and §4 proposals grouped per batch.
Descriptive §1 summaries were adjudicated only where they assert a defect.

## Counts (642 rows)

| Verdict | Count |
|---|---|
| LEGITIMATE | 61 |
| PARTIALLY LEGITIMATE | 300 |
| BULLSHIT | 51 |
| UNVERIFIABLE-AS-STATED | 218 |
| PROPOSAL (grouped) | 12 |

Per slice: 1–100: 76 rows (L6/P28/B8/U32/Prop2); 101–200: 78 (L11/P7/B0/U58/Prop2);
201–300: 83 (L3/P42/U38); 301–400: 132 (L1/P101/B13/U17);
401–500: 154 (P65/B20/U69); 501–650: 119 (L40/P57/B10/U4/Prop8). These are enumeration counts, not source-checked counts (see governing fence and M04).

## Governing fence — read before citing counts

GitHub returned HTTP 429 during parallel source fetching for slices 1–500
(hard stop honoured; no retries). Slice 501–650 received targeted source verification across 72
files. Four assertions remain unverifiable. External artifacts,
unfetched declarations, and compilation-dependent claims remain
outside the verified scope. Elsewhere, PARTIALLY LEGITIMATE includes rows that
are sound *conditional on Kimi's quoted statement* or accurate-but-already-
self-fenced in source headers; UNVERIFIABLE rows are fetch obligations, not
acquittals. Each slice below carries its exact re-fetch queue. Do not cite
aggregate counts as source-checked beyond the fetched subsets named per slice.

Recurring adjudicated patterns: (1) Kimi repeatedly presents scope that the
source header already fences verbatim as a discovered defect — true scope,
zero defect (the largest BULLSHIT/PARTIALLY class); (2) Kimi's supplied copies
differ from repo imports (proven: StableContent), poisoning import/dependency
claims; (3) genuine residue is mostly name/doc scope stronger than statements,
declared-fixture censuses presented as computed, duplication without owner
manifest, and uneven axiom auditing (`#print axioms` present ≠ allowlist;
`AuthorityEffect: None` is comment text, never claimed machine-checked).

## Fixes in this PR (26 files, minimal diffs, statement-preserving except as flagged)

Comment/doc boundary narrowings: PrimDiff, PrimitiveCore, Refinement,
PricedFeatureSearch, CapacityBound, ObserverReadout, PrimitivePassage,
ReceiptAdmission, WdpBatch8, WdpBatch9, H3SeedTwentyfourthFifth (rank fence),
OntologyBasic. Added theorems/aliases (originals retained):
IntegralRefinementC3C6 (injectivity/image/non-surjectivity of last refinement),
T7PiLocalization, GenesisHottModel, PointedObstructionClassifier,
H3SeedTwentythird (`phi1Ordered_le_shiftSum` — least over all gauges, closes
the unproved least-gauge claim), LocalGlobalObstructionSchema (Fork5 laws),
TraceAndGluing (chain3 Heyting laws), UnaryCheckConverse (independent census),
WdpBatch5 (Rat inverse), SwarmClaimLedgerContract (distinct obligation ids +
counterexample), WolandFirstBindingMismatch (`sourceExactMismatch`),
Demo3Protocol, TokenFrontier. **Flagged API change:** WdpBatch8Rat namespace
renamed to `WdpBatch8Rat` (25-name collision with WdpBatch8; no Lean importer
found in code search — downstream references must be re-checked in a build).

## Receipt

> **Historical receipt — superseded by M01 remediation** (see remediation
> receipt below: all 26 modified modules compile under v4.33.0 and v4.35.0;
> import-boundary discharged under M05). Retained for provenance; do not
> cite the compile-unverified list or NOT-run line as current state.

- Lean 4.35.0 (`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`).
  Standalone-compiled PASS (slice-verified, spot re-verified by coordinator:
  H3SeedTwentythird, IntegralRefinementC3C6, PrimDiff, OntologyBasic):
  PrimDiff, PrimitiveCore (with PrimDiff olean), Refinement chain,
  IntegralRefinementC3C6, T7PiLocalization, H3SeedTwentythird,
  H3SeedTwentyfourthFifth, WdpBatch9, WolandFirstBindingMismatch,
  TokenFrontier, Demo3Protocol, OntologyBasic, plus 14 original no-import
  files in 501–650 and core-only standalone logic checks per slice.
- Compile-unverified (Aleph/Std imports, no oleans available; snippet-checked
  where noted in slices): PricedFeatureSearch, CapacityBound, GenesisHottModel,
  PointedObstructionClassifier, LocalGlobalObstructionSchema, ObserverReadout,
  PrimitivePassage, ReceiptAdmission, SwarmClaimLedgerContract, TraceAndGluing,
  UnaryCheckConverse, WdpBatch5, WdpBatch8, WdpBatch8Rat.
- No `sorry`/`admit`/`import Mathlib` in any staged file (grep-verified).
  Axioms where audited ⊆ {propext, Classical.choice, Quot.sound}.
- NOT run at this receipt: `lake build`, import-boundary checker, full
  axiom census. [Superseded: import-boundary PASS in CI under M05;
  compilation superseded by M01.]
  Census values in UnaryCheckConverse and WdpBatch8Rat downstream references
  need a real build to re-decide — not guessed here.
- Open obligations (exact scopes in slices): fetch-repair queues; dependency/
  owner manifest; priced-search semantics; RadialMesh certification; monolith
  splits (WitnessedPackageComposition 460,985 B etc.); declared→computed
  enumerations; ontology descent construction; ExecutableReasoning
  completeness; axiom allowlist harness.

---


---

<!-- slice: slice_001-100.md -->

# Kimi Aleph review triage — slice Files 1–100 (batches 1–30, 31–100)

AuthorityEffect: None. Adversarial triage, not compliance. No push/PR/merge. Kimi's review unedited. No `Discovery/**` files targeted or edited.

## Fences / evidence base (read first)

- **GitHub 429 hard stop.** Fetched via `/opt/hatch/bin/github call-read-tool get_file_contents` (dbccpage/omega_codex): `0.0.2.3.0.PrimDiff` (test), `0.0.0.0.0.Mark`, `0.0.0.0.1.Relation`, `0.0.0.0.3.Obstruction`, `0.0.0.0.4.Refinement`, `0.0.0.0.5.AuthIncompleteness` — then HTTP 429 on `0.0.0.0.6.TeachingInterface`. All GitHub calls stopped; no retry. Fetched byte sizes match `aleph_listing.tsv` exactly.
- **Local size-matched copies** (labelled local, not GitHub-fetched): `~/workspace/aleph_ir/work/baseline/src/fm/lean/Aleph/` + muse002/muse003 texts. Every used copy's byte size matches the listing; Relation/Obstruction verified byte-identical to GitHub fetches. Available: Mark, Relation, Reports, Obstruction, Refinement, AuthIncompleteness, TeachingInterface, BooleanDifference, PrimitiveDifference, ZeroEquivalence, PrimDiff, PrimitiveCore, ReportCapacity, Collision, FiniteReportWidth, ObserverResolution, FiniteReportNormalForm, Observation, ReportFibers, QuotientDescent, ObsDescent (1.2, outside batch).
- Everything else is **supplied** (Kimi's quotes/descriptions) and verdicts depending on it are UNVERIFIABLE-AS-STATED or PARTIALLY LEGITIMATE (logic decisive on quoted statement, source unchecked). Kimi ran no build; compile checks below are mine.
- Missing letters: batch 1 §2 has B,C,D,G,H,I (no A/E/F) and §4 has no #8; batch 2 §2 has A,B,C,D,E,F,H (no G) and §4 has no #1/#4. The 'two diagonal rewrites' (§4 batch 1) presumably lived in missing letters — not triageable from supplied slices.
- Restatement fidelity: PrimDiff/PrimitiveCore/AuthIncompleteness/Observation headers state each declaration keeps source statement and name. Renames therefore refused; fixes are comment/boundary narrowing only, statement-preserving.
- Aleph Mathlib-independence: no fix imports Mathlib; Kimi's analytic-laws alternative (K044) would need priced Terms, not Mathlib import into Aleph proper.

## Counts

76 rows. BULLSHIT: 8, LEGITIMATE: 6, PARTIALLY LEGITIMATE: 28, PROPOSAL: 2, UNVERIFIABLE-AS-STATED: 32.

## Issues

| ID | Kimi anchor | Target | Verdict | Evidence | Fix status |
|---|---|---|---|---|---|
| K001 | 1§2B | PositiveApartness→PrimitiveCore | UNVERIFIABLE-AS-STATED | Source unfetched (429). Listing order 0.0.2.1.3 < 0.0.2.3.1, so claim is consistent with addresses if import exists; not checked. | open obligation: refetch import line |
| K002 | 1§2B | PrimitiveVocabulary→RelationFoundations/encounter | UNVERIFIABLE-AS-STATED | Source unfetched (429). Encounter modules exist in listing at 0.2.5.0.5/1.2.0.0.22, later addresses. | open obligation: refetch |
| K003 | 1§2B | TeachingInterface, PrimitiveDifference→Collision | PARTIALLY LEGITIMATE | Verified imports: TeachingInterface imports Aleph.«0.2.1.0.0.Collision»; PrimitiveDifference imports BooleanDifference+Collision. Fact true; defect framing weak: Collision is in Aleph itself, headers call address a filing address. | no-fix-needed (manifest = K005) |
| K004 | 1§2B | OccurrenceSupport→WitnessedDifference.PointingFloor | UNVERIFIABLE-AS-STATED | Source unfetched; no PointingFloor in Aleph listing (external module as Kimi says). | open obligation: refetch |
| K005 | 1§2B | prefix=dependency recommendation | PARTIALLY LEGITIMATE | Option 2 already documented: Mark header 'reading address 0.0.0.0.0 is not a parent…not a dimension'; PrimDiff/PrimitiveCore 'filing address. It is not a parent'. Manifest existence unverified. | open obligation: dependency manifest (large) |
| K006 | 1§2C | Irrefl duplicates | PARTIALLY LEGITIMATE | Relation.Irrefl {α:Type u} (l.214) vs PrimDiff.Irrefl {α:Type} (l.41): genuine duplicate, universe-narrower. But PrimitiveDifference.Irrefl is an abbrev alias of Relation.Irrefl (l.19), not a copy; Eschaton not in first-100 listing, unverified. PrimDiff is a restatement keeping source names. | open obligation: crosswalk theorem, not rename (restatement) |
| K007 | 1§2C | D2/S2 duplicates | PARTIALLY LEGITIMATE | BooleanDifference.S2 := x≠y (l.29); PrimDiff.S2 := Sym D2 (l.108), D2 := x=false∧y=true. Extensionally equal, not same definition; PointedRelations/CarrierCut unfetched. | open obligation: S2 crosswalk |
| K008 | 1§2C | DiffObs duplicates + Kernel | UNVERIFIABLE-AS-STATED | DiffInterface/ApartnessSchemaPrices/Eschaton unfetched. Verified part: ZeroEquivalence.Kernel (δ,Zero,3 laws, universe-poly) and Observation.Observer are near-identical — but Observation already has Observer.toKernel + obsSetoid_eq_zeroSetoid := rfl, i.e. crosswalk exists. | open obligation: refetch DiffObs files |
| K009 | 1§2C | Cotrans/Located duplicates | UNVERIFIABLE-AS-STATED | PrimitiveCore.Cotrans/Located verified (l.62/66, Type 0). ApartnessSchemaPrices unfetched, wrappers unchecked. | open obligation: refetch |
| K010 | 1§2C | Difference/ZeroRelation/Sameness/NoSameness | UNVERIFIABLE-AS-STATED | DifferenceVocabulary/PrimitiveVocabulary unfetched (429). | open obligation: refetch |
| K011 | 1§2C | Tally duplicates | UNVERIFIABLE-AS-STATED | GeneratedCounting/TallyArithmetic unfetched. Batch-2 §1 (supplied) says GeneratedTallyLaws later bridges them. | open obligation: refetch; likely superseded |
| K012 | 1§2C | Unary descent ZeroEquivalence vs ObsDescent | PARTIALLY LEGITIMATE | Both use Quotient.lift descent (ZeroEquivalence l.100/498; ObsDescent l.137/242) under different interfaces. Scope slip: ObsDescent is 1.2.0.0.8, outside files 1–30. | open obligation: descent crosswalk |
| K013 | 1§2D | PrimDiff.no_witness_on_subsingleton prose | LEGITIMATE | Statement: [Subsingleton α]→Irrefl r→¬r a b. Comment l.95-96 'the two-element carrier is forced' overclaims: ≥2 distinct necessary, exactly 2 not forced; file itself proves witnessed_irrefl_on_every_larger_carrier (Fin (n+2)). | fixed-staged (comment narrowed) |
| K014 | 1§2D | PrimDiff.collapse_unobstructed_without_fidelity | LEGITIMATE | Statement is exactly ∃r:Unit→Unit→Prop, r () () := selfdiff_consistent (l.230-231); no collapse/pushforward/fidelity in statement. bare_collapse_admissible (l.222) carries the real content. Name kept: restatement fidelity. | fixed-staged (boundary comment) |
| K015 | 1§2D | PrimDiff.const_presentation_unfaithful | LEGITIMATE | Statement: Irrefl r'→(v:β)→¬r' v v := hi v (l.493-494). No constant presentation/source witness packaged. | fixed-staged (boundary comment) |
| K016 | 1§2D | Refinement.joint_least no order | PARTIALLY LEGITIMATE | No preorder defined (verified, whole file fetched), but statement is the exact separation consequence and header already fences: 'comparison is about retained distinctions'. Name is defensible shorthand, not false. | fixed-staged (boundary comment); preorder = proposal K038#5 |
| K017 | 1§2D | DiffInterface.drive_terminates name | UNVERIFIABLE-AS-STATED | DiffInterface unfetched. Reasoning (fuel≠termination) sound if statement as described. | open obligation: refetch |
| K018 | 1§2D | ExtensionLabels transitions | UNVERIFIABLE-AS-STATED | ExtensionLabels unfetched (429). | open obligation: refetch |
| K019 | 1§2D | PrimitiveVocabulary.sidesFromComparisons | UNVERIFIABLE-AS-STATED | PrimitiveVocabulary unfetched. Four-labels≠geometry is truism if description accurate. | open obligation: refetch |
| K020 | 1§2G | PrimitiveCore.matrixCells metadata | LEGITIMATE | matrixCells : List (String×String×String) (l.885); only checks are matrixCells_length=72 and tally decide. Doc l.881 claims 'for mechanical cross-checking against theorem names' — no such check in file. Relationship≠verification, exactly. | fixed-staged (boundary comment); inductive cells = open obligation |
| K021 | 1§2G | located cells 'classical choice' label | PARTIALLY LEGITIMATE | Strings l.580/616/646/814 say 'with classical choice'. Extracted check: located_classical depends on [propext, Classical.choice, Quot.sound] — label is literally true at axiom level; mathematical cost is decidability/EM (em_of_uniform_a_bl, propext only). Kimi's precision point stands, 'mislabel' does not. | fixed-staged (doc on located_classical); legacy strings kept |
| K022 | 1§2H | #print axioms uneven | LEGITIMATE | Counts in available source: Mark 7, Relation 24, Reports 5, Obstruction 19, Refinement 7, AuthIncompleteness 4 vs TeachingInterface/BooleanDifference/PrimitiveDifference/ZeroEquivalence/PrimDiff/PrimitiveCore 0. | open obligation: uniform audit/allowlist |
| K023 | 1§2H | axiom allowlist recommendation | PARTIALLY LEGITIMATE | Sound recommendation, not a defect in any statement. No build/allowlist checked (lake not run). | open obligation |
| K024 | 1§2H | AuthorityEffect: None is documentation | PARTIALLY LEGITIMATE | True: it is a header line (e.g. Mark l.4, PrimDiff l.4). But no file checked claims it is machine-checked; it is a declared fence. Strawman as defect. | no-fix-needed |
| K025 | 1§2I | Type 0 structures PtdRel/Setting/DiffObs | PARTIALLY LEGITIMATE | Setting.X : Type verified (PrimitiveCore l.49-50); PrimDiff relations {α:Type}. Counterweight: Relation/Reports/Obstruction/Refinement/ZeroEquivalence/Kernel/Observer are universe-polymorphic — core is not Type-0-bound. PtdRel/DiffObs unfetched. | open obligation: refetch + selective generalization |
| K026 | 1§2I | OccurrenceSupport.Forced M:Type 1 | UNVERIFIABLE-AS-STATED | OccurrenceSupport unfetched. | open obligation: refetch |
| K027 | 1§2I | 'every carrier/observer' prose vs universes | PARTIALLY LEGITIMATE | True within Type-0 files (Setting, PrimDiff); false as blanket: Obstruction/Refinement quantify over independent universes (joint_least {X:Type u}{R:Type v}{Q:Type w}{R':Type z}). | no-fix-needed beyond K025 |
| K028 | 1§3 | Mark/genesis/origin overclaim | BULLSHIT | Mark header fences itself: Presentation=Unit, 'statements use the Lean host…token does not state the host metatheory'; grep genesis/origin/creation in available files: no such claim. Kimi refutes a claim Aleph does not make here. | no-fix-needed |
| K029 | 1§3 | Beginning/initiality overclaim | UNVERIFIABLE-AS-STATED | PointedInitiality unfetched; cannot check prose fences. | open obligation: refetch |
| K030 | 1§3 | Occurrence/ends/re-housing overclaim | UNVERIFIABLE-AS-STATED | OccurrenceSupport unfetched. | open obligation: refetch |
| K031 | 1§3 | Observer/view overclaim | PARTIALLY LEGITIMATE | Observer is a supplied delta/Zero record (Observation l.26-31); no sentience/measurement claim found in available source. Interpretation note sound, defect not shown. | no-fix-needed |
| K032 | 1§3 | Forced overclaim | UNVERIFIABLE-AS-STATED | OccurrenceSupport unfetched. | open obligation: refetch |
| K033 | 1§3 | Reflection/closure/tower overclaim | UNVERIFIABLE-AS-STATED | DiffInterface unfetched. | open obligation: refetch |
| K034 | 1§3 | Step overclaim | PARTIALLY LEGITIMATE | No temporal-necessity claim found in available source; PrimitiveDifference header: 'No Regime, observer, time, or physical interpretation is assumed.' | no-fix-needed |
| K035 | 1§3 | Authorization/warrant overclaim | BULLSHIT | AuthIncompleteness header explicitly: 'It does not mention LLMs…physical independence, or final authority.' Compiled axiom-free (4 #print axioms, no axioms). | no-fix-needed |
| K036 | 1§3 | Four sides of a circle overclaim | UNVERIFIABLE-AS-STATED | PrimitiveVocabulary unfetched. | open obligation: refetch |
| K037 | 1§3 | Host elimination overclaim | BULLSHIT | Mark header prices host explicitly (universes/types/propositions/functions/equality/constructors/elimination). No elimination claim in available source. | no-fix-needed |
| K038 | 1§4 | PROPOSAL row: 9 proposed files (1,2,3,4,5,6,7,9,10; #8 absent) | PROPOSAL | Not adjudicated as issues. Note: #1 tally bridge/#2-3 signed setoid-arithmetic reportedly superseded by GeneratedTallyLaws/BalanceCompletion (batch2 §1, supplied, unfetched). §4 intro 'two diagonal rewrites' refers to missing §2 A/E/F — not in supplied batch, cannot triage. | no-fix-needed |
| K039 | 2§2A | 9 files say cannot share joint environment | UNVERIFIABLE-AS-STATED | All 9 named files unfetched (429). Claim is about their docstrings; Kimi-supplied only. | open obligation: refetch 9 docstrings |
| K040 | 2§2A | ReadingFClasses: FClassDistinctness not lake root | UNVERIFIABLE-AS-STATED | ReadingFClasses unfetched; lakefile not examined. | open obligation: refetch |
| K041 | 2§2A | TransportObstruction: LGGR.PrimitiveDifference unresolved | UNVERIFIABLE-AS-STATED | TransportObstruction unfetched. | open obligation: refetch |
| K042 | 2§2A | manifest/namespace recommendation | PARTIALLY LEGITIMATE | Sound if K039-K041 hold; filing-address convention already documented (K005). 'Not one loadable program' also follows from restatement design, not only conflicts. | open obligation: manifest (large) |
| K043 | 2§2B | TwoPointIndexObstruction IndexedHost unconstrained fields | PARTIALLY LEGITIMATE | On Kimi-quoted fields (innerProduct/completeness/boundedOperator/closedSubspace as bare Props, no laws): logic decisive — theorem can only be Nat-injection obstruction; trivial models exist (all fields True). Source unfetched, quote supplied. | open obligation: refetch, then doc-narrow/rename slice |
| K044 | 2§2B | OnL2/ISP/Hilbert naming overclaim | PARTIALLY LEGITIMATE | Same conditional: names price analytic Terms not present in quoted structure. Rename vs add-laws is owner's call; adding Mathlib Hilbert machinery would violate Aleph Mathlib-independence — Kimi does not propose that, correctly. | open obligation: refetch |
| K045 | 2§2C/§1.5 | Planner certify takes only preview | PARTIALLY LEGITIMATE | Kimi-quoted signature preview : Option (State×Nat); if accurate, certify cannot verify execution provenance. Source unfetched. | open obligation: refetch planner |
| K046 | 2§2C | SafeBudgetReach not connected to certify/word extraction | PARTIALLY LEGITIMATE | Same conditional. Proposed extraction theorem (proposal #2) is the right shape. | open obligation: refetch + extraction slice |
| K047 | 2§2C | 'certified planner' name precision | PARTIALLY LEGITIMATE | Name-scope point conditional on K045/K046. Restatement-fidelity check needed before rename. | open obligation: refetch |
| K048 | 2§2D | Regime/Item vs Regime4/Item4 | UNVERIFIABLE-AS-STATED | GrammarMinimum/SeparationProgress/DerivationBasic unfetched. | open obligation: refetch |
| K049 | 2§2D | DiffObs/Observer/Kernel/function-kernel duplication | PARTIALLY LEGITIMATE | Observer↔Kernel already crosswalked definitionally (toKernel, obsSetoid_eq_zeroSetoid rfl, Observation l.40-48) — that part is done, Kimi undercredits. DiffObs unfetched. | open obligation: refetch DiffObs |
| K050 | 2§2D | KerLE/FibreConstant/FiberConstant/ClassConstant | PARTIALLY LEGITIMATE | FibreConstant is a defeq alias: FiniteReportWidth l.10-12 FibreConstant := InstitutionalReasoning.FiberConstant — not a duplicate definition. ClassConstant is observer-indexed (Observation l.54), different interface. KerLE unfetched. | open obligation: refetch KerLE owner |
| K051 | 2§2D | SourceDivergence vs PerceptionDivergence | UNVERIFIABLE-AS-STATED | Both unfetched. | open obligation: refetch |
| K052 | 2§2D | repeated pigeonhole/class-count/budget/partition | UNVERIFIABLE-AS-STATED | One instance verified: ReportCapacity.fin_pigeonhole (l.182, constructive). Repetition count unchecked. | open obligation: refetch |
| K053 | 2§2E | ExtensionMinimum preorder infima scope | UNVERIFIABLE-AS-STATED | ExtensionMinimum unfetched. Preorder-without-antisymmetry ⇒ no unique infimum: logic sound. | open obligation: refetch |
| K054 | 2§2E | GrammarMinimum grammar/Iso scope | UNVERIFIABLE-AS-STATED | GrammarMinimum unfetched. | open obligation: refetch |
| K055 | 2§2E | SeparationProgress strict-run scope | UNVERIFIABLE-AS-STATED | SeparationProgress unfetched. | open obligation: refetch |
| K056 | 2§2E | PricedRuns two-stage scope | UNVERIFIABLE-AS-STATED | PricedRuns unfetched. | open obligation: refetch |
| K057 | 2§2E | MinimumReportWidth label scope | BULLSHIT | Already retained in source: comment l.149 'This counts distinct available report labels, not alphabet glyphs or word lengths' + unaryCode control (l.236-249, one glyph arbitrary lengths). Kimi §1 itself credits the control; §2E re-lists it as issue. | no-fix-needed |
| K058 | 2§2E | SubsetSchedule power-of-two cap scope | UNVERIFIABLE-AS-STATED | LiftSchedules unfetched. | open obligation: refetch |
| K059 | 2§2E | SourceMinimumRSI program-family scope | UNVERIFIABLE-AS-STATED | SourceMinimumRSI unfetched. | open obligation: refetch |
| K060 | 2§2E | finite by-decide bands scope | PARTIALLY LEGITIMATE | Verified instance: ReportFibers.two_state_band := twoStateBand=true ∧ 4^5=1024 by decide (l.312) — exactly the enumerated band, and statement says so. GuardedQuery/CodeArena unfetched. No overclaim in verified statement. | no-fix-needed (verified part) |
| K061 | 2§2F | no grammar-wide glyph minimum | BULLSHIT | As defect: none asserted; boundary already in FiniteReportWidth/ReportCapacity (HasCapacity = Fin-code capacity, l.83). Sound advice, not an issue. | no-fix-needed |
| K062 | 2§2F | no analytic completion | BULLSHIT | No defect asserted by Kimi; arithmetic files unfetched. | no-fix-needed |
| K063 | 2§2F | no algebraic closure | BULLSHIT | No defect asserted; unfetched. | no-fix-needed |
| K064 | 2§2F | no Heron convergence | PARTIALLY LEGITIMATE | Identity≠contraction is the right fence (supplied: heron_step_residual algebraic only; HeronControls non-contraction witnesses). Source unfetched. | open obligation: refetch to confirm fences |
| K065 | 2§2F | no physical continuum | BULLSHIT | No defect asserted; cf. K028/K037 headers already fence physical reading. | no-fix-needed |
| K066 | 2§2H | auditing uneven (batch 2) | PARTIALLY LEGITIMATE | Verified in available subset: Observation 23 #print axioms, FiniteReportNormalForm 5, ReportCapacity 2 vs Collision/FiniteReportWidth/ObserverResolution/ReportFibers 0. | open obligation: allowlist |
| K067 | 2§2H | Paper000Relational axiom-checked claim, no #print axioms | UNVERIFIABLE-AS-STATED | Paper000Relational unfetched (429). If docstring claims axiom-checking with no commands, that is a mislabelled-evidence defect — highest-value refetch in batch 2. | open obligation: refetch first |
| K068 | 2§2H | AuthorityEffect/open-frontier Booleans are documentation | PARTIALLY LEGITIMATE | True and not claimed otherwise in available source (K024). HeronControls settledInCore unfetched. | no-fix-needed |
| K069 | 2§3 | Tally fragmentation improved | UNVERIFIABLE-AS-STATED | GeneratedTallyLaws unfetched. | open obligation: refetch |
| K070 | 2§3 | Signed arithmetic improved | UNVERIFIABLE-AS-STATED | BalanceCompletion unfetched. | open obligation: refetch |
| K071 | 2§3 | Ratio interpretation connected | UNVERIFIABLE-AS-STATED | RatioResidual/RatioInterpretation unfetched. | open obligation: refetch |
| K072 | 2§3 | Observer duplication partially addressed | PARTIALLY LEGITIMATE | Verified: Observer.toKernel + obsSetoid_eq_zeroSetoid rfl. ObsDescentBridge/ObservationCompat unfetched. | no-fix-needed |
| K073 | 2§3 | Collision now reviewable | LEGITIMATE | Collision fetched locally (size-matched): imports Obstruction, header 'Collision is Aleph.Obstruction.O. This file does not give a second equation.' | no-fix-needed |
| K074 | 2§3 | Dependency discipline unresolved | PARTIALLY LEGITIMATE | Later-address imports verified (K003; FiniteReportWidth imports 0.2.4.9.0.InstitutionRecovery). Load-conflict part unverified (K039). | open obligation: manifest |
| K075 | 2§3 | No physical origin/necessary continuation/host elimination | PARTIALLY LEGITIMATE | Consistent with verified headers (Mark, AuthIncompleteness, PrimitiveDifference). Full-batch claim exceeds fetched subset. | no-fix-needed |
| K076 | 2§4 | PROPOSAL row: 8 proposed files (2,3,5,6,7,8,9,10; #1,#4 absent) | PROPOSAL | Not adjudicated as issues. #6 ObserverCore partly done (K049/K072); #2 GuardedReachPath is K046's fix shape. | no-fix-needed |

## Staged fixes (comment-only, statement-preserving)

- `stage/fm/lean/Aleph/0.0.2.3.0.PrimDiff.lean` — 3 comment narrowings: no_witness_on_subsingleton (≥2 distinct, not exactly 2), collapse_unobstructed_without_fidelity boundary, const_presentation_unfaithful boundary. Compiles standalone, Lean 4.35.0, exit 0.
- `stage/fm/lean/Aleph/0.0.2.3.1.PrimitiveCore.lean` — located_classical cost doc (decidability/EM; axiom dependency [propext, Classical.choice, Quot.sound] verified by extracted #print axioms) + matrixCells metadata boundary. Compiles in /tmp build root with PrimDiff olean, exit 0.
- `stage/fm/lean/Aleph/0.0.0.0.4.Refinement.lean` — joint_least boundary (separation consequence, no preorder packaged). Compiles in /tmp build root with Mark→Relation→Reports→Obstruction chain, exit 0.

Compile checks (Lean 4.35.0, ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean): Mark, AuthIncompleteness, PrimDiff, ObserverResolution (deprecation warnings only), ReportFibers standalone exit 0; staged chain above exit 0. Files importing Aleph modules without oleans otherwise compile-unverified. No sorry/admit in any available source (grep). No floats in any fix.

## GitHub fetches made

6 successful get_file_contents (listed above), 1 failed with HTTP 429 (TeachingInterface), then stop. Plus 1 status call.

## Open obligations (exact scope)

1. Refetch after rate-limit reset, priority: Paper000Relational (K067, possible mislabelled evidence), TwoPointIndexObstruction (K043/44), SourceCertifiedGuardedTransitionPlanner (K045-47), the 9 load-conflict files + ReadingFClasses + TransportObstruction (K039-41), DiffInterface (K008/K017/K033), PrimitiveVocabulary (K002/K010/K019/K036), ExtensionLabels (K018), OccurrenceSupport/PointedInitiality (K004/K026/K029/K030/K032).
2. Dependency/load manifest (K005/K042/K074) — large, owner decision.
3. Crosswalks instead of renames: Irrefl (K006), S2 (K007), descent (K012); inductive matrix cells (K020); axiom allowlist (K022/K066).
4. No duplicate owners created; no Discovery/** edits; deferred-to-owner: none in this slice.


---

<!-- slice: slice_101-200.md -->

# Kimi Aleph review — adversarial triage slice, Files 101–200

AuthorityEffect: None. No push/PR/merge. Kimi review unedited. No `Discovery/**` touched.
Main `cf80c893` as supplied (not re-verified — see 429 fence).

## Headline fence: GitHub 429 hard stop

Fetches via `/opt/hatch/bin/github call-read-tool get_file_contents`
(owner `dbccpage`, repo `omega_codex`) succeeded for 6 files, then returned
`HTTP 429: too many requests` at `0.3.5.0.7.WindowCapacity.lean`.
Per instructions all GitHub calls stopped there. **Consequence: 58 of 78 rows are
UNVERIFIABLE-AS-STATED** — not because Kimi is wrong, but because the actual source
was not fetched and Kimi's assertion is not evidence. No row is called BULLSHIT
without fetched source refuting it; on the fetched subset Kimi was accurate
(11 LEGITIMATE, 7 PARTIALLY LEGITIMATE, 0 BULLSHIT), with the recurring pattern
that the "issue" is already explicitly self-fenced in the source header, so the
residual defect is manifest/summary discipline, not a hidden overclaim.

## Lettering gaps in Kimi's own text (observation)

- Batch 101–150 §2 runs B–G; there is no §2A, although the intro promises
  "one concrete constructor-pattern elaboration problem". That claim has no
  lettered section and no target declaration in the batch text: UNVERIFIABLE-AS-STATED, owed a target from Kimi/Jeremy.
- Batch 151–200 §2 runs A, F, G, H, I; B–E are absent, although the intro mentions
  "an unfinished witness-fuel bound" and "names broader than their statements"
  beyond LPSolution. Same status: no target, unverifiable as stated.

## Counts

78 rows: LEGITIMATE 11, PARTIALLY LEGITIMATE 7, BULLSHIT 0,
UNVERIFIABLE-AS-STATED 58, PROPOSAL 2 (one grouped row per batch §4).

## Fetches (actual)

Succeeded: `0.2.4.9.0.InstitutionRecovery.lean` (partial output, head incl.
Image/FiberConstant/recoverable_iff_fiber_constant),
`0.3.0.5.0.PricedFeatureSearch.lean` (347 lines, full),
`0.2.5.0.11.PartnerWalkObservation.lean` (114),
`0.3.5.0.2.DecisionMemory.lean` (147),
`0.3.5.0.5.SuccessionDuration.lean` (114),
`0.3.5.0.6.SupplyAndDemand.lean` (103).
Then 429 at WindowCapacity; ~44 further planned fetches not attempted.
Compile: none — the one staged file imports `Aleph.«0.2.1.2.0.FeatureReports»`
and `Std.Data.HashSet.Basic`, so compile-unverified without oleans;
Lean 4.35.0 binary confirmed present (`lean --version`).
Staged change is comment-only, statement-preserving.

## Staged fix

`stage/fm/lean/Aleph/0.3.0.5.0.PricedFeatureSearch.lean` — full copy with a
9-line boundary note added to the module header (K101-B1/B5/B6/B7):
no search→replay theorem, no exhaustive/witnessed completeness, no greedy
partial correctness, counters unproved, `Verdict.repaired` ≠ minimal/tie-complete,
`checked_image_adequate` hypothesis external to `validPublic`.
Diff: comment lines only; no statement changed. Compile-unverified (imports).

No other fix staged: every other LEGITIMATE/PARTIALLY row is either already
self-fenced in source (C1–C4, F7, S1-101), a large obligation (B1–B6 theorems,
audit allowlist, manifest), or lacks a full fetched copy to stage (E1).

## Issues table

| ID | Kimi anchor | Target | Verdict | Evidence (actual source / fence) | Fix status |
|---|---|---|---|---|---|
| K101-B1 | §2B | PricedFeatureSearch.search/replay | LEGITIMATE | Fetched file (347 lines): grep shows theorems check_iff, checked_image_adequate, pool_refusal, noAffordableCover_iff, blockedPair_sound + FourCases; no theorem mentioning both search and replay. search (l.237) and replay (l.289) are separate defs. | Staged boundary note; obligation: search→replay soundness theorem per policy |
| K101-B2 | §2B | exhaustive (private, l.154) | LEGITIMATE | exhaustive loops masks [:2^m], records via Best.record; no correctness/completeness/minimum/ties theorem in file. | Obligation: mask/summary spec + exhaustive soundness/completeness, minimality and tie-completeness separate |
| K101-B3 | §2B | witnessed (private, l.173) | LEGITIMATE | Branch/prune/dedup (enqueued HashSet)/2^m iteration bound present in code; no completeness theorem. | Obligation as B2 for witnessed |
| K101-B4 | §2B | greedy (private, l.201) | LEGITIMATE | greedy returns Best or {}; search maps empty greedy winners to .unsupported (l.254); no partial-correctness theorem for successful greedy result. | Obligation: greedy success ⇒ check passes (partial correctness only) |
| K101-B5 | §2B | SearchWork counters (l.135) | LEGITIMATE | subsetEvaluations/distinctSubsets/peakPending/instrumentReads updated by visit/search (instrumentReads:=2*m*announced.length stipulated l.243); no accounting specification theorem. | Obligation or rename as unproved counters; staged note |
| K101-B6 | §2B | Verdict.repaired / replayWithin .covers (l.258/269) | LEGITIMATE | replayWithin .covers checks only: nonempty, Nodup, 0<mask<2^m, each certificate? (check=true), equal cost among listed. No comparison against unlisted masks ⇒ repaired ≠ minimal, tie list may be incomplete. Concrete: any single passing expensive plan yields .repaired even if a cheaper passing mask exists. | Staged boundary note; obligation: minimality field/theorem distinct from repaired |
| K101-B7 | §2B | checked_image_adequate / validPublic | PARTIALLY LEGITIMATE | True: theorem (l.52) takes access : t.announced = announce t.base need as hypothesis; validPublic (l.232) checks prices>0, Nodup, a<b∧base equal — no need field exists in Access. But this is the declared design (header: 'public task has no field for need values'), not a hidden flaw; hypothesis is explicit, not smuggled. | Staged note making boundary explicit; no code change |
| K101-C1 | §2C | PartnerWalkObservation imports | PARTIALLY LEGITIMATE | Fetched header verbatim: 'This module is not imported from Aleph.lean. PartnerOrbitCoverage is not a lake root.' Import Aleph.«1.2.0.0.38.PartnerOrbitCoverage». True but already self-fenced in source; defect is only absence of a manifest. | Obligation: dependency manifest (proposal); no source fix needed |
| K101-C2 | §2C | DecisionMemory imports | PARTIALLY LEGITIMATE | Fetched: imports KeepEndorsement, EmbeddedLimits, Aleph.LggrVIII; header: 'LGGR.LggrVIII is not a module of this package… do not support an inference that needs that import.' True, self-fenced. Note Kimi's 'LGGR.LggrVIII' vs actual import name Aleph.LggrVIII. | Manifest obligation |
| K101-C3 | §2C | SuccessionDuration imports | PARTIALLY LEGITIMATE | Fetched header: 'WitnessedDifference.RungRoundCounts is not a lake root'; import Aleph.«1.1.0.0.154.RungRoundCounts». True, self-fenced. | Manifest obligation |
| K101-C4 | §2C | SupplyAndDemand imports | PARTIALLY LEGITIMATE | Fetched header: 'AutonomousStepping is not a lake root. It also imports pfp Derivation modules, which declare the same Derivation names as Aleph.«0.0.2.3.3.DerivationBasic». The joint environment does not support that load.' Imports Derivation.Erasure/Ext + Ignition + AutonomousStepping. True, self-fenced. | Manifest obligation; do not aggregate environments |
| K101-C5 | §2C | WindowCapacity (non-root LocalStrategyCapacity + Derivation conflict) | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Pattern in fetched C1–C4 (self-fenced headers) makes plausibility high but that is not verification. | Owed: fetch + header/import grep after 429 clears |
| K101-C6 | §2C | ObservedCycles imports Archive.Passage / WitnessedDifference.SimulationCycleCollapse | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Pattern in fetched C1–C4 (self-fenced headers) makes plausibility high but that is not verification. | Owed: fetch + header/import grep after 429 clears |
| K101-C7 | §2C | DistinctionTransports broad external dependency web | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Pattern in fetched C1–C4 (self-fenced headers) makes plausibility high but that is not verification. | Owed: fetch + header/import grep after 429 clears |
| K101-C8 | §2C | Numeric order ≠ dependency order (BypassContact→FixedCueResponse; ColumnInstallation→PassageReadings) | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Pattern in fetched C1–C4 (self-fenced headers) makes plausibility high but that is not verification. | Owed: fetch + header/import grep after 429 clears |
| K101-D1 | §2D | SingleValued/Recovers/Graph/collision in FourStartingPoints vs PartialObservation | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Duplication requires statement-level comparison of both owners; not done. | Owed: two-sided fetch + statement diff; no duplicate-owner creation meanwhile |
| K101-D2 | §2D | FiberConstant in InstitutionRecovery vs Papers009to014 (+ earlier observer/kernel) | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. InstitutionRecovery side fetched: FiberConstant C q := ∀ x x', C x = C x' → q x = q x' (namespace InstitutionalReasoning); Papers009to014 side unfetched, equivalence unproved. Duplication requires statement-level comparison of both owners; not done. | Owed: two-sided fetch + statement diff; no duplicate-owner creation meanwhile |
| K101-D3 | §2D | list readout in BeliefTransport/JointReports/learner-report modules | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Duplication requires statement-level comparison of both owners; not done. | Owed: two-sided fetch + statement diff; no duplicate-owner creation meanwhile |
| K101-D4 | §2D | endorsement memory in DecisionMemory vs DistinctionTransports | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. DecisionMemory side fetched (147 lines, Memory/retain/advance); DistinctionTransports side unfetched. Duplication requires statement-level comparison of both owners; not done. | Owed: two-sided fetch + statement diff; no duplicate-owner creation meanwhile |
| K101-D5 | §2D | pair enumeration/filter/census across ledger & learner files | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Duplication requires statement-level comparison of both owners; not done. | Owed: two-sided fetch + statement diff; no duplicate-owner creation meanwhile |
| K101-D6 | §2D | PoolCapacity mark-track bound vs LearnerRun pool-index invariant | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Duplication requires statement-level comparison of both owners; not done. | Owed: two-sided fetch + statement diff; no duplicate-owner creation meanwhile |
| K101-E1 | §2E | InstitutionRecovery.Image docstring | LEGITIMATE | Fetched docstring: 'in bijection with the set of attained values'; def Image C := Quot (fun x x' => C x = C x'). No Equiv/range construction in fetched portion; recoverable_iff_fiber_constant does not need it. (Full file unfetched due 429 — a later Equiv in the same file would refute; grep owed.) | Owed: full fetch/grep; then either prove Image C ≃ {y // ∃ x, C x = y} (core-only, Quot.lift) or narrow docstring. Not staged: no full copy available |
| K101-E2 | §2E | LearnerRun.retract name vs drop-latest behaviour | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch; if confirmed, bounded rename/doc-scope fix |
| K101-E3 | §2E | DistinctionTransports.cotrans_automatic_on_two + Fin 3 minimality prose | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch; if confirmed, bounded rename/doc-scope fix |
| K101-E4 | §2E | MemoryConflict 'two-stage stratified Liar' / poolLearn scope | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch; if confirmed, bounded rename/doc-scope fix |
| K101-E5 | §2E | Paper001Contextual.pass_leaves_action_unmarked second conjunct (1==0)=false | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch; if confirmed, bounded rename/doc-scope fix |
| K101-E6 | §2E | Paper002Institutions boundedSearch/separateStatus as classifier outcomes, not certificates | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch; if confirmed, bounded rename/doc-scope fix |
| K101-F1 | §2F | FinitePractice.receipt_* closed/stipulated | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + classify each receipt recomputed/supplied |
| K101-F2 | §2F | RecordedReceipts.receipt_memory_* unfold counted, not replay | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + classify each receipt recomputed/supplied |
| K101-F3 | §2F | RecordedReceipts.poolResidual stipulated | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + classify each receipt recomputed/supplied |
| K101-F4 | §2F | LearnerRun.receipt_climb_from_empty_pool closed 4-occasion | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + classify each receipt recomputed/supplied |
| K101-F6 | §2F | Paper001/002, Papers004to008, Papers009to014 mostly closed checks | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + classify each receipt recomputed/supplied |
| K101-F5 | §2F | PricedFeatureSearch FourCases checks | PARTIALLY LEGITIMATE | Fetched: FourCases theorems are by decide on Access 4 5 fixture (three_tied_repairs etc.), except repaired_report's adequacy component which uses checked_image_adequate generally. Kimi's 'four-case' label is roughly right; closed-fixture status is already evident from namespace/docstrings, not mislabelled as general. | Staged boundary note covers search scope |
| K101-F7 | §2F | authorityEffect:=false / AuthorityEffect: None declarations | LEGITIMATE | Fetched headers of PartnerWalk/DecisionMemory/Succession/SupplyAndDemand literally contain 'AuthorityEffect: None.' as comment text — a declaration, not a checked absence of effects. Logically correct; also exactly the standing convention (AuthorityEffect: None), so not a source defect per se. | No fix; keep relationship (declared) vs verification (none) separate in summaries |
| K101-G1 | §2G | Paper001Contextual axiom-checked claim, no #print axioms | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + grep '#print axioms' counts |
| K101-G2 | §2G | InstitutionRecovery no axioms audit | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Fetched portion of InstitutionRecovery shows no #print axioms; full-file grep owed. | Owed: fetch + grep '#print axioms' counts |
| K101-G3 | §2G | DistinctionTransports prints only final receipt | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + grep '#print axioms' counts |
| K101-G4 | §2G | Paper modules generally no audit commands | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + grep '#print axioms' counts |
| K101-G5 | §2G | #print axioms is not an allowlist | LEGITIMATE | Methodologically true regardless of source: printing does not compare against an allowed set (constructive/Quot/funext/classical/inherited). Fetched files do print (PartnerWalk 4, DecisionMemory 6, Succession 3, SupplyAndDemand 10) with no allowlist check in-file. | Obligation: uniform audit harness with allowlist; not a per-file defect |
| K101-S1 | §3 | truth of physical/institutional records | PARTIALLY LEGITIMATE | InstitutionRecovery header fetched: 'These proofs do not assert truth of records, operational authorization, or empirical efficacy.' Source already fences this; §3 is a correct scope caution, not evidence of an overclaim in source. | No fix |
| K101-S2 | §3 | empirical identification of person/hand/motor/intention | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. §3 asserts non-establishment; whether any source comment overclaims the contrary is unchecked. | Owed: fetch target files (Passage, Paper002, ContextProgram, LearnerRun) and grep overclaim language |
| K101-S3 | §3 | operational authorization from Boolean classifier | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. §3 asserts non-establishment; whether any source comment overclaims the contrary is unchecked. | Owed: fetch target files (Passage, Paper002, ContextProgram, LearnerRun) and grep overclaim language |
| K101-S4 | §3 | necessity of supplied roster/demands/program/policy | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. §3 asserts non-establishment; whether any source comment overclaims the contrary is unchecked. | Owed: fetch target files (Passage, Paper002, ContextProgram, LearnerRun) and grep overclaim language |
| K101-S5 | §3 | termination of passage driver / second-order learner | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. §3 asserts non-establishment; whether any source comment overclaims the contrary is unchecked. | Owed: fetch target files (Passage, Paper002, ContextProgram, LearnerRun) and grep overclaim language |
| K101-S6 | §3 | optimality of priced search (=B6) | LEGITIMATE | Duplicate of K101-B6, verified there. | See B6 |
| K101-S7 | §3 | observer-free cosmology / universe beginning; genesisP, no_outside_operational, replay_deterministic as congruence | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. §3 asserts non-establishment; whether any source comment overclaims the contrary is unchecked. | Owed: fetch target files (Passage, Paper002, ContextProgram, LearnerRun) and grep overclaim language |
| K101-PROP | §4 | Proposals: priced-search semantics; general replay/termination; Image/range equivalence + core consolidation | PROPOSAL | Grouped per instructions; not defects. Note proposal 3 overlaps E1/D. | — |
| K151-A1 | §2A | ObjectiveGap LPSolution / lp_zero_duality_gap_optimality name | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. A2 is mathematically plausible (forward inequality under ≥0) but the actual statement/hypotheses are unchecked — direction/hypothesis check owed. | Owed: fetch; if confirmed, bounded rename (statement-preserving) / hypothesis weakening (statement change, flag) |
| K151-A2 | §2A | rat_scale_monotonic needs only nonneg scale | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. A2 is mathematically plausible (forward inequality under ≥0) but the actual statement/hypotheses are unchecked — direction/hypothesis check owed. | Owed: fetch; if confirmed, bounded rename (statement-preserving) / hypothesis weakening (statement change, flag) |
| K151-F1 | §2F | SignedRadical sign/radicand pair, no sqrt/multiplication semantics | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch ConditionalDensityLift/DualWitnessXi/Checks; statement-level check |
| K151-F2 | §2F | SquaredXi.eval arbitrary root; squaredXi_upper needs only nonnegativity | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch ConditionalDensityLift/DualWitnessXi/Checks; statement-level check |
| K151-F3 | §2F | DensityLift.trace_one = weightSum identity, not diagonal Fin-sum | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch ConditionalDensityLift/DualWitnessXi/Checks; statement-level check |
| K151-F4 | §2F | ConditionalDensityChecks scale/negation invariance only on examples | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch ConditionalDensityLift/DualWitnessXi/Checks; statement-level check |
| K151-G1 | §2G | HorizonCertificates → GenesisAtlas.Ch04_HorizonAndEndogenous | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. External-interface existence/scope unchecked; note OccurrenceSupport also exists inside Aleph listing (0.2.0.1.0.OccurrenceSupport.lean) — whether import is that or external is exactly what fetch must settle. | Owed: fetch imports/headers; manifest obligation |
| K151-G2 | §2G | ObjectiveGap → ProjectionObstruction.DualWitness.ZeroGap | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. External-interface existence/scope unchecked; note OccurrenceSupport also exists inside Aleph listing (0.2.0.1.0.OccurrenceSupport.lean) — whether import is that or external is exactly what fetch must settle. | Owed: fetch imports/headers; manifest obligation |
| K151-G3 | §2G | CirculationBounds → LpCochains | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. External-interface existence/scope unchecked; note OccurrenceSupport also exists inside Aleph listing (0.2.0.1.0.OccurrenceSupport.lean) — whether import is that or external is exactly what fetch must settle. | Owed: fetch imports/headers; manifest obligation |
| K151-G4 | §2G | LicensedFrames/FiniteLadderReadings → OccurrenceSupport | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. External-interface existence/scope unchecked; note OccurrenceSupport also exists inside Aleph listing (0.2.0.1.0.OccurrenceSupport.lean) — whether import is that or external is exactly what fetch must settle. | Owed: fetch imports/headers; manifest obligation |
| K151-G5 | §2G | PresentationTransport → WitnessedDifference.* / UniversalImageDescent | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. External-interface existence/scope unchecked; note OccurrenceSupport also exists inside Aleph listing (0.2.0.1.0.OccurrenceSupport.lean) — whether import is that or external is exactly what fetch must settle. | Owed: fetch imports/headers; manifest obligation |
| K151-G6 | §2G | SuppressionCorrection/SourceInquiryBoundary earlier-batch deps | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. External-interface existence/scope unchecked; note OccurrenceSupport also exists inside Aleph listing (0.2.0.1.0.OccurrenceSupport.lean) — whether import is that or external is exactly what fetch must settle. | Owed: fetch imports/headers; manifest obligation |
| K151-H1 | §2H | CoordinateWiseGauge vs SignedCoordinateGauge induction infrastructure | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Two-sided statement comparison owed. | Owed: fetch both sides |
| K151-H2 | §2H | list/finite sums in CoordinateWiseGauge/ContractiveObservers/XiArithmetic/CycleQuotient | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Two-sided statement comparison owed. | Owed: fetch both sides |
| K151-H3 | §2H | defect transfer ProjectionVisibility vs LipschitzDefect | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Two-sided statement comparison owed. | Owed: fetch both sides |
| K151-H4 | §2H | FiniteGenesisExamples restates bypass/partner-orbit/authorization/collision | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Two-sided statement comparison owed. | Owed: fetch both sides |
| K151-H5 | §2H | reserve/authorization arithmetic SourceInstitution/AtlasSpineLinks/ResearchDossiers | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Two-sided statement comparison owed. | Owed: fetch both sides |
| K151-H6 | §2H | listed-history recovery vs earlier quotient/fiber interfaces | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Two-sided statement comparison owed. | Owed: fetch both sides |
| K151-I1 | §2I | TestCivWitnessIndependence few/no audit commands | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + grep audit/decide counts |
| K151-I2 | §2I | FiniteExhaustion few/no audit commands | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + grep audit/decide counts |
| K151-I3 | §2I | WeightedDiscreteCoarea few/no audit commands | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + grep audit/decide counts |
| K151-I4 | §2I | IsingRingPurity few/no audit commands | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + grep audit/decide counts |
| K151-I6 | §2I | by decide / decide +kernel closed, not general | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. | Owed: fetch + grep audit/decide counts |
| K151-I5 | §2I | #print axioms not an allowlist; output uninspected | LEGITIMATE | Same methodological point as K101-G5; Kimi itself states no output inspected — relationship vs verification correctly separated by Kimi here. | Audit-harness obligation |
| K151-S1 | §3 | empirical witness independence / continuity of personal identity | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Whether source comments overclaim beyond statements is unchecked. | Owed: fetch named files, compare comment vs statement |
| K151-S2 | §3 | operational authorization from Boolean protocol fields | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Whether source comments overclaim beyond statements is unchecked. | Owed: fetch named files, compare comment vs statement |
| K151-S3 | §3 | real normed/Hahn–Banach/Banach/compact-operator theorems | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Whether source comments overclaim beyond statements is unchecked. | Owed: fetch named files, compare comment vs statement |
| K151-S4 | §3 | general analytic alternating-Ising formula from size-4/6 | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Whether source comments overclaim beyond statements is unchecked. | Owed: fetch named files, compare comment vs statement |
| K151-S5 | §3 | physical clocks / Hamiltonian dynamics / necessary projected evolution | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Whether source comments overclaim beyond statements is unchecked. | Owed: fetch named files, compare comment vs statement |
| K151-S6 | §3 | unique genesis / origin at no time / necessary continuation; FiniteGenesisExamples, RelativeClocks, ProjectedEvolution supplied-input scope | UNVERIFIABLE-AS-STATED | Source not fetched: GitHub 429 hard stop (see Fetches) forbade further calls; Kimi's assertion alone is not evidence, and name-match ≠ equivalence. Whether source comments overclaim beyond statements is unchecked. | Owed: fetch named files, compare comment vs statement |
| K151-PROP | §4 | Proposals: FiniteExhaustion certificate packaging; AnchoredCycle↔coarea; symbolic-density semantic interface | PROPOSAL | Grouped per instructions; not defects. Proposal 3 overlaps F1–F4. | — |

## Open obligations (exact scope)

1. **Re-fetch after 429 clears** (bounded, in this order): WindowCapacity,
   ObservedCycles, DistinctionTransports, BypassContact, ColumnInstallation,
   FourStartingPoints, PartialObservation, Papers009to014, BeliefTransport,
   JointReports, LearnerRun, ActivePairLedger, PoolCapacity, MemoryConflict,
   Paper001Contextual, Paper002Institutions, FinitePractice, RecordedReceipts,
   PracticeReceipts, Papers004to008, Passage, ObjectiveGap,
   ConditionalDensityLift, DualWitnessXi, ConditionalDensityChecks,
   HorizonCertificates, CirculationBounds, LicensedFrames, FiniteLadderReadings,
   PresentationTransport, SuppressionCorrection, SourceInquiryBoundary,
   CoordinateWiseGauge, SignedCoordinateGauge, ContractiveObservers,
   XiArithmetic, CycleQuotient, ProjectionVisibility, LipschitzDefect,
   FiniteGenesisExamples, SourceInstitution, AtlasSpineLinks, ResearchDossiers,
   TestCivWitnessIndependence, FiniteExhaustion, WeightedDiscreteCoarea,
   IsingRingPurity, RelativeClocks, ProjectedEvolution, SpectralSchatten,
   MaximalGaugeEndpoint; plus full InstitutionRecovery (E1/G2 grep).
   Each UNVERIFIABLE row above names its owed check.
2. **Priced search semantics** (K101-B): mask/summary spec; exhaustive and
   witnessed soundness+completeness; greedy partial correctness; SearchWork
   accounting; minimality/tie-completeness as fields distinct from
   `Verdict.repaired`; search→replay link per policy.
3. **Dependency manifest** (K101-C, K151-G): root / standalone /
   unavailable-import / mutually incompatible branches; do not aggregate.
   Fetched headers already carry the per-file facts; manifest is aggregation, not repair.
4. **Audit allowlist** (K101-G5, K151-I5): `#print axioms` output compared
   against constructive/Quot/funext/classical/inherited allowlist.
5. **E1**: prove `Image C ≃ {y // ∃ x, C x = y}` core-only or narrow docstring,
   after full-file grep confirms no existing Equiv.

## Fences

- Relationship vs verification kept separate throughout; supplied (Kimi) vs
  recomputed (fetched source) labelled per row.
- No Mathlib import suggested anywhere; no sorry/admit/axiom introduced;
  staged diff is comment-only.
- Duplication rows (D/H) not adjudicated on name match; two-sided statement
  comparison owed. No new owner created.
- §3 rows assess overclaim-in-source, not Kimi's scope caution itself; where
  source already fences (K101-S1) that is stated.


---

<!-- slice: slice_201-300.md -->

# Kimi Aleph review triage — slice Files 201–300 (batches 201–250, 251–300)

AuthorityEffect: None. No push/PR/merge. Kimi review unedited.
Main anchor cf80c893 (full cf80c893245e0de65906f4d519d406d766444569).
Collision fence honoured: no fm/lean/Aleph/Discovery/** target in either batch; nothing staged there.
§2 letters present: 201–250 = A,C,D,E,F,G,H,I,J (no B); 251–300 = A,B,C,D,F,G,H,I,J (no E).
§3 positive-summary lists are not defect assertions and are not rowed; every §3 negative/overclaim assertion is rowed (S/T). §4 = one grouped PROPOSAL row per batch.

## HARD FENCE — GitHub 429 (read first)

Exactly one source file was fetched successfully via
`/opt/hatch/bin/github call-read-tool get_file_contents` (dbccpage/omega_codex @ cf80c893…):
`fm/lean/Aleph/0.4.4.0.11.CapacityBound.lean` (11,554 chars; imports
Aleph.«0.4.4.0.121.SeparationCapacity», Aleph.«0.4.4.0.94.Pigeonhole»).
The next fetch batch hit **HTTP 429 too many requests** and fetching stopped
(hard stop per task + provider rule; no retries, no alternate route).
Consequence: every verdict depending on unfetched source text is
UNVERIFIABLE-AS-STATED or at most PARTIALLY LEGITIMATE (logic shape checked
standalone), however plausible. **Zero BULLSHIT verdicts are reachable on this
evidence** — that is a fence, not a finding that Kimi is right. Several
UNVERIFIABLE rows (esp. K251-A1/A2 missing imports, K201-A1/A2 headers) would
likely flip to LEGITIMATE on a successful fetch. Re-run this slice's fetch
list after the rate limit clears before acting on counts.

Fetch list owed (repo-relative, fm/lean/Aleph/ prefix): 0.4.4.0.{0,1,3,6,8,10,14,16,18,19,20,22,24,26,28,30,31,34,35,36,37,40,43,44,45,46,49,50,51,52,53,54}.lean and 0.4.4.0.{56,57,58,59,60,61,62,64,65,66,68,69,70,71,72,73,74,75,77,78,79,81,82,84,85,86,87,88,89,90,91,93,94,98,103}.lean (only those needed per row; listing ~/workspace/kimi_triage/work/aleph_listing.tsv confirms existence/sizes, incl. 0.4.5.0.78.TwentythirdCost, 0.4.4.0.109.RefusalFrontier, 0.4.4.0.142.Undo).

## Counts (83 rows)

- LEGITIMATE: 3
- PARTIALLY LEGITIMATE: 42
- UNVERIFIABLE-AS-STATED: 38
- BULLSHIT: 0 (unreachable under 429 fence — see above)
- By batch: 201–250 = 36 rows; 251–300 = 47 rows.

## Batch 201–250 §2

| ID | Anchor | Target | Verdict | Evidence / fence |
|---|---|---|---|---|
| K201-A1 | §2A | 19.ContactBridge,20.ContactKernel,22.ControllerCategory,24.CosmosBeginningChecks,28.Derivation,49.ForestAcyclicity headers | UNVERIFIABLE-AS-STATED | Headers not fetched (429 stop, below). Claim is source-text factual; listing confirms files exist only. |
| K201-A2 | §2A | 30.DiffAnchor,31/35/36/37 Compat,34.IsoBridge import Derivation.* / name clash | UNVERIFIABLE-AS-STATED | Imports/comments not fetched. Probes-as-evidence point is sound logic conditional on comments. |
| K201-A3 | §2A rec. | dependency manifest; numeric prefix ≠ import order; Fewest imports 0.4.5.0.78.TwentythirdCost | PARTIALLY LEGITIMATE | Listing confirms 45.Fewest and 0.4.5.0.78.TwentythirdCost exist; import line itself unfetched. Manifest is a proposal, not a defect. |
| K201-C1 | §2C | 10.CanonicalMinimizer: no minimizer construction/pruning | UNVERIFIABLE-AS-STATED | Absence claim over unfetched file. |
| K201-C2 | §2C | 10.CanonicalMinimizer docs read as executable canonicalization | PARTIALLY LEGITIMATE | Spec-vs-construction distinction is correct in shape; whether docs overclaim needs source. |
| K201-D1 | §2D | 11.CapacityBound local_view_can_separate comment | LEGITIMATE | VERIFIED in fetched source: docstring title 'locality hypothesis is load-bearing' but statement keeps ViewLocal, k=2,d=0,n=3<4, separates 1,2 — below-threshold non-vacuity, ViewLocal never dropped. |
| K201-D2 | §2D rec. | add nonlocal control above threshold | LEGITIMATE | Standalone Lean: id separates all distinct pairs; id does not factor through constant ball (checks_201-300.lean, LEAN_OK). Comment narrowed in stage instead of adding unverified Aleph-importing theorem. |
| K201-E1 | §2E | 16.Completion refusal_recordable sufficient not necessary | PARTIALLY LEGITIMATE | Logic verified by toy (cert_sufficient_not_necessary: prior∨cert, cert not necessary). Exact Aleph statement unfetched. |
| K201-E2 | §2E | 16.Completion refusal_non_absorbing scope | UNVERIFIABLE-AS-STATED | Which fields/predicates proved is source-factual, unfetched. |
| K201-F1 | §2F | 20.ContactKernel contactCells, only length=37 | PARTIALLY LEGITIMATE | Toy: length eq constrains no contents. 'Only theorem' absence claim unfetched. |
| K201-F2 | §2F | contact open_* strings not obligations | UNVERIFIABLE-AS-STATED | Source unfetched; string-vs-typed distinction sound in shape. |
| K201-G1 | §2G | 6.Blind blind_three_iff no G.n=3 | PARTIALLY LEGITIMATE | Toy first_three_blind_to_fourth: indices 0,1,2 predicate cannot classify larger carrier. Hypothesis absence unfetched. |
| K201-H1 | §2H | 50.ForestOracle IO checker, printed verdict ≠ theorem | UNVERIFIABLE-AS-STATED | Source unfetched; IO-vs-kernel distinction sound in shape. |
| K201-H2 | §2H | 51.ForestStatements only #check | UNVERIFIABLE-AS-STATED | Listing size 968B consistent with small file; contents unfetched. |
| K201-H3 | §2H | 50.ForestOracle global instance Inhabited Q | PARTIALLY LEGITIMATE | Global-instance duplication risk is generic-true; declaration itself unfetched. Bounded fix owed on fetch (local/scoped instance). |
| K201-I1 | §2I | 28.Derivation #print axioms inventory, no output ⇒ no allowlist | PARTIALLY LEGITIMATE | Correct evidence-class point: command presence ≠ output. Inventory contents unfetched. |
| K201-I2 | §2I | #check ≠ correctness beyond existing types | PARTIALLY LEGITIMATE | True but near-trivial; #check does kernel-check the referenced type elaborates. Not a defect in the files. |
| K201-I3 | §2I | choice-free / restricted-axiom comments unverified | UNVERIFIABLE-AS-STATED | Comments unfetched; no axiom output run (no oleans). |
| K201-I4 | §2I | Pigeonhole.pigeonhole, forestRP_inv, finite_common_scale, pointed-initiality as dependency assumptions | PARTIALLY LEGITIMATE | For Kimi's uncompiled review yes; categorically these are Lean dependencies, not assumptions, once compiled. CapacityBound source does import Pigeonhole and use pigeonhole (verified). |
| K201-J1 | §2J | renaming duplication Attachment/CountTransport/FormRenaming | PARTIALLY LEGITIMATE | Duplication factual part unfetched; consolidation recommendation ignores restatement provenance (verified CapacityBound header: restates source, keeps name/statement). One-owner refactor is an owner decision, not a bounded fix. |
| K201-J2 | §2J | collapse transport duplication datum/form/combined/extensional | PARTIALLY LEGITIMATE | As J1. |
| K201-J3 | §2J | finite sums/additive-hom duplication Core/BoundaryCancellation/Cochain/FreeAbelian | PARTIALLY LEGITIMATE | As J1. |
| K201-J4 | §2J | selector/fixed-point duplication Breaking/ContactKernel/presentation-naturality | PARTIALLY LEGITIMATE | As J1. |
| K201-J5 | §2J | string open-cell/status records in contact modules | PARTIALLY LEGITIMATE | Overlaps F1/F2; typed-status refactor is large, obligation below. |

## Batch 201–250 §3 + §4

| ID | Anchor | Target | Verdict | Evidence / fence |
|---|---|---|---|---|
| K201-S1 | §3 | no general probabilistic-gluing/Bell/contextuality from finite checks | PARTIALLY LEGITIMATE | Scope fence sound conditional on §1 description; 0.ProbabilisticGluing unfetched. |
| K201-S2 | §3 | no Turing completeness/halting/auth-as-physical-security | PARTIALLY LEGITIMATE | Fence sound in shape; no claimant for the strong reading identified — strawman risk. |
| K201-S3 | §3 | constitution not internally triggered/autonomous; interpreter metatheoretic | PARTIALLY LEGITIMATE | Conditional on 18.Constitution source, unfetched. |
| K201-S4 | §3 | no observer-free physical geometry from contact calculus | PARTIALLY LEGITIMATE | Fence; claimant not identified. |
| K201-S5 | §3 | no general analytic homology from three-term complexes | PARTIALLY LEGITIMATE | Conditional on 14.Cochain, unfetched. |
| K201-S6 | §3 | capacity bound not claimed tight | LEGITIMATE | VERIFIED: CapacityBound header 'No claim that k^(2d+1) is TIGHT… no matching lower bound proved, none claimed'; §4 'No threshold minimality or tightness is claimed.' |
| K201-S7 | §3 | no unique cosmic origin / necessary continuation | PARTIALLY LEGITIMATE | Fence; claimant not identified. |
| K201-S8 | §3 | 24.CosmosBeginningChecks initiality only in supplied pointed-relation category | UNVERIFIABLE-AS-STATED | Source unfetched. |
| K201-S9 | §3 | 1.Attachment lawful policies→trees, extensions diverge; no universe/time derived | UNVERIFIABLE-AS-STATED | Source unfetched. |
| K201-S10 | §3 | 8.Breaking permits empty/multi-orbit carriers | UNVERIFIABLE-AS-STATED | Source unfetched. |
| K201-S11 | §3 | 46.FidelityClosure begins with supplied translation network | UNVERIFIABLE-AS-STATED | Source unfetched. |
| K201-PROPOSAL | §4 | unify renaming/iso/reachable transport; join boundary to cochain/free-abelian; typed certificates + parameterized ProbabilisticGluing | PARTIALLY LEGITIMATE | Grouped proposal row per instructions. Directionally consistent with J/F/H; each is a large owner-level refactor, none bounded-staged here. |

## Batch 251–300 §2

| ID | Anchor | Target | Verdict | Evidence / fence |
|---|---|---|---|---|
| K251-A1 | §2A | 69.IsoCollapse no import, uses Derivation.Regime/Iso/Ctx | UNVERIFIABLE-AS-STATED | Source unfetched (429). If true, legitimate and bounded-fixable by adding the import — owed. |
| K251-A2 | §2A | 65.Initiality missing NoOutside import | UNVERIFIABLE-AS-STATED | As A1. |
| K251-A3 | §2A | 84.PDBridge depends on ProjectionObstruction.Factorization environment | UNVERIFIABLE-AS-STATED | Source unfetched. NOTE: not Discovery/**, so not collision-fenced, but import target unverified. |
| K251-A4 | §2A | 75.MathlibBridge comment-only, no declarations | UNVERIFIABLE-AS-STATED | Listing 1785B consistent; contents unfetched. Aleph/Mathlib boundary: comment-only bridge does not breach it. |
| K251-A5 | §2A rec. | manifest; provenance hashes ≠ dependency/axiom verification | PARTIALLY LEGITIMATE | Evidence-class point correct; manifest is proposal. |
| K251-B1 | §2B | 56.Generator generation_never_dries statement scope | UNVERIFIABLE-AS-STATED | Quoted statement shape would make point legitimate; source unfetched. |
| K251-B2 | §2B | 56.Generator finite_marks_outrun no strategy/import model | UNVERIFIABLE-AS-STATED | As B1. |
| K251-B3 | §2B | depth2_separates_near_ends_n4 / depth2_obstruction_n5 finite instances | UNVERIFIABLE-AS-STATED | As B1. |
| K251-B4 | §2B | 73.LocalStrategy Fires ignores _S | PARTIALLY LEGITIMATE | Quoted def in review; toy fires_ignores_strategy confirms definitional strategy-independence. Inherited-challenge reading makes it defensible — naming point only. |
| K251-B5 | §2B | g1_local_finite_alphabet_class third conjunct adds nothing beyond ¬Clears | PARTIALLY LEGITIMATE | Logic shape sound if statement as described; source unfetched. |
| K251-C1 | §2C | 58.GraphGenesis proposal_transports ≠ ProposalRecord transport | UNVERIFIABLE-AS-STATED | Return-type factual claim, unfetched. |
| K251-C2 | §2C | proposal_family_retains_ties isoMatch on wit only | UNVERIFIABLE-AS-STATED | As C1. |
| K251-D1 | §2D | 60.HigherStructure cutCensus counts only | UNVERIFIABLE-AS-STATED | Source unfetched. |
| K251-D2 | §2D | 60.HigherStructure round_creation_record last-event only | UNVERIFIABLE-AS-STATED | As D1. |
| K251-D3 | §2D | 65.Initiality minimum_unique_in_class no cost order | PARTIALLY LEGITIMATE | Toy unique_in_filter_not_global_min: filter-uniqueness ≠ cost minimality. Statement unfetched. |
| K251-D4 | §2D | 82.ObserverInventory collision_is_not_obstruction no CollapseCollision | UNVERIFIABLE-AS-STATED | Source unfetched. |
| K251-D5 | §2D | 77.Merge plain_states_stay_apart is Same↔SameState9 | UNVERIFIABLE-AS-STATED | As D4. |
| K251-D6 | §2D | 64.Inertia R2F_collapsed quantifies all Nat pairs incl. out-of-carrier | UNVERIFIABLE-AS-STATED | As D4; direction check owed (stronger quantification may be harmless/stronger, not weaker). |
| K251-F1 | §2F | 71.LadderGeneral WFComplex = arity+ascent only | PARTIALLY LEGITIMATE | Toy wf_not_facet_closed: arity/ascent does not imply facet closure. Definition unfetched. |
| K251-F2 | §2F | d4_demo/d2_zero_dims finite; general square-zero is BoundaryCancellation | PARTIALLY LEGITIMATE | Evidence-class distinction correct in shape; sources unfetched. |
| K251-G1 | §2G | 68/88-91 canonicalKey_classification needs wf+SetCollections | UNVERIFIABLE-AS-STATED | Hypotheses unfetched. |
| K251-G2 | §2G | common_orbitKey_iff_iso duplicate-freeness | UNVERIFIABLE-AS-STATED | As G1. |
| K251-G3 | §2G | canonicalBytes_classification words <2^64 | UNVERIFIABLE-AS-STATED | As G1. |
| K251-G4 | §2G | IsoCanon.iso_of_relabel_eq exact-equality only; gap closed later | UNVERIFIABLE-AS-STATED | As G1. |
| K251-G5 | §2G | 90.PaperSearch exhaustive ≠ budgeted/pruned/external agreement | PARTIALLY LEGITIMATE | Scope fence sound in shape; source unfetched. |
| K251-H1 | §2H | Regime/Ctx/derivable/collapsed duplicated Kernel/N9/N11 vs Derivation | PARTIALLY LEGITIMATE | As K201-J1: provenance/restatement discipline makes duplication partly intentional; drift-check point stands. Factual overlap unfetched. |
| K251-H2 | §2H | history/report factorization ListedHistorySummary/N11/Paper differ | PARTIALLY LEGITIMATE | As H1; differing defaults/choice is exactly why naive consolidation is unsafe. |
| K251-H3 | §2H | quotient barriers Observation/PDBridge/Paper/Paper000/19L57G1Quot | PARTIALLY LEGITIMATE | As H1. |
| K251-H4 | §2H | list/permutation/membership infrastructure repeated in canonical modules | PARTIALLY LEGITIMATE | As H1. |
| K251-I1 | §2I | 74.Map ReadBack3 relational not executable Option | UNVERIFIABLE-AS-STATED | Source unfetched; distinction-preservation, not defect. |
| K251-I2 | §2I | 78.N11 priced-gate: no REFUSE_INSUFFICIENT_FUNDS constructor | UNVERIFIABLE-AS-STATED | Absence claim, unfetched. |
| K251-I3 | §2I | 85.PDModels RawPrimitiveDifference no J011 laws, zero inert | UNVERIFIABLE-AS-STATED | Source unfetched. |
| K251-I4 | §2I | 57.GlobalLift allowedHard/allowedProposal arbitrary predicates | UNVERIFIABLE-AS-STATED | As I3. |
| K251-I5 | §2I | 66.InterpreterBoundary i0_status/openDenotationalBridge strings | UNVERIFIABLE-AS-STATED | As I3; overlaps K201-F2 pattern. |
| K251-J1 | §2J | #print axioms / Classical.choice claims, no outputs supplied | PARTIALLY LEGITIMATE | Evidence-class point correct (cf K201-I1); file contents unfetched. |
| K251-J2 | §2J | visible classical use GraphHomology/Paper declarations | UNVERIFIABLE-AS-STATED | Source unfetched. Kimi correctly says not a defect. |
| K251-J3 | §2J | Python/Rust/pin/external agreement outside evidence | PARTIALLY LEGITIMATE | Correct fence for a source-only review. |

## Batch 251–300 §3 + §4

| ID | Anchor | Target | Verdict | Evidence / fence |
|---|---|---|---|---|
| K251-T1 | §3 | no autonomous obstruction–repair–import cycle | PARTIALLY LEGITIMATE | Conditional on B1-B5; sources unfetched. |
| K251-T2 | §3 | no general all-depth generator conjecture | PARTIALLY LEGITIMATE | As T1. |
| K251-T3 | §3 | no Rice/halting/computable-authorization transport | PARTIALLY LEGITIMATE | Fence; claimant not identified. 75.MathlibBridge comment-only (A4) supports if verified. |
| K251-T4 | §3 | no Lean-vs-external canonical-search agreement | PARTIALLY LEGITIMATE | Cf G5. |
| K251-T5 | §3 | no general homology for guarded cell calculus | PARTIALLY LEGITIMATE | Cf F1/F2. |
| K251-T6 | §3 | no absolute no-outside / self-interpretation impossibility | UNVERIFIABLE-AS-STATED | 65.Initiality/66.InterpreterBoundary unfetched. |
| K251-T7 | §3 | no unique/natural repair, presentation, proposal, continuation | PARTIALLY LEGITIMATE | Fence in shape; sources unfetched. |
| K251-T8 | §3 | no physical universe/time/geometry/dynamics | PARTIALLY LEGITIMATE | Fence; claimant not identified. |
| K251-T9 | §3 | supplied carriers/interpreters/policies; genesis/emptyN declared, not ex nihilo | UNVERIFIABLE-AS-STATED | Declarations unfetched. |
| K251-PROPOSAL | §4 | round semantics for generator/G1; certify componentTotals+guarded complexes; normalized transport/provenance + machine-readable inventory | PARTIALLY LEGITIMATE | Grouped proposal row. Large owner-level work; none bounded-staged here. |

## Staged fixes

One bounded, statement-preserving fix staged (only fetched file):
`~/workspace/kimi_triage/stage/fm/lean/Aleph/0.4.4.0.11.CapacityBound.lean`
— docstring of `local_view_can_separate` retitled from "The locality
hypothesis is load-bearing" to "Below-threshold non-vacuity (not a
locality-necessity control)" plus 5 lines stating ViewLocal is kept, the
threshold is what is dropped, and the identity-view nonlocal control is not
proved in-module. No declaration/statement/proof changed. Diff is exactly
that docstring hunk (lines 243–255 region).
Compile status: **compile-unverified** — file imports Aleph modules, no oleans
available in this workspace; comment-only change, but not kernel-checked here.

No other fixes staged: all other legitimate-or-partial items either depend on
unfetched source (429) or are large owner-level refactors (typed contact
certificates K201-F, manifest/inventory K201-A3/K251-A5, de-duplication
K201-J/K251-H, round semantics K251-PROPOSAL). Open obligations, exact scope:
(1) re-fetch list above, re-verdict UNVERIFIABLE rows; (2) if K251-A1/A2
confirmed, add missing imports to 69.IsoCollapse / 65.Initiality (bounded);
(3) if K201-H3 confirmed, scope the Inhabited Q instance in 50.ForestOracle;
(4) optional: prove identity-view nonlocal control inside CapacityBound
(statement in checks file) once oleans/build available.

## Standalone checks

`~/workspace/kimi_triage/work/checks_201-300.lean` — Lean 4.35.0
(~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean), core only, no
sorry/admit/axiom, exit 0 (LEAN_OK). Toys: nonlocal_id_separates,
id_not_through_constant_ball (K201-D2), cert_sufficient_not_necessary
(K201-E1), length_eq_no_content (K201-F1), first_three_blind_to_fourth
(K201-G1), fires_ignores_strategy (K251-B4), unique_in_filter_not_global_min
(K251-D3), wf_not_facet_closed (K251-F1). These verify logical shape only,
labelled as such in-file; they do not verify Aleph statements.
Exact int/Nat only; no floats. Aleph/Mathlib boundary untouched.

## Relationship vs verification / supplied vs recomputed

Kimi's §1 summaries are SUPPLIED, not recomputed, except CapacityBound
(K201-D1, K201-S6, part of K201-I4) which was read in full fetched source.
Listing-derived existence/size facts are recomputed from aleph_listing.tsv.
Toy theorems are recomputed. Everything else is explicitly fenced above.


---

<!-- slice: slice_301-400.md -->

# Kimi Aleph review — adversarial triage slice Files 301–350 + 351–400
AuthorityEffect: None. No push/PR/merge. Review file unedited. Collision fence honoured: no `fm/lean/Aleph/Discovery/**` touched. Base named by parent: main `cf80c893` (short SHA accepted by get_file_contents `sha` param for the one successful fetch). IDs use batch labels (K301/K351) as instructed; note review numbering is offset from `aleph_numbered.tsv` (review 301 = numbered 305 `0.4.4.0.108.Refusal.lean`; review 351 batch runs `0.6.0.0.0.IntegerInterval`–`1.0.0.0.8.GenesisHottHorns`), so anchors are filenames/declarations, not listing numbers.
## Verdict rubric (relationship vs verification kept separate)
- **LEGITIMATE**: defect/gap established by fetched source, listing, or logic alone.
- **PARTIALLY**: Kimi's description/scope point is sound *conditional on its quoted statement/definition* (source unfetched, see 429 fence), and/or accurate but already fenced in-source, and/or a proposal/scope note rather than a defect. Conditional rows must be re-verified against source before any edit.
- **BULLSHIT**: false about the fetched source, or a strawman — demands a claim the file/review itself scopes away, or treats by-design structure (umbrella, declared fixture, positive result) as a defect.
- **UNVERIFIABLE-AS-STATED**: no anchor, vague, or an import/absence/comment claim that cannot be checked from the review and was not fetched. K301-A1 proves Kimi's supplied copies differ from repo imports, so import claims are unverifiable until fetched.
## Fetches and fences (read first)
- GitHub: `/opt/hatch/bin/github call-read-tool --name get_file_contents` owner `dbccpage`, repo `omega_codex`, `sha=cf80c893`. **One success**: `fm/lean/Aleph/0.4.4.0.126.StableContent.lean` (23913 chars extracted; blob SHA in response `4d8f7c643584bd54f037772fb7ee0a8ffbd174bc`), saved `work/src301_400/0.4.4.0.126.StableContent.lean`. Next request returned **HTTP 429 too many requests — hard stop**: no further GitHub requests made in this task, no retry via another route. All other source claims below are therefore conditional/unverifiable as marked; this is an evidence fence, not a finding that Kimi is right.
- Listing evidence (`aleph_listing.tsv`): WitnessedPackageComposition 460985 B, FiniteArithmeticReadouts 67949 B, ConstructionChecks 31364 B, AxiomReport 2859 B, umbrellas SecondRun/Twentysecond/Twentythird 1144/1481/1311 B, StableContent 24280 B.
- Lean: `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean` (4.35.0) on `work/slice_301-400_checks.lean` — **exit 0**, core only, no sorry/admit/axiom. Checks are standalone logic models (least-pair insufficiency, WFClass-shaped weakness, PacketTerminal/Bool-flag/classifier-ignored/constant-zero, Nat truncation + div-by-zero, MeshNode-shaped absurd bounds, <n vs <n+1, D-transitive/N-nontransitive, witValid Nat-list shape). They verify Kimi's *logic conditional on quoted definitions*, not that the definitions exist as quoted. **Compile-unverified**: every repo file (imports unavailable; StableContent imports `Aleph.«0.3.3.0.0.Passage»`, not fetched). No `#print axioms` run; axiom ceilings unverified.
- Boundaries: no Mathlib introduced or needed; exact Nat arithmetic in checks; no duplicate owners created; **staged fixes: none** — the only fetched file needs no fix, and staging edits to unfetched files would be fabrication. Bounded-fix candidates are queued below pending fetch.
## Counts
- Files 301–350: 54 rows — LEGITIMATE 1 , PARTIALLY 37 , BULLSHIT 6 , UNVERIFIABLE-AS-STATED 10
- Files 351–400: 78 rows — LEGITIMATE 0 , PARTIALLY 64 , BULLSHIT 7 , UNVERIFIABLE-AS-STATED 7
- **Total: 132 rows — LEGITIMATE 1 , PARTIALLY 101 , BULLSHIT 13 , UNVERIFIABLE-AS-STATED 17** (§2 lettered issues split by sub-target; §3 distinct assertions incl. duplicates cross-referenced; §4 one PROPOSAL row per batch.)
## Table
| ID | Anchor | Target | Verdict | Evidence | Action |
|---|---|---|---|---|---|
| K301-A1 | §2A 0.4.4.0.126.StableContent | no import, PrimitivePassage unresolved | BULLSHIT | FETCHED src: line1 `import Aleph.«0.3.3.0.0.Passage»`; header l.14 PrimitivePassage supplied by Passage; no unresolved note | none; Kimi supplied copy ≠ repo cf80c893 (imports stripped?) — poisons all import claims below |
| K301-A2 | §2A 0.4.4.0.117.RuleBridge | missing original Minimality import; transitive supply unestablished | UNVERIFIABLE-AS-STATED | unfetched; A1 shows supplied-copy imports unreliable | fetch queue Q1; do not edit imports blind |
| K301-A3 | §2A 0.4.4.0.145.WitnessedPackageComposition | external OmegaCodex/Computation/ProjectionObstruction/WitnessedDifference deps + unresolved BehavioralQuotient | UNVERIFIABLE-AS-STATED | unfetched; listing size 460985 B only | fetch header only Q1; manifest entry after fetch |
| K301-A4 | §2A 0.4.4.0.144.WirPrimitiveChecks | depends on environment outside batch | UNVERIFIABLE-AS-STATED | unfetched import claim; outside-batch ≠ defect (Aleph-internal deps expected) | fetch header Q2 |
| K301-A5 | §2A QubitReadout/TorusReadoutCost | depend on environments outside batch | UNVERIFIABLE-AS-STATED | unfetched; same as A4 | fetch headers Q2 |
| K301-A6 | §2A SecondRun/Twentysecond/Twentythird | import-only umbrellas, not independent proofs | BULLSHIT | as defect: umbrellas by design; listing 1144/1481/1311 B consistent; Kimi §1.3 itself calls SecondRun umbrella | none; manifest label 'umbrella' suffices |
| K301-A7 | §2A recommendation | manifest self-contained/internal/external/umbrella; direct imports match usage | PARTIALLY | sound proposal, not a source defect; cannot build manifest from stripped copies | obligation: manifest after fetch repair; no duplicate owner |
| K301-B1 | §2B 0.4.4.0.109.RefusalFrontier:min_witnessed_route_closes | comment 'unique minimum under two cost orders' vs theorem only minState data/rel/irreflexive | PARTIALLY | conditional on Kimi quote; source unfetched (429); logic: quoted type has no order/candidate/uniqueness — if quote accurate, comment overclaims | bounded fix after fetch: comment→'a smaller witnessed route' or prove orders+uniqueness (large) |
| K301-B2 | §2B 0.4.4.0.117.RuleBridge:rule_item_never_minimal | no MinimalValidResponse predicate or mu1/mu2 in type | PARTIALLY | conditional on Kimi quote; source unfetched (429); naming-vs-statement gap if accurate | bounded wrapper after fetch, reusing existing minimality owner if any (recover first) |
| K301-C1 | §2C 0.4.4.0.114.Represented:witValid/wit_all_lengths/wit_no_infinite | 'represented König failure' is Nat-list predicate, no Event/World/replay/kernel compatibility | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean check: witValid-shaped pred is Nat-list only | bounded relabel 'generic list/König example' after fetch; kernel version = new slice |
| K301-C2 | §2C Represented:progress_needs_budget | covers only .mark, not .addView | PARTIALLY | conditional on Kimi quote; source unfetched (429) | bounded doc/name fence after fetch |
| K301-D1 | §2D 0.4.4.0.138.TransitionTransport:least_pair_selection_not_congruent | proves collapsed+collapsed+renamed≠, not index-least either side | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean model: collapsed {(0,0),(0,1)}, (0,1) moved, not least | bounded rename or add leastness facts after fetch |
| K301-D2 | §2D TransitionTransport:validCount_rename | minima comment needs candidate-list totality/image coverage | PARTIALLY | conditional on Kimi quote; source unfetched (429); logic: image-count ≠ minima-count without coverage | bounded hypothesis/doc at packaging site after fetch |
| K301-E1 | §2E 0.4.4.0.137.TransitionAlphabet:WFClass | only live+protSubWit; no bounds/retention/coherence/dup-free | PARTIALLY | conditional on Kimi quote; source unfetched (429); Kimi admits file notes witnesses more coherent; Lean ToyWF admits incoherent state | name stronger store-coherent pred separately only if operational claims need it; do not weaken codebook thm |
| K301-E2 | §2E TransitionAlphabet:class_witness_sizes | list of sizes, not proof of minima | PARTIALLY | conditional on Kimi quote; source unfetched (429) | doc fence after fetch |
| K301-F1 | §2F StableContent:separation_breakable | refutes separation after one accepted refinement (scope) | PARTIALLY | FETCHED: l.476 thm exactly witness-borne; header l.53-63 already fences, audit-repair note | none — already fenced in source |
| K301-F2 | §2F StableContent:unprotected_separation_unstable | concrete one-step example | PARTIALLY | FETCHED l.510 decide conjunction; header calls it concrete instance | none |
| K301-F3 | §2F StableContent:unfunded_restricted_stable_not_protected | restricted fragment excl. admitOcc/setBudget/setLicense | PARTIALLY | FETCHED l.461; IsTraceExcludedEvent l.108; header: not countermodel to full stability | none |
| K301-F4 | §2F StableContent:openExactStabilityCharacterization | def : Prop, not theorem | PARTIALLY | FETCHED l.527; comment 'stated as proposition and NOT proved', header OPEN | none; exact characterization = open obligation, already owned here |
| K301-F5 | §2F 0.4.4.0.136.TraceAlgebra:same_store_observationally_equal | mutual asserted membership, not equality/full obs. equivalence | PARTIALLY | conditional on Kimi quote; source unfetched (429) | bounded rename/doc after fetch if accurate |
| K301-F6 | §2F TraceAlgebra:rewrite_not_complete | refutes completeness only for declared two-rule normalizer | PARTIALLY | conditional on Kimi quote; source unfetched (429); name already scoped to that system | doc fence; no 'no canonicalizer' reading |
| K301-F7 | §2F TraceAlgebra:ReplayEqvOn | must retain start-state predicate | PARTIALLY | scope note, conditional on Kimi quote; source unfetched (429) | none beyond doc |
| K301-G1 | §2G 0.4.4.0.123.SnCarrier:carrierCard/activeObstructions/cumulativeHistory | explicitly supplied sequences, not derived | PARTIALLY | conditional on Kimi quote; source unfetched (429); Kimi: explicitly supplied — declared fixture, not hidden defect | label fixture vs invariant in docs after fetch |
| K301-G2 | §2G SnCarrier:sectionLift/retractionDownMap | partial syntax maps, not stage process | PARTIALLY | conditional on Kimi quote; source unfetched (429) | scope doc; parser/dynamics = large new slice, not a fix |
| K301-G3 | §2G 0.4.4.0.125.SnTheorems:dual_ledger_independence_at_stage_4 | pair of definitional computations | PARTIALLY | conditional on Kimi quote; source unfetched (429) | doc fence after fetch |
| K301-G4 | §2G SnTheorems:ground_presentation_vs_carrier | proves wire='<>' ∧ carrierCard 0=0, not comment's length inequality | PARTIALLY | conditional on Kimi quote; source unfetched (429) | bounded: add length ineq to statement or fix comment, after fetch |
| K301-G5 | §2G SnTheorems:old_image_base | substantive uniform retraction theorem (positive) | BULLSHIT | no defect asserted; Kimi concedes substance | none |
| K301-H1 | §2H RegimeAction/SupplyErasure/Rounds+RuleBridge+TransitionTransport | three Regime owners: IsoSoundLean/GenesisCopy/Derivation | PARTIALLY | conditional on Kimi quote; source unfetched (429); distinct namespaces prevent silent confusion; bridge absence unverified | owner/bridge slice: recover canonical Derivation.Regime first, wrappers only for residue |
| K301-H2 | §2H PState developments | distinct PState in refusal vs passage modules | PARTIALLY | passage side FETCHED: StableContent PState from PrimitivePassage (Passage import); refusal side unfetched | bridge/owner note after fetch; namespaces already separate |
| K301-H3 | §2H reflState/reflective-chain | multiple presentations | UNVERIFIABLE-AS-STATED | no file/decl anchors given | none until anchored |
| K301-H4 | §2H 0.4.4.0.129.SupplyErasure GenesisCopy | results about copied transition, not Derivation.stepE without bridge | PARTIALLY | conditional on Kimi quote; source unfetched (429) | bridge wrapper slice after fetch; provenance copy ≠ alternate foundation if labelled |
| K301-H5 | §2H 0.4.4.0.110.RegimeAction orbit | not connected to canonical-regime isomorphism | PARTIALLY | conditional on Kimi quote; source unfetched (429) | bridge slice after fetch |
| K301-I1 | §2I WPC:WitnessedPackage certSteps/workCost | arbitrary costs, only certSteps≤workCost; composition adds supplied kappa; accounting not execution time | PARTIALLY | conditional on Kimi quote; source unfetched (429); logic sound if fields as quoted | separate accounting interface from operational models in docs; semantics only where evaluator intended |
| K301-I2 | §2I WPC TM sections | strong clocked results must not project back onto generic package | PARTIALLY | scope note; Kimi concedes TM strength | doc fence |
| K301-I3 | §2I WPC monolith | split into independently reviewable components | LEGITIMATE | listing: 460985 B single file — size verified independent of Kimi; architectural risk real | large obligation/slice; split by existing owners, no parallel runtime; not staged |
| K301-J1 | §2J #print axioms | commands/comments, no outputs supplied to review | PARTIALLY | true of review evidence, not a source defect; StableContent fetched: no #print axioms, no Classical/sorry/admit (grep) | axiom census slice with pinned toolchain + imports; compile-unverified here |
| K301-J2 | §2J 0.4.5.0.25.H3V7N5QFBasic | Classical.byContradiction visible | UNVERIFIABLE-AS-STATED | unfetched; classical use ≠ defect absent stated ceiling | fetch+grep Q2; check against file's own header claim |
| K301-J3 | §2J 0.4.5.0.82.Paper | explicit classical/Classical.choose | UNVERIFIABLE-AS-STATED | unfetched; same as J2 | fetch+grep Q2 |
| K301-J4 | §2J WirPrimitiveChecks:edge_located_schema_em | propext visible; 'no Classical' header not axiom report | UNVERIFIABLE-AS-STATED | unfetched; propext≠Classical.choice — conflation risk in Kimi framing | fetch; #print axioms in census slice |
| K301-J5 | §2J several developments | classical case reasoning | UNVERIFIABLE-AS-STATED | no anchors | none until anchored |
| K301-J6 | §2J external Python/minima/implementation agreement | outside review evidence | PARTIALLY | scope note, correct as evidence class separation | keep supplied vs recomputed labels |
| K301-S1 | §3 | does not establish autonomous origin/continuation of universe | BULLSHIT | strawman as defect; fetched StableContent header: filing address, not S(n)/dimension, no inference beyond source | none |
| K301-S2 | §3 | unique minimum refusal protocol not established | PARTIALLY | dup B1 | see B1 |
| K301-S3 | §3 | kernel-level König failure not established | PARTIALLY | dup C1 | see C1 |
| K301-S4 | §3 | index-least selection non-congruence not in claimed form | PARTIALLY | dup D1 | see D1 |
| K301-S5 | §3 | exact live-funded stability characterization not established | PARTIALLY | dup F4, FETCHED open prop labelled OPEN | open obligation already owned in StableContent |
| K301-S6 | §3 | freshness of every externally exported engine round not established | UNVERIFIABLE-AS-STATED | no §2 anchor; Rounds unfetched; 'externally exported' undefined in review | anchor+fetch before any action |
| K301-S7 | §3 | selection/canonical-minimum congruence not established | PARTIALLY | dup D1/D2 | see D |
| K301-S8 | §3 | general parser/stage dynamics for S(n) not established | PARTIALLY | dup G1/G2 | see G |
| K301-S9 | §3 | Rice/universal-machine/P-NP not established | BULLSHIT | strawman; no such claim quoted from source; Kimi §1 scopes TM models finite/clocked | none |
| K301-S10 | §3 | operational cost for generic WitnessedPackage not established | PARTIALLY | dup I1 | see I1 |
| K301-S11 | §3 | physical QM/spacetime/geometry/cosmology not established | BULLSHIT | strawman; Kimi §1.10: declared finite readout tasks | none |
| K301-S12 | §3 genesis/emptyR/empty24 | supplied carriers/grammars/histories; initial states not metaphysical nothing | PARTIALLY | scope note; anchors conditional on Kimi quote; source unfetched (429) | none beyond existing headers |
| K301-PROPOSAL | §4 themes 1-3 | (1) unify run/trace interfaces (2) minimality/normalization first-class (3) refactor WPC around operational interfaces | PARTIALLY | proposals not defects: (2) sound conditional on B/D/E; (3) sound by size I3; (1) conflation risk Kimi itself flags — interfaces must keep scopes | queue (2) bounded predicates after fetch, (3) large slice, (1) only with explicit assumption records |
| K351-A1 | §2A 0.6.1.0.0.RadialMesh:MeshNode | 'certified unit-ULP' doc vs fields rho/rateLo/rateHi:Nat, no NodeValid relating to buildNode num/den | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean ToyNode: fields alone admit rateLo>rateHi | large obligation: NodeValid/MeshValid + enclosure slice; doc downgrade bounded after fetch |
| K351-A2 | §2A RadialMesh:isqrtAux | correctness/fuel adequacy (18) unproved | PARTIALLY | conditional on Kimi quote; source unfetched (429) (absence claim) | in A1 slice: bracket spec + fuel proof, exact Nat arithmetic |
| K351-A3 | §2A RadialMesh node bounds | rateLo²·den≤num, num≤rateHi²·den, unit width unproved | PARTIALLY | conditional on Kimi quote; source unfetched (429) (absence) | A1 slice |
| K351-A4 | §2A RadialMesh quadrature | monotonicity and meshTicksLo≤meshTicksHi unproved | PARTIALLY | conditional on Kimi quote; source unfetched (429) (absence) | A1 slice |
| K351-A5 | §2A RadialMesh brackets | no enclosure of mathematical integral/physical elapsed time | PARTIALLY | conditional on Kimi quote; source unfetched (429) | A1 slice; analytic integral priced as Term, separate from finite mesh |
| K351-A6 | §2A RadialMesh:ChainRhoLt | defined but unused for mesh invariant | UNVERIFIABLE-AS-STATED | use/absence unfetched; unused def ≠ defect per se | grep after fetch |
| K351-A7 | §2A RadialMesh:buildNode | truncated Nat subtraction, no rs≤r / p≤q premises | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean: (5-10:Nat)=0 silent | A1 slice premises rs<r,p<q; bounded doc after fetch |
| K351-A8 | §2A RadialMesh:meshTicksLo/Hi | no 0<p*M premise | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean: x/(0*7)=0 silent | A1 slice positive-scale/denominator premises |
| K351-A9 | §2A rendezvous_123_exact_enclosure/spaceship_rendezvous_dilation | evaluation of supplied defs + arithmetic conjunction, not certified quadrature/Schwarzschild | PARTIALLY | conditional on Kimi quote; source unfetched (429); name 'exact_enclosure' overclaims if A1-A5 accurate | rename/doc bounded after fetch; certified version = A1 slice |
| K351-A10 | §2A 0.6.0.0.0.IntegerInterval | could use complete verdict spec; subluminal ⇏ integer dtau constructed | PARTIALLY | scope/suggestion; Kimi §1.1 concedes proved facts | optional bounded spec after fetch |
| K351-B1 | §2B 0.6.3.0.0.LocalCalculus:deriv_continuous | Limit punctured (nonzero increments) so name overstates; no ContinuousAt h=0 | PARTIALLY | conditional on Kimi quote; source unfetched (429) | bounded rename deriv_punctured_continuous or add ContinuousAt, after fetch; check callers |
| K351-B2 | §2B 0.6.3.0.2.SingleCrossing:MeanValueOn | strong supplied every-subinterval property, not from DerivativeOn; endpoint spike shows need | PARTIALLY | conditional on Kimi quote; source unfetched (429); Kimi: mostly well documented already | preserve fence; no MVT claim |
| K351-B3 | §2B ActivationScore rational examples | no real host, no maxima existence for arbitrary curves | PARTIALLY | scope note; completeness deliberately not assumed (§1.2) | none |
| K351-C1 | §2C 0.7.2.0.0.FiniteArithmeticReadouts | decomposition: Gaussian/factoring/graph/torus/ISP in one file, unified suggestion | PARTIALLY | listing 67949 B verified; components/strengths conditional on Kimi quote; source unfetched (429) | large decomposition obligation by owner; header fence bounded after fetch |
| K351-C2 | §2C rsb06_syndrome_collision | comment e=0 vs e=3 stale; theorem uses 0 and 5, index explanation supports 5 | PARTIALLY | conditional on Kimi quote; source unfetched (429) | bounded comment fix after fetch — prime staged-fix candidate once source in hand |
| K351-C3 | §2C ring_lifting_nontrivial_sqrt_splits | unused _hcop assumption | PARTIALLY | conditional on Kimi quote; source unfetched (429) | bounded remove-or-justify after fetch; check external-lemma correspondence first |
| K351-C4 | §2C rsb01_one_bit_tag_recovers | tag t.1!=t.2.1 definitionally namedPair; projection, not compression/independent bit | PARTIALLY | conditional on Kimi quote; source unfetched (429) | doc fence after fetch |
| K351-C5 | §2C openai_* names | provenance names; proved finite identities ≠ full external lemmas/analytic estimates | PARTIALLY | scope note, relationship≠verification | keep crosswalk labels; analytic Terms priced |
| K351-C6 | §2C 0.7.2.1.0.GaussianReadouts:openai_279_lemma32_in_snGauss | only congrArg giToSnGauss; no iPow/negIpow/scaling/sums/norm transport | PARTIALLY | conditional on Kimi quote; source unfetched (429) | transport-completion slice if SnGauss API needs it; recover owners first |
| K351-D1 | §2D 0.8.2.1.*:RepairsToZero | ignores classifier argument | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean model: classifier-independent Iff.rfl | evidence-indexed refactor (large) or rename/doc bounded after fetch |
| K351-D2 | §2D RepairWitness | endpoint equalities, not operational derivation | PARTIALLY | conditional on Kimi quote; source unfetched (429) | same refactor; PassageCertificates is model |
| K351-D3 | §2D PacketTerminal | definitionally True | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean: True trivial | remove/rename bounded after fetch if no callers depend |
| K351-D4 | §2D TerminalPacket.hasCertificate | unlinked Boolean | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean ToyPacket hasCertificate=true ∧ executed=false | index by actual certificate (large) |
| K351-D5 | §2D assignedZeroResult | zero residuals independent of inputs | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean constant-zero model | mark fixture bounded after fetch |
| K351-D6 | §2D PacketReady | includes blocked as well as reported-repaired | PARTIALLY | conditional on Kimi quote; source unfetched (429) | rename/split bounded after fetch |
| K351-D7 | §2D noRule | also covers flags-pass-but-no-witness; conflates noRule/noWitness | PARTIALLY | conditional on Kimi quote; source unfetched (429) | structured refusal reasons; bounded rename after fetch |
| K351-D8 | §2D countermodels | bool_exact_without_identity_repair_witness/reported_success_without_execution/licensed_boolean_candidate_is_not_certificate expose limits; downstream risk only | PARTIALLY | Kimi admits not hidden soundness bugs | downstream-use fence; no soundness fix owed |
| K351-D9 | §2D PassageCertificates.check_iff_certificate/TaskBoundReplay.checked_repair | acceptance connected to replay+measurements (positive contrast) | BULLSHIT | no defect asserted | use as refactor model |
| K351-E1 | §2E 0.8.3.0.0.CosmosAssemblyGate:cosmosAssemblyLiveSummary_sound | fields by rfl; not evidence external cosmos_assembly exe produced values; 'Live' name | PARTIALLY | conditional on Kimi quote; source unfetched (429) | bounded rename declaredSummary_fields after fetch |
| K351-E2 | §2E evaluateDdcPacket/evaluateLayer8 | Lean models, not Rust-equivalence proofs | PARTIALLY | scope note | implementation-agreement evidence layer separate |
| K351-E3 | §2E openWdpObligations=5 | supplied data | PARTIALLY | conditional on Kimi quote; source unfetched (429) | label supplied |
| K351-E4 | §2E AuthorityEffect.none field | field value, not proof of no external effects | PARTIALLY | logic: declared field ≠ external-effect proof; consistent AuthorityEffect:None boundary | none; do not read as global invariant (cf F4) |
| K351-E5 | §2E 0.8.5.* historicalCases/manifests | declared fixtures/counters, not execution evidence | PARTIALLY | conditional on Kimi quote; source unfetched (429); §1.7 note_reference_not_check already fences citations/counts | preserve fence |
| K351-E6 | §2E 0.8.3.1.0.PacketProfiles:ContinuumSourceAdmissible | declared-fixture distinction applies | UNVERIFIABLE-AS-STATED | no statement quoted | fetch+quote before verdict |
| K351-E7 | §2E 1.0.0.0.4.FiniteN3ResidualDual:scopeBoundary | Boolean fields are declared data | UNVERIFIABLE-AS-STATED | no statement quoted | fetch+quote |
| K351-F1 | §2F ConstructionReceipts/ConstructionChecks bundles | aggregation ≠ unification; large conjunctions | PARTIALLY | conditional on Kimi quote; source unfetched (429); ConstructionChecks listing 31364 B | split by owner (large); header fence bounded |
| K351-F2 | §2F unified_cosmos_full_bundle | no shared state/transition/semantics | PARTIALLY | conditional on Kimi quote; source unfetched (429) | see F1; name 'unified' doc fence |
| K351-F3 | §2F bundle EM conjunct | ((∀S',PredA S'→LocatedDec S')→∀p,p∨¬p) is implication from strong premise, not EM derivation | PARTIALLY | logic sound conditional on quoted conjunct shape | doc fence; do not cite as EM source |
| K351-F4 | §2F AuthorityEffect types | nominal types across BilateralRecordChecker/CosmosAssemblyGate/PacketProfiles/CyclePeriod/FiniteN3/ReplayFiniteCover; manual conversions | PARTIALLY | conditional on Kimi quote; source unfetched (429) (list supplied) | single vocabulary or named conversions slice; recover owners, no silent global invariant |
| K351-G1 | §2G 0.7.3.0.0.NineRayCalibration Preparation/anchorReport/ray111 | supplied directly; tomography witness in header not imported/reconstructed | PARTIALLY | conditional on Kimi quote; source unfetched (429) | header fence bounded after fetch |
| K351-G2 | §2G reconstruction_error | particular six-reading (1,1,1) formula, 3ε attained; not arbitrary rays/full tomography | PARTIALLY | scope note; Kimi concedes bound+attainment proved | none beyond scope doc |
| K351-G3 | §2G PricedReadouts/QuadraticAndModularReadouts | wrappers around external owners | UNVERIFIABLE-AS-STATED | import claim unfetched (A301 poison) | fetch headers Q2 |
| K351-G4 | §2G WrittenPrice.price_written | arithmetic for declared formula, not measured lookup cost | PARTIALLY | conditional on Kimi quote; source unfetched (429) | label declared |
| K351-G5 | §2G SourceReplayFiniteCover:joint_bound | CHSH upper-bound obstruction to HasJoint, not characterization of global joints | PARTIALLY | conditional on Kimi quote; source unfetched (429) | scope doc |
| K351-G6 | §2G excess/visibility_example | facet-excess numerator explicitly; rational fixture not experiment | PARTIALLY | Kimi: explicitly labelled already | none |
| K351-G7 | §2G SourceReportMemoryHorizonNotes | horizon failure for supplied grounded Model, not arbitrary learning dynamics | PARTIALLY | conditional on Kimi quote; source unfetched (429) | scope doc |
| K351-G8 | §2G n_plus_one_steps | proof obtains failure <n, weakened to <n+1; strengthen | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean: <n strictly stronger than <n+1 | bounded strengthening after fetch — staged-fix candidate |
| K351-H1 | §2H 0.8.4.0.0.BoundedMachineEvaluation:no_computable_cutoff | depends on supplied machineLaw + classifier ∈ Computes; not standalone universal-machine thm | PARTIALLY | conditional on Kimi quote; source unfetched (429) | scope doc; normalAt_exists_iff conceded clean |
| K351-H2 | §2H 0.8.4.0.1.KleeneEvaluationCertificates:accepted_iff | trace exists iff Eval; not decidable partial evaluation/bounded search | PARTIALLY | logic/scope; sound+complete for supplied Eval conceded | none beyond fence |
| K351-H3 | §2H 0.8.4.1.0.UnaryGrammarWords | supplied unary grammar/hosted interpretation only, not general grammar semantics | PARTIALLY | scope note | none |
| K351-H4 | §2H 0.8.3.5.0.CosmosLadder:g3_not_transitive | D values show nearness chaining failure, not direct D-nontransitivity counterexample | PARTIALLY | conditional on Kimi quote; source unfetched (429); Lean model: transitive D + nontransitive N coexist | bounded rename/doc after fetch |
| K351-I1 | §2I 1.0.0.0.0.AdmitCore | stores no rules/requirements | PARTIALLY | conditional on Kimi quote; source unfetched (429) | design-scope doc; adding rules = new slice, check other regime owners |
| K351-I2 | §2I AdmitCore admission | permits duplicate data admission | PARTIALLY | conditional on Kimi quote; source unfetched (429) | decide intended semantics after fetch; bounded guard only if duplicates unintended |
| K351-I3 | §2I AdmitCore cuts | directional cuts | PARTIALLY | conditional on Kimi quote; source unfetched (429); directionality may be design (directed cuts §1.8) | doc fence, not defect without intended symmetry |
| K351-I4 | §2I AdmitCore | no impose step | PARTIALLY | conditional on Kimi quote; source unfetched (429) | scope doc / slice if needed |
| K351-I5 | §2I 1.0.0.0.1.AdmitImport | names/conservativity metadata; axiomsNamed strings not Lean axioms, no derivability change | PARTIALLY | conditional on Kimi quote; source unfetched (429) | label metadata; AuthorityEffect None |
| K351-I6 | §2I AdmitReflect | quotation round trips, no judgment truth predicate | PARTIALLY | scope note | none |
| K351-I7 | §2I FiniteN3ResidualDual | not ZMod3/free-Z/Pontryagin/Haar/continuum physics | BULLSHIT | strawman list as defect; exact 3-coordinate rational duality conceded | none |
| K351-I8 | §2I 1.0.0.0.7.GenesisFspBridge | physical names, elementary integer/truncated-subtraction content | PARTIALLY | Kimi: own scope note already narrows names | preserve note |
| K351-I9 | §2I 1.0.0.0.8.GenesisHottHorns | declared vertex/edges/triangle; finite horn facts, cut does not force structure/Genesis | PARTIALLY | conditional on Kimi quote; source unfetched (429) | scope doc |
| K351-I10 | §2I AdmitCore.Regime bridge | bridge to other regime owners vs silent foundation | PARTIALLY | proposal; dup K301-H1 owner problem | owner/bridge slice with H1 |
| K351-J1 | §2J external environments | BoxReggeAction/ConstructiveOrderedField/ConstructiveRationalHost/PricedObservation/OmegaCodex.Bridge/ReadoutDescent/classifier/learner-passage-report-cycle/Computation.*/Archive.GrammarDepthCeiling | UNVERIFIABLE-AS-STATED | import claims unfetched; A301 import-strip poison; external≠Mathlib — Aleph-independence not impugned by list alone | fetch headers Q1/Q2; manifest |
| K351-J2 | §2J #print axioms | no outputs in review | PARTIALLY | review-evidence scope, cf K301-J1 | axiom census slice |
| K351-J3 | §2J 0.9.0.0.0.AxiomReport | headline selection, not census | PARTIALLY | Kimi: explicitly headline; listing 2859 B consistent | label audit-only in manifest; census = J2 slice |
| K351-J4 | §2J header comments | exact axiom sets/warning-free/zero Classical.choice unverified | UNVERIFIABLE-AS-STATED | comments unfetched | verify per-file in census; do not repeat as fact |
| K351-S1 | §3 | no Schwarzschild derivation / validated rendezvous | BULLSHIT | strawman as defect; substantive part dup A9 | see A9 |
| K351-S2 | §3 | no certified radial enclosure as structured | PARTIALLY | dup A1-A5 | A1 slice |
| K351-S3 | §3 | no real analysis/general MVT/extrema on complete fields | BULLSHIT | strawman; supplied field, no completeness/Archimedean by design §1.2 | none |
| K351-S4 | §3 | no poly factoring/P-NP/ℓ² completion/ISP theorem | BULLSHIT | strawman; finite identities conceded | none |
| K351-S5 | §3 | no external Rust/Python correctness or live-summary execution | PARTIALLY | dup E1/E2/E5 | evidence layer separate |
| K351-S6 | §3 | no operational repair from statuses/flags/assigned zeros | PARTIALLY | dup D1-D8; countermodels in-source per Kimi | see D |
| K351-S7 | §3 | no analytic zeta/RH/continuum admissibility | BULLSHIT | strawman; PacketProfiles commentary itself notes none supplied (§1.5) | none |
| K351-S8 | §3 | no universal interpreter/decidable partial evaluation | PARTIALLY | dup H1/H2 | see H |
| K351-S9 | §3 | no occurrence licenses/authority discharge/completed OWE-05 bridge | UNVERIFIABLE-AS-STATED | OWE-05 unanchored in §2; rest scope | anchor OWE-05 before action |
| K351-S10 | §3 | no Wheeler–DeWitt/Berezin/fermion-sign/continuum Pontryagin | BULLSHIT | strawman list | none |
| K351-S11 | §3 | no forced horn filling/Genesis determination/S(n) dynamics/autonomous origin | PARTIALLY | scope dup I9/K301-G/S1; strawman insofar as claimed | scope docs only |
| K351-S12 | §3 | supplied fields/meshes/machines/fixtures; empty regimes are model initial states, not nothing | PARTIALLY | scope note | none |
| K351-PROPOSAL | §4 themes 1-3 | (1) common evidence interface approximation+replay (2) FiniteN3↔horn chain/cochain comparison (3) evidence-indexed terminal/lift composition | PARTIALLY | proposals: (1)(3) sound conditional on A/D, PassageCertificates pattern is existing owner — reuse, no parallel runtime; (2) speculative, needs explicit maps + horn counterexamples retained | queue (3) then (1) as slices after fetch; (2) exploratory only |

## Staged fixes
None. `~/workspace/kimi_triage/stage/` left untouched by this slice. Reason: 429 hard stop after one fetch; the fetched file (StableContent) refutes K301-A1 and already fences K301-F1–F4, so no correction is owed there. Editing any other file from Kimi's quotations alone would repeat the A1 error.

## Bounded-fix queue (fetch first, then minimal diff, full corrected copy to stage/<repo path>)
Q1 headers/full: RuleBridge, WitnessedPackageComposition (header), RadialMesh, FiniteArithmeticReadouts, ConstructionChecks, PacketProfiles, FiniteN3ResidualDual, AdmitCore.
Q2: RefusalFrontier, Represented, TransitionTransport, TransitionAlphabet, TraceAlgebra, SnCarrier, SnTheorems, RegimeAction, SupplyErasure, WirPrimitiveChecks, QubitReadout, TorusReadoutCost, H3V7N5QFBasic, 0.4.5.0.82.Paper, LocalCalculus, SingleCrossing, GaussianReadouts, 0.8.2.1.* (5 files), CosmosAssemblyGate, NineRayCalibration, PricedReadouts, QuadraticAndModularReadouts, SourceReplayFiniteCover, SourceReportMemoryHorizonNotes, BoundedMachineEvaluation, KleeneEvaluationCertificates, UnaryGrammarWords, CosmosLadder, AdmitImport, AdmitReflect, GenesisFspBridge, GenesisHottHorns, AxiomReport, IntegerInterval.
Prime bounded candidates if quotes verify: K351-C2 stale comment, K351-C3 unused _hcop, K351-G8 <n strengthening, K301-B1 comment downgrade, K301-D1 rename/leastness, K301-G4 length inequality, K351-B1 rename, K351-D3/D5/D6/D7 renames, K351-E1 rename, K351-H4 rename.

## Large obligations / slices (not fixes)
1. RadialMesh certification (K351-A1–A9): NodeValid/MeshValid, isqrtAux bracket+fuel, enclosure theorems under rs<r, p<q, positive scale/denominator; analytic integral priced as Term separate from finite mesh.
2. WitnessedPackageComposition split (K301-I3, LEGITIMATE by size) and FiniteArithmeticReadouts decomposition (K351-C1), ConstructionChecks bundle split (K351-F1): by existing owners, reuse proved size/simulation laws, no parallel runtimes.
3. Evidence-indexed repair/terminal refactor (K351-D, proposal 351-3) reusing PassageCertificates/TaskBoundReplay owners.
4. Regime/PState/AuthorityEffect owner+bridge consolidation (K301-H, K351-F4/I10): recover canonical owners first; wrappers for residue only.
5. Axiom census (K301-J, K351-J): pinned toolchain, imports resolved, #print axioms outputs recorded; distinguish propext/Classical.choice/byContradiction; check each file against its own header ceiling.
6. Manifest (K301-A7): self-contained / Aleph-internal / external / umbrella / audit-only — only after fetch repair, since supplied copies strip imports.
7. Exact live-funded stability characterization: already owned as open proposition in StableContent (K301-F4/S5); no new owner.

## Headline findings
- Kimi's clearest factual error in reach of evidence: K301-A1 (StableContent import) is BULLSHIT against repo source; its §2F scope points on the same file are accurate but already fenced by the file's own audit-repair header — PARTIALLY, no action.
- Most of both batches is scope discipline Kimi itself concedes is documented (declared fixtures, supplied assumptions, countermodels exposing flag weakness, punctured limits, strong MeanValueOn). As defect assertions these are PARTIALLY at best; §3 cosmology/Rice/P-NP/zeta/RH/physics lists are BULLSHIT strawmen.
- The genuinely substantive conditional gaps, if quotes verify: RadialMesh certification absence (A351), unique-minimum/index-least naming overclaims (B1/D1 301), generic-package cost accounting (I1 301), flag-based repair packets downstream risk (D351), live-summary naming (E1 351). None is stageable until the 429 fence lifts and source is fetched.
- Only LEGITIMATE row is architectural and listing-verified: 461 KB WitnessedPackageComposition monolith split.


---

<!-- slice: slice_401-500.md -->

# Kimi Aleph review — adversarial triage, batches 401–450 + 451–500

AuthorityEffect: None. No push/PR/merge. Kimi file unedited. `fm/lean/Aleph/Discovery/**` untouched.
Main pinned `cf80c893`. Verdict = on the issue **as a defect requiring action**, not on the literal truth of a scope sentence (a true scope sentence about an explicitly fenced file is BULLSHIT as a defect).
† = provisional: rests on Kimi's own text / listing only, source unfetched (429, below); recheck before acting. No † row was used to stage a fix.

## 429 hard stop (read first)

GitHub `get_file_contents` (dbccpage/omega_codex, sha cf80c893) returned **429 on the 5th fetch**
(`1.0.0.0.24.RetainedProfileCecBridge`), after 4 successes + 1 earlier test fetch. Per instructions this is a
hard stop: **no further GitHub requests were made in this slice.** Fetched and fully checked (5):
`1.0.0.0.9.GenesisHottModel`, `1.0.0.0.17.InertDiamond`, `1.0.0.0.18.IntegralRefinementC3C6`,
`1.0.0.0.19.PointedObstructionClassifier`, `1.0.0.0.32.T7PiLocalization`.
Everything else is enumerated with provisional verdicts and an exact fetch-repair queue (below) — not guessed
into LEGITIMATE/BULLSHIT. Listing evidence (`aleph_listing.tsv`, 731 rows) used only for existence/size.

Numbering note: Kimi batch 401–450 = listing 411–460 (GenesisHottModel→GaugeCostDistance);
451–500 = listing 461–510 (GaussianIntQuantumReadout→H3SeedSixth). IDs use Kimi batch starts: K401-*, K451-*.

## Counts

Total enumerated: **154** (§2 sub-targets 129, §3 defect assertions 19, §4 grouped proposals 6).
Source-verified verdicts: 10. Provisional †: 144.
By verdict (provisional included): BULLSHIT 20, PARTIALLY LEGITIMATE 65, UNVERIFIABLE-AS-STATED 69.
Staged fixes: 4 files (below), 2 compile-verified, 2 compile-unverified (imports).
No duplicate owners created; all staged changes statement-preserving additions (aliases/doc/new theorems about existing defs), originals retained.

## Compile checks (Lean 4.35.0 standalone, core/Std only, no Mathlib, no sorry/admit)

- Originals OK: InertDiamond (axioms ⊆ propext, Quot.sound), IntegralRefinementC3C6 (⊆ propext, Classical.choice, Quot.sound — via grind/decide), T7PiLocalization (⊆ propext, Quot.sound).
- Staged OK: IntegralRefinementC3C6, T7PiLocalization (same command, exit 0).
- Compile-unverified: GenesisHottModel (`unknown module prefix 'Aleph'`), PointedObstructionClassifier (`unknown module prefix 'Imported'`) — import environment absent standalone; staged additions are alias `:= code_univalence_fails` and `Iff.rfl` aliases respectively.
- Command: `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean <file>`.

## Staged bounded fixes (`~/workspace/kimi_triage/stage/fm/lean/Aleph/`)

1. `1.0.0.0.18.IntegralRefinementC3C6.lean` (K401-E3): +`block_last_refinement_injective`, +`block_last_refinement_image` (image = even-coordinate-zero subclass), +`block_last_refinement_not_surjective`. Compiled OK.
2. `1.0.0.0.32.T7PiLocalization.lean` (K401-C9): +`nat_lt_three_not_int_three` exact-name alias. Compiled OK.
3. `1.0.0.0.9.GenesisHottModel.lean` (K401-C1): +`code_equality_not_reflection_of_carrier_bijection` alias. Compile-unverified (import).
4. `1.0.0.0.19.PointedObstructionClassifier.lean` (K401-B1/B2): doc fences +`IsPhiZero`/`IsPhiPosGammaZero` + Iff.rfl lemmas. Compile-unverified (import).
(Sibling-slice files also present in stage/ were not touched.)

## Batch 401–450 §2 (A–I, split sub-targets)

| ID | Anchor | Target / claim | Verdict | Evidence | Action |
|---|---|---|---|---|---|
| K401-A1 | §2A | RetainedProfileCecBridge imports PrimitiveDifference_tfqm_c10d4792, kernel absent, not in Aleph.lean | UNVERIFIABLE-AS-STATED† | Unfetched (429). Listing: no PrimitiveDifference_tfqm_* in fm/lean/Aleph (owners 0.0.2.1.0.PrimitiveDifference exists); consistent but header/import unverified | Fetch-repair; manifest entry |
| K401-A2 | §2A | WorldGateVacuity same integration boundary | UNVERIFIABLE-AS-STATED† | Unfetched; listing-consistent only | Fetch-repair |
| K401-A3 | §2A | WorldObserverFunctoriality same | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch-repair |
| K401-A4 | §2A | Other deps Reasoning.*/WitnessedDifference.*/HappyMincut/NoSignallingCore/later owners | UNVERIFIABLE-AS-STATED† | Unfetched; listing has 1.1.3.0.*Reasoning*, no HappyMincut/NoSignallingCore in Aleph listing | Manifest with owner paths |
| K401-A5 | §2A | #print axioms / restricted-axiom comments unverified; dependency manifest proposed | PARTIALLY LEGITIMATE† | True of Kimi's review (no compile) and of this slice for unfetched files; not a source defect. Fetched Inert/C3C6/T7 compiled 4.35.0, standard axioms only (propext/Classical.choice/Quot.sound) | Manifest = open obligation O-401-1 |
| K401-B1 | §2B | Pointed IsExactRepair := Phi q=0 only | PARTIALLY LEGITIMATE | VERIFIED source l.31-32 exactly that; but transparent definition + computed_terminalize_exact_iff_phi_zero already gives arithmetic reading; no operational claim in file | STAGED doc+IsPhiZero alias, Iff.rfl; compile-unverified (Imported.* import) |
| K401-B2 | §2B | IsStabilizedSurvivor := Phi≠0∧Gamma=0 only | PARTIALLY LEGITIMATE | VERIFIED l.34-35; same fence as B1 | STAGED doc+IsPhiPosGammaZero alias |
| K401-B3 | §2B | Retained classifyTerminal Bool fields unlinked to SameLevelRepair/ConservativeExtensionCertificate | UNVERIFIABLE-AS-STATED† | Unfetched; if true, genuine evidence-indexing gap | Fetch; then evidence-indexed status or rename fields |
| K401-B4 | §2B | WorldLift VerifiedOneGeneratorLift resolves/removalRestores arbitrary supplied Props | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch |
| K401-B5 | §2B | generator_is_minimal merely returns stored field | UNVERIFIABLE-AS-STATED† | Unfetched; name-vs-type if true | Fetch; rename storedRemovalClaim if confirmed |
| K401-B6 | §2B | WorldPresentation admissible/verifies/Terminal unconnected fields | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch |
| K401-B7 | §2B | Boundaries registry is strings, not nonclaim theorems | PARTIALLY LEGITIMATE† | Kimi §1.4 itself: 'only string-valued registries' — a registry doing registry work is not a defect unless cited as proof; citation practice unverified | No fix; fence citations |
| K401-C1 | §2C | code_univalence_fails does not formulate/refute univalence | PARTIALLY LEGITIMATE | VERIFIED: statement = inverse maps Unit≃(v0=v0) ∧ unitC≠reflC (l.302-306); header l.14-16 + docstring already fence univalence explicitly. Name only | STAGED exact-name alias, original retained; compile-unverified (Aleph import) |
| K401-C2 | §2C | SharedCharacter chiAtOneIsOneThird=true, no charEval=oneThird theorem | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch; add linking theorem or drop flag |
| K401-C3 | §2C | circleImportedForMu=true but imports only Std, no circle/μ theorem | UNVERIFIABLE-AS-STATED† | Unfetched; if true flag is false advertising, strongest C-item | Fetch first |
| K401-C4 | §2C | three_remainder_characters proves only length [0,1,2] | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch; rename/strengthen |
| K401-C5 | §2C | T1 two_times_one_third_minus_one_half_is_one_sixth proves integer Bezout 2*2+(-1)*3=1 | PARTIALLY LEGITIMATE† | Name/statement mismatch as quoted by Kimi; source unfetched | Fetch; alias exact name |
| K401-C6 | §2C | T4 factors_through_n is divisibility iff, not quotient factorization | PARTIALLY LEGITIMATE† | As quoted; unfetched | Fetch; alias |
| K401-C7 | §2C | T5 residue_one_is_torsion is integer-mod identity, no torsion quotient | PARTIALLY LEGITIMATE† | As quoted; unfetched | Fetch; alias |
| K401-C8 | §2C | T5 every_residue_killed_by_modulus same | PARTIALLY LEGITIMATE† | As quoted; unfetched | Fetch; alias |
| K401-C9 | §2C | T7 proper_subperiod_open: steps<3 → (steps:Int)≠3 only | PARTIALLY LEGITIMATE | VERIFIED exact statement; scopeBoundary flags pi/Haar false. Name only | STAGED nat_lt_three_not_int_three alias; compiled OK 4.35.0 |
| K401-C10 | §2C | WorldFiniteToInfinite proves no infinite limit/completion/etc, flags false | BULLSHIT† | Kimi admits flags explicitly false: fenced scope, not defect. Filename aspiration ≠ claim | No fix |
| K401-D1 | §2D | BridgeObligationReductions five-status ledger unlinked to theorems; OWE-05..13 not discharges | UNVERIFIABLE-AS-STATED† | Unfetched (29k+ file); Kimi admits commentary acknowledges reductions | Fetch; ledger-link or relabel arithmetic controls |
| K401-D2 | §2D | disjoint_three_slot_probes_plus_anchor_threshold arithmetic under 3k+a≤n, no probes modelled | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch |
| K401-D3 | §2D | shortcut_edge_repair sets shortcutDist:=1, no graph shortcut | UNVERIFIABLE-AS-STATED† | Unfetched; if true, definitional triviality | Fetch |
| K401-D4 | §2D | fixed_distance_exceeds_horizon inequality, not graph mutation | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch |
| K401-D5 | §2D | quotient_target_retention encodeQuot=id on values, assumes image bound | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch |
| K401-D6 | §2D | simplex/root-cut finite cardinality, not geometric constructions | PARTIALLY LEGITIMATE† | Scope reminder; Kimi admits commentary acknowledges | Fence names OWE-* |
| K401-E1 | §2E | FiniteCorrespondenceGate.SystemTranslation maps only global sections/obstructions, no local/restriction | UNVERIFIABLE-AS-STATED† | Unfetched; structural gap if true, large | Open obligation O-401-2 (local maps+restriction compat) |
| K401-E2 | §2E | mapGlobal from obstructed systems necessarily empty-type elimination | PARTIALLY LEGITIMATE† | Logically follows if global type empty as described; not itself a defect, consequence of E1 | With E1 |
| K401-E3 | §2E | IntegralRefinementC3C6 full C3 classification, only C6 refinement identities; state injective/surjective/subclass | PARTIALLY LEGITIMATE | VERIFIED, and Kimi understates: d0C6_charge_zero + charge6_invariant_under_repair also present. blockLastRefine v=(0,v0,0,v1,0,v2) | STAGED injective+image(even coords 0)+not-surjective theorems; compiled OK. Full C6 classification still open, not claimed |
| K401-E4 | §2E | reggeToCutTranslation forgets metric/holonomy; collisions show loss not equivalence | BULLSHIT† | Kimi: 'deliberately forgets' — designed loss witness, not defect | No fix |
| K401-E5 | §2E | GraphCutPresentation stores declared counts/profiles, not derived from graph | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch |
| K401-F1 | §2F | ch07SectorTableScaled64 supplied data, sums checked not derived | PARTIALLY LEGITIMATE† | Supplied-vs-recomputed distinction valid; defect only if presented as derived — Kimi §1 says 'declared table' | Label supplied in citations |
| K401-F2 | §2F | QSqrt2.ltBool order not proved = order on a+b√2 | UNVERIFIABLE-AS-STATED† | Unfetched; genuine reflection gap if true | Open O-401-3: isNonNeg/leBool/ltBool reflection vs stated order |
| K401-F3 | §2F | Chalmers Gaussian/surd ops lack ring/order specification | UNVERIFIABLE-AS-STATED† | Unfetched | With F2 |
| K401-F4 | §2F | FirstPersonEncounterTerms/projectQualia Boolean; enactedStalkPresent ≠ experience | BULLSHIT† | Scope truism; no source claim of experience quoted | No fix |
| K401-F5 | §2F | HaPPY census depends on external HappyMincut owner | UNVERIFIABLE-AS-STATED† | Unfetched; cf A4 | Manifest |
| K401-F6 | §2F | Regge admissibility = triangle conditions, not geometric realization | PARTIALLY LEGITIMATE† | Scope; name admissibility may already mean exactly that | Fetch to check naming |
| K401-G1 | §2G | evalDeterminationCustodyGate none/non-derived branch skips custody+min-witness checks | UNVERIFIABLE-AS-STATED† | Unfetched; most consequential G claim — asymmetric acceptance if true | Fetch FIRST in repair queue; separate contracts or unify checks |
| K401-G2 | §2G | evalDeterminationCustodyGate_sound omits custody/digest/witness-count | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch; full acceptance theorem if confirmed |
| K401-G3 | §2G | evalWolandCrossGate reruns same gate + checker-ID difference, no independent semantics | UNVERIFIABLE-AS-STATED† | Unfetched; independence is host/protocol property, may be out of file scope | Fetch; fence 'cross' naming |
| K401-G4 | §2G | Digest = arithmetic binding, not collision resistance | BULLSHIT† | Truism for exact-arithmetic estate; no crypto claim quoted | No fix |
| K401-H1 | §2H | Exact cost minima are change-system-relative, not universal | BULLSHIT† | Kimi: 'deliberately relative'; §1 records declared transitions. Scope reminder | Keep qualifiers in citations |
| K401-H2 | §2H | CarryingMap split_zero_false: 0 colours impossible even empty assertions (Nat→Fin 0) | PARTIALLY LEGITIMATE† | Coherent convention Kimi concedes; visibility point only | Doc note if fetched confirms |
| K401-H3 | §2H | GaugeCostDistance shiftSum→Phi_1 translation owed | PARTIALLY LEGITIMATE† | Kimi: file explicitly leaves owed — recorded obligation, not hidden defect | Track as owed; fetch |
| K401-H4 | §2H | FilledMarkCost persistence/disappearance depends on identification reading | BULLSHIT† | Kimi §1: results derived per reading; dependence is the finding | No fix |
| K401-H5 | §2H | ActorReport optimality relative to plan grammar/prices | BULLSHIT† | Declared grammar; scope reminder | No fix |
| K401-H6 | §2H | EffectAckCrash two-cut serial, not general exactly-once | BULLSHIT† | Finite model scope; no general claim quoted | No fix |
| K401-I1 | §2I | Very large files (Bridge/Chalmers/FiniteCorrespondence/EngineReasoning/Filled/Gauge) hard to audit | PARTIALLY LEGITIMATE† | Listing sizes confirm: Gauge 105008, Filled 77428, EngineReasoning 73585, FiniteCorrespondence 60512 bytes. Audit-cost opinion, not correctness defect | Split by owner = large, Jeremy's call |
| K401-I2 | §2I | Multiple AuthorityEffect declarations | PARTIALLY LEGITIMATE | VERIFIED one local inductive in C3C6 l.229 (namespace-local); multiplicity across batch unfetched. Nominal duplication ≠ authority claim | No global merge without common-semantics theorem (Kimi agrees) |
| K401-I3 | §2I | Several ScopeBoundary/ScopeFence records | PARTIALLY LEGITIMATE | VERIFIED two distinct: C3C6 ScopeBoundary (registry-derived flags) vs T7 ScopeBoundary (literal flags), different fields/namespaces | Conversions only where sharing intended |
| K401-I4 | §2I | Different rational hosts Std.Rat / FiniteHermitianization.Q / surds | UNVERIFIABLE-AS-STATED† | Std.Rat verified in T7; others unfetched. Std.Rat is Lean-core Std, not Mathlib | Fetch; bridges O-401-3 |
| K401-I5 | §2I | Distinct admission/repair/terminal/presentation records | UNVERIFIABLE-AS-STATED† | Unfetched beyond Pointed | Owner map |
| K401-I6 | §2I | FloorDependencyLedger ExtCode nine-production grammar, no interpretation/main theorem; result uses ClosedFormer | UNVERIFIABLE-AS-STATED† | Unfetched; dead-artifact claim checkable on fetch | Fetch; remove or complete |
| K401-I7 | §2I | Floor header names prop_sort_supplies_twoness_without_bool_inductive, dn_identifies_not_not absent from file | UNVERIFIABLE-AS-STATED† | Unfetched; concrete falsifiable claim | Fetch early |
| K401-I8 | §2I | FoundationalBridges independent elementary tasks, not unified chain | BULLSHIT† | Kimi: 'explicitly a set of independent tasks' — fenced | No fix |

## Batch 401–450 §3 defect assertions

Positive §3 proved-list: not defect assertions; relationship unverified for unfetched files (429), verified only for the 5 fetched. Not counted as defects.

| ID | Anchor | Target / claim | Verdict | Evidence | Action |
|---|---|---|---|---|---|
| K401-S1 | §3 | Do not establish univalence/HoTT/object-J/univalent universe | BULLSHIT | VERIFIED fence: Genesis header l.14-27 explicitly disclaims all; identity = vertex equality, 0-truncated. True scope, zero defect | No fix |
| K401-S2 | §3 | No categorical coproduct / <> = coproduct root | BULLSHIT | VERIFIED fence: InertDiamond header: MODEL PREDICATE HasCoproduct (two admitted channels), identification 'not modelled', 'nothing derives/refutes root identification'. Compiled OK | No fix |
| K401-S3 | §3 | No continuum characters/U(1)/Haar/π/torsion-free/free-Z | PARTIALLY LEGITIMATE | T7 portion VERIFIED fenced (flags false); Shared/T1/T4/T5 portions unfetched (C2-C8) | Fetch C-items |
| K401-S4 | §3 | No infinite limits/completion/compactness/coercivity/general Cauchy | BULLSHIT† | Flags false per Kimi C10; dyadic convergence is under explicit Archimedean hypothesis per §1.4 | No fix |
| K401-S5 | §3 | No operational repair/stabilization/search/minimality from Bool fields alone | UNVERIFIABLE-AS-STATED† | Pointed portion verified definitional (B1/B2); Retained/WorldLift unfetched | B3-B5 fetch |
| K401-S6 | §3 | No discharge of OWE obligations | UNVERIFIABLE-AS-STATED† | D1 unfetched | Fetch Bridge |
| K401-S7 | §3 | No QFT/Bell/GR/Regge dynamics/AdS-CFT/qualia | BULLSHIT† | No such claim quoted from source; scope truism | No fix |
| K401-S8 | §3 | No real-number compatibility/Cauchy completeness/real host | BULLSHIT† | Rational hosts declared; no real claim quoted | No fix |
| K401-S9 | §3 | No Rust/Python correctness, test counts, runtime activation | PARTIALLY LEGITIMATE† | Valid relationship≠verification fence for citations | Cite as reconstruction |
| K401-S10 | §3 | No universal exactly-once/crypto digest/independent checker | BULLSHIT† | Cf G4/H6; no such claim quoted | No fix |
| K401-S11 | §3 | No minima outside declared transition systems | BULLSHIT† | Cf H1 | No fix |
| K401-S12 | §3 | No necessary origin/autonomous continuation of universe | BULLSHIT† | Genesis fixtures model-specific per Kimi §3 itself | No fix |

## Batch 401–450 §4 proposals (grouped)

| ID | Anchor | Target / claim | Verdict | Evidence | Action |
|---|---|---|---|---|---|
| K401-P1 | §4.1 | Evidence-indexed status/acceptance interfaces | PARTIALLY LEGITIMATE† | Sound direction; scope = B3-B6+G1/G2, large | O-401-4 |
| K401-P2 | §4.2 | Exact algebra/order reflection, rational-host bridges | PARTIALLY LEGITIMATE† | Sound; F2/F3/I4 | O-401-3 |
| K401-P3 | §4.3 | Structure-preserving translation/refinement | PARTIALLY LEGITIMATE† | Sound; E1 large, E3 bounded slice done | O-401-2 |

## Batch 451–500 §2 (A–J, split sub-targets)

| ID | Anchor | Target / claim | Verdict | Evidence | Action |
|---|---|---|---|---|---|
| K451-A1 | §2A | GenesisConstruction → GenerativeHistoryCompression | UNVERIFIABLE-AS-STATED† | Unfetched; not in Aleph listing | Manifest |
| K451-A2 | §2A | GenesisIsoTransport → Aleph.1.1.0.0.153.RungIso | UNVERIFIABLE-AS-STATED† | Listing: 153.RungIso exists (102185 B) in Aleph; import unverified | Manifest |
| K451-A3 | §2A | H3SeedBaseSecond → WitnessedDifference.AdditiveReachContainment | UNVERIFIABLE-AS-STATED† | Unfetched | Manifest |
| K451-A4 | §2A | H3SeedBaseSecond → IdentificationObstruction | UNVERIFIABLE-AS-STATED† | Unfetched | Manifest |
| K451-A5 | §2A | H3SeedBaseSecond → 124.ObstructionReadings | UNVERIFIABLE-AS-STATED† | Listing: exists 67579 B; import unverified | Manifest |
| K451-A6 | §2A | H3SeedFifth → 83.H3SeedSixth | UNVERIFIABLE-AS-STATED† | Listing: exists; note Fifth depends on Sixth (numeric≠dependency) | Manifest |
| K451-A7 | §2A | H3SeedNinthTenth → 89.IdentificationUndo | UNVERIFIABLE-AS-STATED† | Listing: exists 25999 B | Manifest |
| K451-A8 | §2A | H3SeedSeventeenFamily → 132.Owe41Counterexample; seventeenth_attainment_as_worded_refuted = application of imported owe41_as_worded_false, not local construction | UNVERIFIABLE-AS-STATED† | Listing: 132 exists 2691 B. Re-export labelling point valid if true | Fetch; label re-export |
| K451-A9 | §2A | H3SeedSixteenth → earlier feedback/admission modules; numeric order ≠ dependency order; manifest proposed | PARTIALLY LEGITIMATE† | Dependency examples A2/A5-A8 listing-consistent; manifest is process, not defect | O-451-1 manifest |
| K451-B1 | §2B | H3AccountSeventh vs seventh half H3SeedSeventhEighth duplicate size_apply/size_le/run_append/termAdds/assertAdds/fewest_changes7 | UNVERIFIABLE-AS-STATED† | Unfetched; concrete name list falsifiable | Fetch pair; designate owner, instance/reference |
| K451-B2a | §2B | Account/discharge duplicate pair: second seed | UNVERIFIABLE-AS-STATED† | Unfetched | Owner map |
| K451-B2b | §2B | Duplicate pair: fourth | UNVERIFIABLE-AS-STATED† | Unfetched | Owner map |
| K451-B2c | §2B | Duplicate pair: twelfth | UNVERIFIABLE-AS-STATED† | Unfetched | Owner map |
| K451-B2d | §2B | Duplicate pair: fourteenth | UNVERIFIABLE-AS-STATED† | Unfetched | Owner map |
| K451-B2e | §2B | Duplicate pair: fifteenth | UNVERIFIABLE-AS-STATED† | Unfetched | Owner map |
| K451-B2f | §2B | Duplicate pair: sixteenth | UNVERIFIABLE-AS-STATED† | Unfetched | Owner map |
| K451-B2g | §2B | Duplicate pair: nineteenth | UNVERIFIABLE-AS-STATED† | Unfetched | Owner map |
| K451-B2h | §2B | Duplicate pair: twentieth | UNVERIFIABLE-AS-STATED† | Unfetched | Owner map |
| K451-B3 | §2B | H3DischargeFifth vs H3SeedFifth duplicate semantics | UNVERIFIABLE-AS-STATED† | Unfetched | Owner map |
| K451-B4 | §2B | H3DischargeSixth vs H3SeedSixth duplicate (cf E1-E4 carrier differs?) | UNVERIFIABLE-AS-STATED† | Unfetched; if carriers differ, difference must be typed | Fetch pair |
| K451-B5 | §2B | H3DischargeNinth declared formula vs SeedNinthTenth orbit development | PARTIALLY LEGITIMATE† | Kimi §1.4 credits Seed enumeration; strength difference admitted in §2C | C6 |
| K451-C1 | §2C | H3AccountFourth orderedCount/freeCount/freeBra declared arithmetic functions | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch; rename arithmetic controls or enumerate |
| K451-C2 | §2C | H3DischargeFourth same declared functions | UNVERIFIABLE-AS-STATED† | Unfetched | Fetch |
| K451-C3 | §2C | ordered_index proves only length List.range (r+1) | PARTIALLY LEGITIMATE† | As quoted; name-vs-statement | Fetch; alias |
| K451-C4 | §2C | closed_form_sum arithmetic about declared functions | PARTIALLY LEGITIMATE† | As quoted; not enumeration count | Fetch |
| K451-C5 | §2C | bra_once_bijection injectivity+shift, no surjectivity onto writings | PARTIALLY LEGITIMATE† | Name 'bijection' stronger than quoted type | Fetch; rename or add surjectivity |
| K451-C6 | §2C | H3DischargeNinth twoTermCount declared formula + values only | PARTIALLY LEGITIMATE† | Contrast SeedNinthTenth enumeration per Kimi §1.4 | Reuse ninth-seed machinery; large |
| K451-C7 | §2C | H3AccountTwentyfourth records_blind reflexive conjunct record 2 1 0 = record 2 1 0, no two states | PARTIALLY LEGITIMATE† | Concrete quoted conjunct; if accurate, vacuous conjunct | Fetch; strengthen to two-state fixture |
| K451-C8 | §2C | H3DischargeTwentyfourth record_two_filled provides meaningful two-state fixture (positive contrast) | PARTIALLY LEGITIMATE† | Not a defect; shows owner exists for C7 repair | Reuse, don't duplicate |
| K451-D1 | §2D | H3AccountFifteenth record_is_not_a_kind: .record is Kind constructor; theorem = other steps don't produce admitted record | PARTIALLY LEGITIMATE† | Name-vs-type as quoted | Fetch; rename |
| K451-D2 | §2D | H3DischargeEighth both_rels_reach_iff not an iff | PARTIALLY LEGITIMATE† | As quoted | Fetch; rename |
| K451-D3 | §2D | reach8_iff_names one-way, not characterization | PARTIALLY LEGITIMATE† | As quoted | Fetch; rename |
| K451-D4 | §2D | reach8_iff_r one-way/nonreachability | PARTIALLY LEGITIMATE† | As quoted | Fetch; rename |
| K451-D5 | §2D | H3DischargeFifteenth admission_swap reflexivity, not rename-invariance | PARTIALLY LEGITIMATE† | As quoted; rfl-theorem naming | Fetch; rename or prove invariance |
| K451-D6 | §2D | admission_swap_admitted reflexivity | PARTIALLY LEGITIMATE† | As quoted | Fetch |
| K451-D7 | §2D | open_pair_wording_is_not_this_census proves 16≠27889 only | PARTIALLY LEGITIMATE† | As quoted; arithmetic ≠ wording refutation | Fetch; rename |
| K451-D8 | §2D | GenesisIsoTransport minima_differ_at_genL contains no engine/count/minimum | UNVERIFIABLE-AS-STATED† | Unfetched; strong name claim | Fetch early |
| K451-D9 | §2D | no_last_result: every state has PStep possibly stuttering; card_can_rise is growth result | PARTIALLY LEGITIMATE† | As quoted; stutter caveat | Fetch; rename |
| K451-D10 | §2D | leftover_not_assertion constant-function (none/false) evaluation | PARTIALLY LEGITIMATE† | Definitional nonidentity, as quoted | Fetch; relate independent predicates or rename |
| K451-D11 | §2D | leftover_not_answer constant-function | PARTIALLY LEGITIMATE† | As quoted | Fetch |
| K451-D12 | §2D | clearing_not_a_kind constant-function | PARTIALLY LEGITIMATE† | As quoted | Fetch |
| K451-E1 | §2E | H3DischargeSixth Quad.add/addAssertion/remove1 handle only indices 0,1 | UNVERIFIABLE-AS-STATED† | Unfetched; carrier-scope if true | Fetch FIRST; restrict n≤2 or generalize cells |
| K451-E2 | §2E | isStep6 permits index < s.n without s.n≤2 | UNVERIFIABLE-AS-STATED† | Unfetched | With E1 |
| K451-E3 | §2E | Larger-index legal changes can be no-ops while Reach length increases (counted stutter) | UNVERIFIABLE-AS-STATED† | Follows E1+E2 if true; undermines cost reading beyond fixture | Validity/effectiveness condition |
| K451-E4 | §2E | mapQuad reads only {0,1} cells even when n larger | UNVERIFIABLE-AS-STATED† | Unfetched | With E1 |
| K451-E5 | §2E | H3DischargeEighteenth perform: unobstructed identification = s; bfsRound rounds 0,1 only | UNVERIFIABLE-AS-STATED† | Unfetched | Fixture-only label or general wave |
| K451-E6 | §2E | H3DischargeEighth Step additions unconstrained; removeR stutters on empty | UNVERIFIABLE-AS-STATED† | Unfetched | Well-formedness conditions |
| K451-E7 | §2E | H3DischargeTwentieth apply additions/identification unrestricted total ops | UNVERIFIABLE-AS-STATED† | Unfetched | Fixture-only label |
| K451-E8 | §2E | undoSlots zip truncation + Nat subtraction: fixture, not general undo | PARTIALLY LEGITIMATE† | As quoted; scope | Rename/fence |
| K451-F1 | §2F | named_round_eq_cost single-round computation, not general BFS/cost | PARTIALLY LEGITIMATE† | As quoted; cf E5 | Rename one-expansion scope |
| K451-F2 | §2F | H3AccountTwentyfourth filled-mark classifiers: values proved, logical reading unreflected | UNVERIFIABLE-AS-STATED† | Unfetched | Reflection lemmas |
| K451-F3 | §2F | H3DischargeTwentyfourth balance bits unreflected | UNVERIFIABLE-AS-STATED† | Unfetched | Reflection lemmas |
| K451-G1 | §2G | costOfExplored Nat truncated subtraction restricts signed reading | PARTIALLY LEGITIMATE† | General Nat-sub point; fixture evaluations unaffected per Kimi | State domain or Int |
| K451-G2 | §2G | costAnchored Nat subtraction | PARTIALLY LEGITIMATE† | As G1 | Domain/Int |
| K451-G3 | §2G | sixthLoopCost Nat subtraction | PARTIALLY LEGITIMATE† | As G1 | Domain/Int |
| K451-G4 | §2G | size-givenSize and n-1 calculations truncated | PARTIALLY LEGITIMATE† | As G1 | Domain/Int |
| K451-G5 | §2G | fewest_changes_lower_A/B prove cost ≤ n+constant despite 'lower' names | PARTIALLY LEGITIMATE† | Direction/name mismatch as quoted — check direction words | Fetch; rename or strengthen |
| K451-G6 | §2G | Fresh-atom proof appears to give equality hence direct lower bound on n (strengthening available) | UNVERIFIABLE-AS-STATED† | 'Appears' — Kimi itself unverified here | Fetch; prove equality if available |
| K451-H1 | §2H | born_projector_mass_partition Frobenius identity, no normalized state/probability/Born rule | PARTIALLY LEGITIMATE† | Name-vs-type; Kimi §1.1 admits no packaged normalized states | Rename/fence |
| K451-H2 | §2H | MUB unnormalized vectors, overlaps 1 and 2, not normalized constant-overlap | PARTIALLY LEGITIMATE† | As quoted | Normalized layer separate; exact rationals |
| K451-H3 | §2H | discrete_noether_charge_conserved = two-site continuity arithmetic | PARTIALLY LEGITIMATE† | Name scope | Rename/fence |
| K451-H4 | §2H | landauer_merger_irreversible = Boolean merger noninvertibility | PARTIALLY LEGITIMATE† | Name scope | Rename/fence |
| K451-H5 | §2H | self_hosting_diagonal_obstruction = diagonal for supplied total Bool evaluator | PARTIALLY LEGITIMATE† | Supplied-evaluator scope | Fence |
| K451-H6 | §2H | GaussianInt/GMatrix2 lack packaged ring/matrix laws | UNVERIFIABLE-AS-STATED† | Unfetched; infrastructure gap, not unsoundness | Add conj/mul/norm + assoc laws; bounded slice |
| K451-I1 | §2I | literal_root_construction requires supplied state/event/step/continuation/inertness proof | BULLSHIT† | Explicit hypotheses are the honesty; conditional transport ≠ origin claim. Kimi: 'keep current explicit hypotheses' | No fix |
| K451-I2 | §2I | genL_replays starts from imported genesisRegime; genL supplied two-datum regime | PARTIALLY LEGITIMATE† | Provenance/scope; cf A2 | Label supplied |
| K451-I3 | §2I | readings_use_observables largely definitional; ruleReading chosen not derived | PARTIALLY LEGITIMATE† | Kimi §1.1: assignment 'explicitly chosen' — fenced, definitional point stands | No fix beyond fence |
| K451-J1 | §2J | owedTranslationStated := false is Bool declaration only | PARTIALLY LEGITIMATE† | Flag≠proof status; cf K401-B7 | Predicate or doc-only label |
| K451-J2 | §2J | OWE-41 external counterexample not formally connected to pinned artifacts | UNVERIFIABLE-AS-STATED† | Cf A8; relationship≠verification | Expose Lean predicate external computation decides |
| K451-J3 | §2J | Ninth/tenth census + leftover semantics pin correspondence unconnected | UNVERIFIABLE-AS-STATED† | Unfetched | Predicate + provenance split |
| K451-J4 | §2J | Sixteenth OWE-26/OWE-35 boundaries unconnected | UNVERIFIABLE-AS-STATED† | Unfetched | Predicate |
| K451-J5 | §2J | Many pin/source correspondences documentation only | PARTIALLY LEGITIMATE† | General valid fence | Cite as reconstruction |

## Batch 451–500 §3 defect assertions

| ID | Anchor | Target / claim | Verdict | Evidence | Action |
|---|---|---|---|---|---|
| K451-S1 | §3 | No normalized QM/general MUB/physical Noether/Landauer/quantum origin | PARTIALLY LEGITIMATE† | H1-H5 name scope; no physical claim quoted | Rename/fence |
| K451-S2 | §3 | No Rust/Python/census/pin verification | PARTIALLY LEGITIMATE† | J2-J5; relationship≠verification | Reconstruction label |
| K451-S3 | §3 | No necessary genesis from nothing/autonomous continuation | BULLSHIT† | I1 explicit hypotheses fence it | No fix |
| K451-S4 | §3 | No general OWE-41 attainment / OWE-26 carrying / OWE-35 map / OWE-36 totality | UNVERIFIABLE-AS-STATED† | Unfetched boundaries | Fetch seed files |
| K451-S5 | §3 | No general minima beyond stated transitions/carriers | BULLSHIT† | Scope truism, cf K401-H1 | No fix |
| K451-S6 | §3 | No unified semantics across account/discharge/seed carriers | UNVERIFIABLE-AS-STATED† | B-items unfetched; core architectural claim | Owner map O-451-2 |
| K451-S7 | §3 | No unrestricted fixture-operation correctness outside exhibited examples | UNVERIFIABLE-AS-STATED† | E-items unfetched | E1-E8 fetch |

## Batch 451–500 §4 proposals (grouped)

| ID | Anchor | Target / claim | Verdict | Evidence | Action |
|---|---|---|---|---|---|
| K451-P1 | §4.1 | Connect count formulas to explicit enumerations (reuse ninth/17th machinery) | PARTIALLY LEGITIMATE† | Sound; C1-C6 | O-451-3 |
| K451-P2 | §4.2 | Fixture carriers effective/reflective, esp DischargeSixth | PARTIALLY LEGITIMATE† | Sound; E/F | O-451-4 |
| K451-P3 | §4.3 | Consolidate seed semantics, canonical owner per seed | PARTIALLY LEGITIMATE† | Sound; B/S6, large, Jeremy's call | O-451-2 |

## Open obligations (exact scope, fetch-repair first)

- **O-401-1 / O-451-1 Dependency manifest**: for listing 411–510, per file: imports, self-contained / Aleph-internal / unavailable-kernel (`PrimitiveDifference_tfqm_c10d4792`) / external owner; `#print axioms` results where compilable. Blocks A-rows both batches.
- **Fetch-repair queue (priority order)**: EngineReasoningGates (G1/G2), SharedCharacter (C3), BridgeObligationReductions (D), RetainedProfileCecBridge + WorldGateVacuity + WorldObserverFunctoriality (A/B), FloorDependencyLedger (I6/I7), FiniteCorrespondenceGate (E1/F), ChalmersCoreBridge+CechToHolonomyBridge (F2/F3), H3DischargeSixth+H3SeedSixth (E1-E4/B4), GenesisIsoTransport (D8), H3AccountSeventh+H3SeedSeventhEighth (B1), then remaining §2 targets in ID order. Bounded batches, stop on 429.
- **O-401-2** SystemTranslation local-section maps + restriction compatibility + transition preservation (E1); large.
- **O-401-3** QSqrt2 order reflection + rational-host bridges (F2/F3/I4/P2).
- **O-401-4** Evidence-indexed terminal/lift/engine acceptance (B3-B6, G1/G2, P1); large.
- **O-451-2** Canonical owner per H3 seed; account/discharge reduced to instances/references or typed carrier differences (B, S6, P3); large, Jeremy's call. Do not build parallel carriers.
- **O-451-3** Enumeration semantics for fourth/ninth counts reusing SeedNinthTenth/Seventeen machinery (C, P1).
- **O-451-4** Effective/reflective fixture carriers: DischargeSixth n≤2 restriction or generalized cells + counted-step effectiveness; Bool reflection (E, F, P2).

## Headline adversarial findings

1. Verified bullshit-as-defect: K401-S1, S2 (univalence/coproduct already explicitly fenced in headers — Kimi §3 restates the files' own fences as if findings).
2. Verified partial: name-only issues C1, C9, B1, B2; E3 understated by Kimi (C6 charge invariance exists) and now closed for injectivity/image/surjectivity.
3. Everything consequential (G1 asymmetric gate, C3 circle flag, D3 shortcutDist, E1-E3 stuttering carrier, B duplication) is † provisional behind the 429 — the honest state is fetch-repair, not compliance or dismissal.


---

<!-- slice: slice_501-650.md -->

# Kimi Aleph review — adversarial triage, batches 501–550 / 551–600 / 601–650

AuthorityEffect: None. Triage, not compliance. No push/PR/merge. Review file unedited.
No `fm/lean/Aleph/Discovery/**` target occurs in these batches; nothing there was touched.
No Mathlib added, no `sorry`/`admit`/axiom added. Relationship ≠ verification throughout:
a name/doc resemblance is never treated as a proved correspondence.

## Method, scope fences, numbering discrepancy

- Sources read at `dbccpage/omega_codex` main `cf80c893` via
  `/opt/hatch/bin/github call-read-tool get_file_contents` (72 targeted files fetched;
  no 429 encountered — one false-positive detector hit on a `429` substring inside
  content, corrected). Evidence below is from actual source text at that revision,
  not from Kimi's paraphrase. Files not fetched are not claimed as checked.
- **Numbering offset (new finding):** Kimi's "files 501–550" are
  `1.1.0.0.84.H3SeedTenth` … `1.1.0.0.133.PacketAdapter`, which are entries
  **511–560** in `aleph_listing.tsv`/`aleph_numbered.tsv`; likewise 551–600 =
  listing 561–610 (`.134`–`.183`) and 601–650 = listing 611–660
  (`.184`–`1.2.0.0.13.ObservationIdentity`). Kimi's numbering is uniformly
  listing − 10 in this range. IDs below keep Kimi's batch labels (K501/K551/K601).
- **Missing letters are absent from the slices as supplied**, not skipped here:
  501 has A–F,H,I (no G); 551 has A,D,E,F,G,H,I (no B,C); 601 has A,B,F,G,H,I,J
  (no C,D,E). Every letter present is enumerated; distinct sub-targets split.
- Lean: `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean` (4.35.0) standalone.
  Original no-import files compiled PASS: `.84 .86 .87 .88 .135 .136 .138 .141 .158
  .189 .193`, `1.2.0.0.1.Demo3Protocol`, `1.2.0.0.3.TokenFrontier`,
  `1.2.0.0.4.OntologyBasic` (14 files; `#print axioms` output thereby obtained for
  those, e.g. `.135` mostly axiom-free, `gauge_evaluation_invariant` Quot.sound).
  Everything with Aleph/root imports is **compile-unverified** standalone — stated
  per staged file. No lake build, no import-boundary check.
- Bounded fixes staged as corrected full copies under
  `~/workspace/kimi_triage/stage/fm/lean/Aleph/<file>` (17 files, minimal diffs,
  2–34 changed lines each; other slices' staged files untouched). Large items are
  open obligations, not staged rewrites. No duplicate owners created.

## Verdict counts

§2: **81 sub-targets** — LEGITIMATE 32, PARTIALLY LEGITIMATE 43, BULLSHIT 6,
UNVERIFIABLE-AS-STATED 0.
§3: **30 distinct defect assertions** — LEGITIMATE 8, PARTIALLY LEGITIMATE 14,
BULLSHIT 4, UNVERIFIABLE-AS-STATED 4.
§4: **8 proposals** grouped per batch (dispositions below, not verdict-counted).
Pattern: Kimi's *observations* are usually accurate; the bullshit is concentrated
in presenting already-fenced scope, correct authority separation, and
canonical-index characterizations as defects. The genuinely legitimate core is
declared-table/census fixtures wearing general names, the `.187/.188` namespace
collision, hardcoded census mismatches, and ontology authority projections.

---

## Batch 501–550 (§2: 26 sub-targets — L6 / P17 / B3)

| ID | Anchor → target | Verdict | Evidence (source at cf80c893) / disposition |
|---|---|---|---|
| K501-A1 | §2A import chains → `.89 .94 .98 .109 .110 .100 .107 .99 .95 .105 .96 .106 .115 .125 .126 .144 .116 .149 .163 .128 .129 .168` | PARTIALLY LEGITIMATE | Every chain verified verbatim in import lines (`.89→.175`; `.94→.98→.109→.110→.100→.107→.99`; `.95→.105`; `.96→.106`; `.115→.125→.126→.144`; `.116→.149,.163`; `.128/.129→.168`). But numeric prefix is a filing address, nowhere claimed as dependency order; defect is only the absent manifest. Obligation O1. |
| K501-A2 | §2A `#print axioms` → audit evidence | LEGITIMATE | Commands are requests, not output. Mitigated here for 14 standalone files actually compiled (above); rest compile-unverified. |
| K501-B1 | §2B `rank_is_minimum`, `rankTarget`, `Decides`/`FullRank` → `.86` | LEGITIMATE | `rankTarget n := choose2 (n-1)`; `Decides ↔ FullRank` via cone coordinates; theorem = cone decides + each one-triple deletion fails. No matrix/linear-map rank, no minimum-cardinality family. Staged: fence added to docstring (`.86` staged, compiles PASS). Rank interface = obligation O2. |
| K501-B2 | §2B `pairCount_eq` → `.86` | PARTIALLY LEGITIMATE | Arithmetic identity recursive counter = `choose2 (n-1)`, true; it does count cone coordinates via `rankTarget_eq_pairCount`, but no listing/enumeration theorem. |
| K501-B3 | §2B `twoTermOrbits_eq_noteFormula` → `.86` | PARTIALLY LEGITIMATE | Equality of two arithmetic definitions; no tuple enumeration. Note it also *refutes* the reading note's printed series — more than a control. |
| K501-B4 | §2B `free_no_bra_orbit`/`free_bra_orbit` → `.85` | BULLSHIT | Canonical-index characterization (attainment + uniqueness + index range `r/2 ≤ i ≤ r` resp. `i ≤ r/2`, count identities) is strictly stronger than a duplicate-free list; a list would be a corollary, not missing evidence. |
| K501-C1 | §2C `phi1Ordered`, `shiftSum` → `.88` | LEGITIMATE | Was: `phi1Ordered := shiftSum 0 0`, no `∀ g₁ g₂` bound; header says "least ordered shift sum". **Fixed staged**: `phi1Ordered_le_shiftSum` proved (disjoint triangle bounds `\|1-g1\|+\|g1\|≥1`, `\|-1+g1-g2\|+\|g2-g1\|≥1`), `.88` compiles PASS. |
| K501-C2 | §2C `readBack3_some_of_cost_le_three` → `.88` | LEGITIMATE | Bounds returned value `c ≤ 3`, not a cost. Staged doc fence; rename deferred (downstream name stability). |
| K501-C3 | §2C `cost3_arbTwice`, `first_pair_merge` → `.88` | PARTIALLY LEGITIMATE | Conjunctions of values from `costOf` table and `cost3` arithmetic; no semantic identification proved — but none is stated in the types either. |
| K501-D1 | §2D `fieldSize/twonessRank/extraPrice/verdict` tables → `.91` | PARTIALLY LEGITIMATE | Tables are hand-declared, but header already scopes: "Stage 1 minimality of U0 inside pre-frozen class C_left_tail", "Explicit finite enumeration of the 14 bills". `verdict` is tied to semantics by `interpretsU0_iff`; prices are not derived. |
| K501-D2 | §2D `u0_minimal_in_c_left_tail` first conjunct → `.91` | PARTIALLY LEGITIMATE | Quantifies over `verdict = constructivelyInterprets`; combined with `interpretsU0_iff` (13/14 bills) it does reach `interpretsU0`. Statement alone doesn't. |
| K501-D3 | §2D `interpretsU0_iff` excludes `cand2PartnerUnique` → `.91` | PARTIALLY LEGITIMATE | Exclusion explicit in name/doc; that bill is priced separately (`partnerUnique_uniform_ends_implies_uniqueChoiceBool`). Not a hidden gap. |
| K501-D4 | §2D `cand3LocalTrivialHolonomy` → `.91` | PARTIALLY LEGITIMATE | `interpretsU0` for it is *defined* as the three-cycle Bool bundle family; no arbitrary-bundle claim in type. Generalization = obligation, not defect. |
| K501-D5 | §2D `u0Floor` tautological → `.91` | PARTIALLY LEGITIMATE | `∀ X, Nonempty (Ends X) → Nonempty (Ends X)` — intentionally the floor obligation; named as such. |
| K501-E1 | §2E `fork5_heyting_wlem_separation` → `.114` | PARTIALLY LEGITIMATE | Operations are the correct 5-upset algebra by inspection, but no laws were proved; theorem was table values. **Fixed staged**: `fork5_lattice_laws` + `fork5_neg_pseudocomplement` added (exhaustive `decide` on `Fin 5`; extracted snippet compiles PASS; `.114` file compile-unverified, imports). Kripke semantics still interpretive — correctly. |
| K501-F1 | §2F `Request.fromClaim`/`claimedAuthority` vs `executeWithGate` → `.122` | BULLSHIT (as defect) | Observation true, conclusion backwards: claimed authority *must not* affect the gate; grant alone decides (`no_pay_without_grant`, `request_gate_matches_grant`). Staged: `claimed_authority_does_not_gate` theorem + fence (compile-unverified, imports `.141`). |
| K501-H1 | §2H `one_size : (1:Nat)=1` → `.84` | LEGITIMATE | Reflexive triviality. Harmless; deletion only if no downstream use (unchecked). |
| K501-H2 | §2H `two_additions_return_iff` → `.87` | LEGITIMATE | Conjunction of two list equalities, no iff. |
| K501-H3 | §2H `defect_packet_does_not_determine_local_pass_count` → `.110` | PARTIALLY LEGITIMATE | Pointwise `isLocalGreenTriple x ≠ y` with equal packets; a count statement follows for singleton samples but isn't stated. |
| K501-H4 | §2H `presentation_blind_spot` → `.120` | PARTIALLY LEGITIMATE | `_hdistinct` unused (underscore-named, so disclosed); content is congruence along equal reports. |
| K501-H5 | §2H `reach_iff_some_writing` arbitrary `Bij` → `.85` | BULLSHIT | Header explicitly: "`reach_iff_some_writing` quantifies over every `Bij`, as the pin's two-line argument does"; bound-preserving form is `result_iff_A/B`. Disclosed design, not overclaim. |
| K501-H6 | §2H round classifications need `TwoTerm u` → `.85` | PARTIALLY LEGITIMATE | Hypothesis explicit in every such statement; "classification of reachable states" would overclaim, the types don't. |
| K501-I1 | §2I `.98` vs `.109` repetition | PARTIALLY LEGITIMATE | Parallel packet constructions real (`source_*_via_omega` ×5 in `.98`, ×2 in `.109`); carriers differ (kind vs one-bit). Consolidation = obligation O3, not a bounded fix. |
| K501-I2 | §2I `.100` vs `.105` quotient repetition | PARTIALLY LEGITIMATE | Diagnostic vs local quotient, 230/310 lines, shared pattern; distinct relations. O3. |
| K501-I3 | §2I `.94` vs `.95` key/kernel repetition | PARTIALLY LEGITIMATE | `.95` is the general carrier-kernel form, `.94` the Bool/Fin3/Fin4 instance — instance vs generalization, not pure duplication. |
| K501-I4 | §2I `source_*_via_omega` wrapper layer | PARTIALLY LEGITIMATE | Wrappers exist and obscure the authoritative interface; they are also the compatibility surface. O3. |

## Batch 551–600 (§2: 26 sub-targets — L8 / P15 / B3)

| ID | Anchor → target | Verdict | Evidence / disposition |
|---|---|---|---|
| K551-A1 | §2A import order → `.134→.183`, `.139→.140→.171`, `.152→.153/.174/.176`, `.153→.178/.179/.189`, `.167→.180`, `.175→.134` | PARTIALLY LEGITIMATE | All verified in import lines (`.153` also imports `.189`, in Kimi's next batch). Same filing-address point as K501-A1. O1. |
| K551-A2 | §2A provenance/`#print axioms` ≠ owners' proofs | LEGITIMATE | As K501-A2. |
| K551-D1 | §2D `nextFamilyP_complete_repair` no positive budget → `.137` | PARTIALLY LEGITIMATE | Membership theorem only; docstring already "funded extension blocks for every proposal". Staged doc fence: proposal ≠ enabled/executable (compile-unverified, import). |
| K551-D2 | §2D `nextFamilyP_nonempty`/`unlicensed_fixture` → `.137` | PARTIALLY LEGITIMATE | True and *proved in-file*: funded blocks still `enabledP = false`. The file exhibits the trap rather than falling into it. |
| K551-D3 | §2D downstream use as available-response family unsound → `.137` | BULLSHIT | `enabledP`, `step_of_disabled`, `proposal_not_execution`, `budget_gates_execution` already separate proposal/enabled/execution. Hypothetical misuse is not a defect in this file. |
| K551-E1 | §2E `censusOneUnaryFormData2`/`censusTwoUnaryFormsData2` hardcoded mismatch → `.176` | LEGITIMATE | Both counters derived from same `u := unarySeparatedBool r 0 1`; `misC` literally unchanged. Header's "8/8, 64/64 agreement" was not computed. **Fixed staged**: independent `ctxSeparableBool` over explicit well-formed unary contexts `⟨f,[none]⟩`, mismatch genuinely counted (compile-unverified, imports `.153`; values must re-decide to `(8,2,2,0)`/`(64,28,36,0)` under lake — if not, that itself is a finding). Note `separableGeneralBool` (`.152`) cannot be used: `.152` imports `.176`. |
| K551-E2 | §2E `mixed_arity_and_binary_data3_censuses` hides counts → `.152` | LEGITIMATE | Exposes only total 256 and `twoC + apC = 256`; `mixedArityData2Census` 5-tuple exists in def. Full-tuple theorem needs actual values from a build — obligation O4 (not guessed). |
| K551-F1 | §2F `.136` minimum arity/cover header | PARTIALLY LEGITIMATE | Header itself: "Concrete Python/Rust programs and vertex-cover optimization are not verified here." Criterion proved, cardinality minimum not — and fenced. |
| K551-F2 | §2F `minimum_has_two_orientations` → `.138` | PARTIALLY LEGITIMATE | `forwardCut.first ≠ reverseCut.first` by `decide`; adjacent comment fences undeclared-language cost. Name still broader than type. |
| K551-F3 | §2F `no_terminal_default` → `.135` | PARTIALLY LEGITIMATE | Genuine diagonal argument over `Unit → Bool`, doc says "quantified no-default theorem, not a status-label convention"; compiles PASS, axiom-free. Generality is exactly the stated type. |
| K551-F4 | §2F `m6_renorm_uv_regulator` → `.145` | PARTIALLY LEGITIMATE | More than a fixture (non-factorization of `E_bare`, regulator iff), less than renormalization theory; header keeps continuum `SD-08C`/`OWE-46` explicitly open. |
| K551-F5 | §2F `no_return_to_class` → `.153` | LEGITIMATE | Concludes only `rungElems t = rungElems s`. |
| K551-F6 | §2F `no_return_class_and_recurrence_is_stutter` → `.179` | LEGITIMATE | Same element-count conclusion; stronger forms in `.154` (not fetched; Kimi's pointer unverified here). |
| K551-F7 | §2F `reach_decided_by_part` → `.175` | LEGITIMATE | Existential reachability iff, no decision procedure. (Decidability may follow from `.134` criterion — not this theorem.) |
| K551-F8 | §2F `star_shaped_loop_cochain_zero` → `.182` | LEGITIMATE | Takes `contractible_to_empty : SwapMoves … loop []` as hypothesis; no star-shaped system, no contraction constructed. |
| K551-G1 | §2G `Licensed`/`UniqueFibers` two-point → `.143` | PARTIALLY LEGITIMATE | `UniqueFibers` forces exactly one element per Bool fiber; `acceptsIndexed` exactly two-entry lists. But frame/scope/fibers already separate conjuncts. Staged doc fence (compile-unverified, imports). |
| K551-H1 | §2H list/nodup/range/sum duplication `.134 .142 .148 .152–.154 .161 .172` | PARTIALLY LEGITIMATE | Repetition real (files 15k–181k chars); consolidation is a large refactor with convention-drift risk both ways. O3. |
| K551-H2 | §2H report-image factorization `.141 .158 .173 .183` | PARTIALLY LEGITIMATE | `.141`/`.158` compile standalone PASS; parallel APIs real. O3 — recover canonical owner before merging. |
| K551-H3 | §2H rational arithmetic `.145 .148` + Gaussian modules | PARTIALLY LEGITIMATE | As H1. |
| K551-H4 | §2H replay/guarded-transition duplication `.137 .141 .142 .159` + Rung | PARTIALLY LEGITIMATE | As H1; acceptance/refusal conventions genuinely differ per domain. |
| K551-I1 | §2I `chain_separates_wlem_em` Fin 3 table → `.171` | PARTIALLY LEGITIMATE | Was `decide` on values only. **Fixed staged**: `chain3_heyting_laws` (lattice laws + pseudocomplement, exhaustive `decide`; compile-unverified, imports). |
| K551-I2 | §2I `.161` Int/Gaussian vs Hilbert spaces | BULLSHIT (as defect) | Header: "no physical reading is given to phases, populations or histories"; carriers named `Int`/`GaussInt` throughout. |
| K551-I3 | §2I `.164/.165` spin selection vs physical spectrum | PARTIALLY LEGITIMATE | Exact Nat selection laws; header is calibration-grid scoped. Physical reading would be importation, not in types. |
| K551-I4 | §2I `.177` vs continuum Lorentzian geometry | BULLSHIT (as defect) | Header: "Nothing here claims continuum differential geometry or empirical trials." |
| K551-I5 | §2I `.159/.170` gate/ledger vs authority/authenticity | PARTIALLY LEGITIMATE | `.159` header fences competence/generalization; digest/held-out fields are supplied data, authenticity not derived. |
| K551-I6 | §2I `.170` counts rows, no `obligationId` uniqueness | LEGITIMATE | `batchAccountedBool` = no-silent + receipt only. **Fixed staged**: `distinctObligationIds` predicate + `batchAccounted_does_not_imply_distinct_obligations` counterexample (compile-unverified, imports). |

## Batch 601–650 (§2: 29 sub-targets — L18 / P11 / B0)

| ID | Anchor → target | Verdict | Evidence / disposition |
|---|---|---|---|
| K601-A1 | §2A `.187`/`.188` same namespace/names | LEGITIMATE | Both `namespace WitnessedDifference.WdpBatch8`; **25 shared declaration names** (of 30 each), incl. all 8 Kimi lists, several with Int vs Rat carriers. Cannot co-import. **Fixed staged**: `.188` namespace → `WitnessedDifference.WdpBatch8Rat` (2 lines + note; compile-unverified, `WitnessedDifference.Core` import; code search found no Lean importer of `.188`, only review/ledger mentions). Downstream qualified references, if any outside search, break loudly — desired. |
| K601-B1 | §2B `gaussian_rat_one_plus_i_inverse` Int fields → `.184` | LEGITIMATE | Proves doubled equations `2`,`0` over `Int`; doc claims `ℚ(i)` inverse. **Fixed staged**: `gaussian_rat_one_plus_i_inverse_exact` over `Rat` (`decide +kernel`, snippet PASS; file compile-unverified). No field structure claimed now. |
| K601-B2 | §2B `skew_complex_structure_two_orientations` ends `b*b=1`, Int not Rat → `.184` | LEGITIMATE | As stated. **Fixed staged**: corollary `skew_complex_structure_b_eq_one_or_neg_one` (natAbs argument, snippet PASS). Rational-matrix reading still unformalized, now fenced in doc. |
| K601-B3 | §2B `unsquared_l2_fails_disjoint_additivity` no norm defined → `.184` | PARTIALLY LEGITIMATE | Squared-value comparison `2 ≠ (1+1)(1+1)` does refute additivity for any norm with those squares; docstring states that reading. No `‖·‖₂` definition. |
| K601-B4 | §2B `closure_round_bound_allPairs` bound supplied as `hstep` → `.186` | PARTIALLY LEGITIMATE | Theorem is projection of hypothesis + three values; docstring is explicitly conditional ("Whenever each active round…"). No policy/progress derivation. |
| K601-B5 | §2B `postnikov_preserves_pi0_refutes_sn_tower` → `.187/.188` | LEGITIMATE | `snPi0 0 = 0 ≠ 1 = snPi0 1` only; no space/tower/preservation formalized, despite docstring narrating the topological argument. |
| K601-B6 | §2B `first_separation_six_mu1_ties_and_two_mu2_unary_minima` → `.187/.188` | LEGITIMATE | `totalDeclaredCandidates = 111` tautological `let`; `sixCostTwoMinima = [⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,2⟩×4]` duplicates. **Staged** (`.187`): `sixCostTwoMinima_has_duplicates` fence theorem (compile-unverified). Enumeration of 111 = obligation O5. |
| K601-B7 | §2B `closed_baseline_reading_l_and_f_tree_census` → `.187/.188` | LEGITIMATE | Checks fields of declared `BaselineTreeSummary` records `⟨2,4,3,0,0,0,1⟩`, `⟨3,20,16,0,0,0,3⟩`; no search tree represented. |
| K601-B8 | §2B `genesis_three_axis_verdict_and_w1_collision_certificate` → `.189` | LEGITIMATE | Declared-record field preservation + fresh-label fixture. Staged doc fence; `.189` compiles PASS. |
| K601-B9 | §2B `forced_census_column_twelve_row_verdict_and_countermodel` → `.189` | LEGITIMATE | 144/64 columns are declared Bool tables (`forcedOverAll144Engines` etc.); general content is replay monotonicity. Staged doc fence; compiles PASS. |
| K601-F1 | §2F `no_authority_without_descent` is `h.1` → `1.2.0.0.4.OntologyBasic` | LEGITIMATE | `HasAuthority := DescendsToReal0 ∧ Authoritative` by definition; projection. Staged doc fence; compiles PASS, axiom-free. AuthorityEffect: None preserved. |
| K601-F2 | §2F `ValidatedClaimPacket.authority_descent` field → OntologyBasic | LEGITIMATE | Descent implication is a structure field, supplied not derived. |
| K601-F3 | §2F `TruthPacket.authority`, `defaultOntologyAxioms` packaging → OntologyBasic | LEGITIMATE | `truthIsTerminalizedStructure := fun t => t.authority` etc. — projections of fields. |
| K601-F4 | §2F bridge positive authority takes descent hypothesis; `claimPacketFromPrimitiveTerminal` arbitrary descent props → `1.2.0.0.5.OntologyPrimitiveBridge` | PARTIALLY LEGITIMATE | Descent props are parameters, but bridge does real work: status classification + no-authority/refusal directions proved from them. Authority derivation from certificates remains open — obligation O6, not a false theorem. |
| K601-G1 | §2G no proof-certificate completeness → `1.1.3.0.1.ExecutableReasoning` | LEGITIMATE | `checkProof_sound` only; no `Derivable → ∃ p, checkProof … = true`. Graph fragment has `graph_derivable_iff_reachable` but checked forms are still soundness-only. Completeness = obligation O7 (finite theory: derivation-to-certificate extraction is plausible bounded work). |
| K601-G2 | §2G no countermodel completeness / search completeness → ExecutableReasoning | LEGITIMATE | `checkCountermodel_sound` only. O7. |
| K601-G3 | §2G `checked_verdicts_exclusive` one-directional | PARTIALLY LEGITIMATE | True and correctly stated; exclusivity in the other direction is the same statement contraposed. The gap is G1/G2, not this. |
| K601-G4 | §2G `#print axioms` files `.1.1.3.0.2/.3` not audit results | LEGITIMATE | As K501-A2. |
| K601-H1 | §2H `acceptanceMismatch` collapses `none`/`some ""` → `.193` | PARTIALLY LEGITIMATE | Deliberate, exposed by `absent_acceptance_source_matches_empty`. **Staged**: `sourceExactMismatch` + distinguishing theorem for callers needing exactness; `.193` compiles PASS. Changing default semantics = Woland policy call, not staged. |
| K601-H2 | §2H `receiptSourceMismatch` ignores unbound expected → `.193` | PARTIALLY LEGITIMATE | Deliberate, exposed by `unbound_receipt_source_ignored`; same staged exact variant covers it. |
| K601-I1 | §2I `single_token_deterministic_collapse` = mul commutativity → `1.2.0.0.3.TokenFrontier` | LEGITIMATE | Unused `t`, `h_num_pos`, `base_mass` (linter warnings confirm). Staged `retained_mass_num_den_comm`; compiles PASS. |
| K601-I2 | §2I `zero_retained_mass_triggers_refusal` projects `m.num = 0` → TokenFrontier | LEGITIMATE | `isZeroMass` definitionally that; no refusal constructed. |
| K601-I3 | §2I `validStepTransition` ignores phase/digest → `1.2.0.0.1.Demo3Protocol` | PARTIALLY LEGITIMATE | Doc scopes it: "Monotonic Fuel Step Invariant". Name broader than fuel/stepIndex content. |
| K601-I4 | §2I `model_self_claim_insufficient` concludes `oracleVerified = true`, claim field unused → Demo3Protocol | LEGITIMATE | Proof is `c.h_valid`. Staged `model_claimed_verified_independent` (both claim values with oracle true); compiles PASS. |
| K601-I5 | §2I `not_bijective` proves `BoolBijective Bool.not` → `1.2.0.0.9.PrimitiveCats` | PARTIALLY LEGITIMATE | Name parses as negation, statement is clear; rename-only issue. |
| K601-I6 | §2I `1.2.0.0.10.PrimitiveContact` status/verdict strings | PARTIALLY LEGITIMATE | `contactStatusCurrent`/`contactVerdictPrimary` are `String` defs; theorem content is history length + `native_kernel_initial`. |
| K601-I7 | §2I `1.2.0.0.13.CorrectionCensus` counts are `#guard`s | LEGITIMATE | 13 `#guard`s, no named census theorems (one anonymous `example`). Promoting to theorems needs build-verified `decide` — obligation O8, not staged unverified. |
| K601-J1 | §2J later-numeric owners `.191→.192`, `.195→.196`, AcceptanceLawCollision→`.36`, AttestationControls→`.21`, CorrectionCensus→`.48` | PARTIALLY LEGITIMATE | All verified in import lines. O1. |
| K601-J2 | §2J duplicated collision/abs/sum/realification machinery | PARTIALLY LEGITIMATE | Real; consolidation O3. `.187/.188` instance now namespace-separated (K601-A1). |

---

## §3 distinct defect assertions (30 — L8 / P14 / B4 / U4)

Positive §3 lists ("source contains proof scripts for …") are relationship claims,
not verified here beyond the 14 standalone compilations; not counted as defects.

| ID | Assertion | Verdict | Note |
|---|---|---|---|
| K501-S1 | No compilation/execution/axiom profile established | PARTIALLY LEGITIMATE | True of Kimi's review; now partially discharged: 14 files compile standalone 4.35.0 with axiom output. Remainder compile-unverified. |
| K501-S2 | External repos/pins/Python/Rust/censuses correctness not established | UNVERIFIABLE-AS-STATED | Pins cited in headers (e.g. `.84/.85/.88` H3V7N5QF) not fetched/checked in this slice. |
| K501-S3 | No general orbit enumeration from `.86` arithmetic | PARTIALLY LEGITIMATE | = K501-B2/B3. |
| K501-S4 | No linear-algebraic rank minimum / min-cardinality family | LEGITIMATE | = K501-B1. |
| K501-S5 | No least ordered shift sum over all gauges in `.88` | LEGITIMATE | Was true; **now proved staged** (K501-C1). |
| K501-S6 | No universal U0 minimality beyond `.91` menu | PARTIALLY LEGITIMATE | = K501-D1–D5; menu scope already in header. |
| K501-S7 | No formal Heyting separation from Fork5 alone | PARTIALLY LEGITIMATE | Laws now staged (K501-E1); Kripke semantics remains interpretation. |
| K501-S8 | No computability/self-interpreter obstruction from `.90` diagonal | BULLSHIT (as defect) | Header: "makes no claim about computability… `no_closed_self_interpreter` not carried". |
| K501-S9 | No operational calibration/uncertainty/certification from `.117` | PARTIALLY LEGITIMATE | Header fences VIM/external certification; packet fields (`calibrates`, uncertainty) are supplied structure. |
| K501-S10 | No Bell/contextuality model from `.133` CHSH | PARTIALLY LEGITIMATE | Bound is general over ±1 assignments; but theorem name `contextuality_is_a_missing_global_table` overclaims — second conjunct is `4 ≠ ≤2` arithmetic. |
| K501-S11 | No origin/autonomous continuation/cosmology from `.131` | BULLSHIT (as defect) | Header fences phenomenological classification; grammar/terminal invariance is the content. |
| K551-S1 | No compilation/execution/axiom profile | PARTIALLY LEGITIMATE | As K501-S1 (`.135 .136 .138 .141 .158 .189` of this range compile). |
| K551-S2 | External programs/repos/pins/audits correctness | UNVERIFIABLE-AS-STATED | Not fetched. |
| K551-S3 | No general computable executor from `detRun_sound` alone | PARTIALLY LEGITIMATE | `detRun_sound : Reach … (detRun n w)` is soundness; executor completeness lives (if anywhere) in `reachChecker_iff_check` family, not this lemma. |
| K551-S4 | No enabled continuation from `nextFamilyP` membership | PARTIALLY LEGITIMATE | = K551-D1/D2; proved in-file. |
| K551-S5 | No independent general-context validation from unary census mismatch fields | LEGITIMATE | = K551-E1; fixed staged. |
| K551-S6 | No minimum-cover / universal terms floor / general renormalization from named files | PARTIALLY LEGITIMATE | = K551-F1/F2/F4; headers largely fence. |
| K551-S7a | No formal Heyting theorem from `.171` Fin 3 table alone | PARTIALLY LEGITIMATE | Laws now staged (K551-I1). |
| K551-S7b | No continuum Regge/QM/spin/metrology/institutional authority | PARTIALLY LEGITIMATE | Mostly header-fenced (K551-I2–I5); supplied-field content remains. |
| K551-S8 | No origin/autonomous continuation/cosmology | BULLSHIT (as defect) | No such claim in fetched headers. |
| K601-S1 | No compilation/execution/`#guard`/axiom profile | PARTIALLY LEGITIMATE | `.189 .193` + three `1.2.0.0.x` files compile; `#guard` success in CorrectionCensus still unverified (imports). |
| K601-S2 | External programs/runs/commits/manifests/custody correctness | UNVERIFIABLE-AS-STATED | Woland custody fields are data; external artifacts not fetched. |
| K601-S3 | No Gaussian-rational field from `.184` Int calculation | LEGITIMATE | = K601-B1; Rat-coordinate form now staged, field still not defined. |
| K601-S4 | No Postnikov / cycle-space / search-tree termination from fixtures | LEGITIMATE | Postnikov K601-B5, tree K601-B7; `.186` cycle rank is arithmetic identity `completeGraphCycleRank m + (m-1) = completeGraphEdges m`, no cycle space constructed. |
| K601-S5 | No 144/64-engine census classification from declared tables | LEGITIMATE | = K601-B9. |
| K601-S6 | No autonomous demand-driven termination from `run_budget` | UNVERIFIABLE-AS-STATED | Located in `1.2.0.0.5.AutonomousStepping` (`finite_saturation_steps : (run_budget s b).steps = s.steps + b`); body not fetched in this slice, so neither confirmed nor refuted. |
| K601-S7 | No authority/truth independent of supplied ontology fields | LEGITIMATE | = K601-F1–F4. |
| K601-S8 | No general completeness of executable reasoning checkers | LEGITIMATE | = K601-G1/G2. |
| K601-S9 | No continuum QM from parity tables / empirical probability from channel models | PARTIALLY LEGITIMATE | Finite/rational scope in types; interpretation importation risk only. |
| K601-S10 | No origin/autonomous continuation/cosmology | BULLSHIT (as defect) | As K551-S8. |

## §4 proposals, grouped per batch (8)

- **K501-P1** Connect arithmetic/canonical-index results to finite semantics
  (`.86` orbit/rank, `.85` free orbits): PARTIALLY accepted — `.85` already
  stronger than asked (K501-B4); `.86` enumeration/rank interface is O2.
- **K501-P2** Consolidate semantic owners before more adapters (LGGR quotient/packet,
  H3 carriers): accepted as obligation O3; not a bounded slice, owner recovery first.
- **K551-P1** Explicit proposal/census interfaces (`.137`, `.152/.176`): largely
  done — `.137` already separate (doc fence staged), `.176` census fixed staged,
  `.152` full tuple O4.
- **K551-P2** Consolidate finite-list/sum + report-image infrastructure: O3.
- **K551-P3** Align headline names with comparison classes (minima packaging,
  element-count/fixture renames): accepted in principle; renames deferred pending
  downstream-use check (name stability), doc fences staged where bounded.
- **K601-P1** Separate declared census records from computed enumerations:
  accepted; fences staged (`.187/.189`), real enumerations O5.
- **K601-P2** Consolidate carriers/generic factorization; resolve `.187/.188`
  collision: collision resolved staged (K601-A1); rest O3.
- **K601-P3** Evidence-producing assumptions explicit at API boundaries
  (ontology descent, Woland custody, certificate existence, WDP census):
  accepted; ontology fence staged, certificate completeness O7, custody/census O5/O6.

## Staged fixes (17 files, `~/workspace/kimi_triage/stage/fm/lean/Aleph/`)

Compile PASS standalone (Lean 4.35.0): `.86` (doc fence), `.88`
(`phi1Ordered_le_shiftSum` + doc), `.189` (doc fences), `.193`
(`sourceExactMismatch`), `1.2.0.0.3.TokenFrontier` (alias),
`1.2.0.0.1.Demo3Protocol` (independence), `1.2.0.0.4.OntologyBasic` (doc fence).
Compile-unverified (imports block standalone; snippets/analogues checked where
noted): `.114` fork laws (snippet PASS), `.122` claimed-authority theorem,
`.137` doc, `.143` doc, `.170` distinct-ids, `.171` chain laws,
`.176` independent census, `.184` Rat inverse + skew corollary (snippets PASS),
`.187` duplicates fence, `.188` namespace rename.
All staged copies are full files with minimal diffs; no renames of existing
declarations (downstream stability), no new owners.

## Open obligations (large / build-dependent)

- O1 Owner/dependency manifest distinguishing local proofs, adapters, `E*`
  re-exports (K501-A1, K551-A1, K601-J1). Also record Kimi-vs-listing numbering offset.
- O2 `.86`: actual rank interface or minimum-cardinality deciding family;
  explicit orbit enumeration for `twoTermOrbits`/`pairCount`.
- O3 Consolidation: LGGR quotient/packet, finite-list/sum core, report-image
  factorization, collision/abs/sum APIs — owner recovery first, no parallel runtime.
- O4 `.152`: expose full `mixedArityData2Census` tuple (values from a real build).
- O5 Declared→computed: 111-candidate enumeration (`.187/.188`), baseline search
  trees, 144/64-engine census derivation (`.189`), Woland custody evidence.
- O6 Ontology: construct descent evidence from terminal packet/certificate, or
  prove impossibility; until then authority is typing only.
- O7 ExecutableReasoning completeness: derivation→accepted proof certificate,
  nonderivation→accepted countermodel (finite fragment), search bounds.
- O8 CorrectionCensus `#guard` counts → named theorems, build-verified.
- Build verification owed for all compile-unverified staged files, incl.
  re-deciding `.176` census values and `.188` namespace downstream references.

---

# Remediation receipt (PR #1277 review, M01–M09)

**AuthorityEffect: None.** Added in response to the PR #1277 review.
All rows below were completed in the remediation pass; evidence classes
(snippet / module / import-closure) are kept separate, and fences are
stated where a check could not be run.

| Item | Subject | Status |
|---|---|---|
| M01 | Compile all 26 modified modules + import closure | done (bounded) — full transitive import closure (95 modules: 26 modified + 69 deps) fetched and compiled module-by-module in dependency order under BOTH pinned v4.33.0 (`fm/lean/lean-toolchain`) and v4.35.0: **26/26 modified modules PASS both** after two fixes found by this check (Swarm `decide`→`simp [distinctObligationIds]`, PR-introduced; chain3 laws restated over local `chainMeet`/`chainJoin`/`chain3Meet` tables, no `Min (Fin n)` in v4.33). Full `lake build` not run: needs essentially all of fm/lean (~731 Aleph files, 58 libs) via MCP; note only 5/26 modified modules are in `Aleph.lean`'s 414 imports, so `lake build Aleph` alone would not check the other 21. pr-fast CI status unverifiable via connector (403 on check runs). |
| M02 | WdpBatch8/WdpBatch8Rat co-import regression | done — `fm/lean/verification/WdpBatch8CoImportCheck.lean` imports both .187/.188, 9 `#check`s across both namespaces, PASS v4.33.0 and v4.35.0; exactly 25 shared names confirmed; no .lean file imports either module, no fm/lean consumer of Rat decls under old namespace (code search). |
| M03 | Recompute unary census | done — census recomputed by `#eval` on compiled module: (8,2,2,0), (64,28,36,0), (32,14,0,14), data3 (512,16,496); all match in-file claims. Semantic certification (ctxSeparableBool ↔ separable) NOT proved — exact obligations U1/U2/U3 recorded in UnaryCheckConverse docs; census is finite regression evidence. |
| M04 | Correct the 501–650 source-verification overclaim | done — this section |
| M05 | Import-boundary check | **PASS** — checker exists at `fm/lean/Aleph/check_import_boundary.py`, invoked by `pr-fast.yml`; CI run 49079440183 passed: 728 Aleph sources and 185 local dependencies checked. (Supersedes the earlier bounded claim that no checker could be located; that search missed `check_import_boundary.py`. The bounded closure check — zero added import lines, no `import Mathlib`/sorry/admit/axiom in the 95-module closure — remains as supplementary evidence.) |
| M06 | Axiom audit of new theorems | done — every PR-added theorem `#print axioms`-audited on compiled modules; all within {propext, Classical.choice, Quot.sound}, several axiom-free (incl. phi1Ordered_le_shiftSum [propext, Quot.sound]; Heyting completions [propext]). |
| M07 | Narrow/complete Heyting certification | done (completion) — fork5_heyting_completion + chain3_heyting_completion add bounds, idempotence, join-over-meet, neg = imp · 0, implication adjunction; chain3_neg_pseudocomplement proved; unsupported '4-element Boolean diamond' header claim removed; docs narrowed to exact laws, no structure instance packaged. Module-compiled both toolchains (see M01). |
| M08 | Taxonomy: evidence/claim/defect/repair dimensions | done — this section |
| M09 | Detector-category handoff to Aleph IR/NF | done — this section (handoff only, not implemented here) |

## M04 — 501–650 verification scope, corrected

The governing fence at the top of this ledger previously described slice
501–650 with an unqualified source-verification claim. That was an
overclaim and contradicted this ledger's own rows: of the 119 rows in
501–650, exactly **4 are UNVERIFIABLE-AS-STATED** — K501-S2 and K551-S2
(external repos/pins/programs not fetched), K601-S2 (external
programs/runs/manifests/custody not fetched), and K601-S6 (the
`AutonomousStepping` body was not fetched, so the assertion is neither
confirmed nor refuted). The reviewer's count of four was verified against
the rows, not assumed. The corrected statement, now used in the governing
fence, is:

> Slice 501–650 received targeted source verification across 72 files. Four assertions remain unverifiable. External artifacts, unfetched declarations, and compilation-dependent claims remain outside the verified scope.

Aggregate counts in this ledger (642 rows; per-slice and per-verdict) are
**enumeration counts, not source-checked counts**. Source checking extends
only to the fetched subsets named in each slice's fence: targeted files in
501–650 as bounded above; 10 non-provisional rows in 401–500 (144 rows are
provisional †); the fetched subset in 101–200; one fetched file plus
standalone logic checks in 201–300 and 301–400; GitHub fetches plus
size-matched local copies in 1–100. Any citation of the totals must carry
that fence.

## M08 — Taxonomy: four independent dimensions per row

The appendix is a **derived classification of the historical
adjudications** in this ledger, generated by the deterministic rules
below — not a fresh verification of every underlying claim. Counts
describe the recorded classifications, not independently established
mathematical truth.

The single verdict column conflated four questions. Each of the 642 rows
now also carries, in the appendix TSV below, four independent dimensions.
**No verdict was reclassified**: LEGITIMATE 61 / PARTIALLY LEGITIMATE 300 /
BULLSHIT 51 / UNVERIFIABLE-AS-STATED 218 / PROPOSAL 12 are preserved
exactly, and the validator reconciles them. Row ids are the ledger's
existing stable ids (634 table rows) plus the 8 grouped §4 proposal
bullets in 501–650 (K501-P1/P2, K551-P1/P2/P3, K601-P1/P2/P3), which were
already counted in the 642 but had no table row; no new ids were invented.

- **EvidenceStatus**: `sourceVerified` (fetched repo source at the pinned
  revision, or listing metadata where the row says so),
  `localCopyVerified` (size-matched local copy, slice 1–100),
  `suppliedOnly` (rests on Kimi's quoted text / provisional † / conditional
  logic check), `unavailable` (target or external artifact not fetched, or
  no anchor).
- **ClaimStatus**: `correct` / `incorrect` / `conditional` (sound only
  conditional on the quoted statement) / `undecided`.
- **DefectStatus**: `genuine` / `alreadyFenced` (true scope, already
  fenced in source — the largest BULLSHIT/PARTIALLY class) / `noDefect` /
  `undecided`.
- **RepairStatus**: `unnecessary` / `proposed` / `staged` / `verified` /
  `open`. `verified` is used **only** where the row itself records a
  compile pass and does not also record compile-unverified (10 rows);
  every other staged fix is `staged`, however plausible, until the M01
  compile receipt lands.

### Derivation rules (deterministic, from verdict + row notes)

The appendix is generated by these rules and checked by
`validate_taxonomy.py` (committed alongside this ledger at
`fm/lean/Aleph/Education/validate_taxonomy.py`; run it with no argument
to validate this file, or pass a ledger path);
editing a verdict or note without regenerating the appendix fails the
validator. The rules classify the *recorded* adjudication; they do not
re-adjudicate.

1. Evidence: UNVERIFIABLE rows are `unavailable` when the note says the
   target/external artifact was not fetched or unanchored, else
   `suppliedOnly`. Provisional † rows (401–500) are `suppliedOnly`; the 10
   non-† rows there are `sourceVerified`. Slice 501–650 non-unverifiable
   rows are `sourceVerified` (targeted fetch, M04 fence applies);
   301–400 rows are `sourceVerified` only where the note marks FETCHED
   (or listing-size verified), else `suppliedOnly`; 201–300 likewise for
   the one fetched file; 101–200 LEGITIMATE/PARTIALLY rows are the fetched
   subset (`sourceVerified`), proposals `suppliedOnly`; 1–100 line-cited
   rows are `localCopyVerified`, purely conditional rows `suppliedOnly`.
2. UNVERIFIABLE-AS-STATED ⇒ claim `undecided`, defect `undecided`, repair
   `open`, reason `unverifiableEvidence`. PROPOSAL ⇒ claim `undecided`
   (a proposal is not a truth claim), defect `noDefect`, repair
   `proposed`, reason `proposalNotClaim`.
3. LEGITIMATE ⇒ claim `correct`, defect `genuine`, except two true-scope
   rows whose notes say the scope was already fenced / not a source defect
   (K101-F7, K201-S6): defect `alreadyFenced`, reason `scopeNoteVerdict`,
   verdict kept.
4. BULLSHIT: where the note shows already-fenced scope (including every
   "BULLSHIT (as defect)" row) ⇒ claim `correct` (or `conditional` if
   provisional †), defect `alreadyFenced`; where the note shows a false
   statement ⇒ claim `incorrect` (or `conditional` if †), defect
   `noDefect`; repair `unnecessary` either way. If neither basis is
   legible from the note ⇒ claim/defect `undecided`, reason
   `bullshitBasisUnclear` (3 rows).
5. PARTIALLY LEGITIMATE: claim `conditional` when the evidence is
   supplied-only/provisional, else `correct`. Defect is `alreadyFenced`
   only when the note carries fenced-scope signals and no genuine-residue
   signals, `genuine` only for the converse, `noDefect` where the note
   says so explicitly; **mixed or silent notes stay `undecided`** with
   reason `partialMixed` rather than being forced (200 rows). This is the
   honest residue of the conflated verdict, not a new adjudication.
6. Repair: `verified`/`staged` from explicit staged-fix notes as bounded
   above; `unnecessary` for already-fenced/no-defect/no-fix rows;
   `proposed` for proposals and recommendation rows; otherwise `open`.

Ambiguity accounting: defect is `undecided` on 421 rows
(`unverifiableEvidence` 218 + `partialMixed` 200 + `bullshitBasisUnclear`
3); claim is `undecided` on 233 rows (the same 218 + 3, plus 12
`proposalNotClaim`). Fetch-repair (evidence) and note-splitting
(partialMixed) are the two distinct ways that count comes down; they must
not be conflated.

### Cross-counts (generated; validator-reconciled)

| Dimension | Value | Count |
|---|---|---|
| evidence | localCopyVerified | 31 |
| evidence | sourceVerified | 153 |
| evidence | suppliedOnly | 381 |
| evidence | unavailable | 77 |
| claim | conditional | 265 |
| claim | correct | 130 |
| claim | incorrect | 14 |
| claim | undecided | 233 |
| defect | alreadyFenced | 42 |
| defect | genuine | 145 |
| defect | noDefect | 34 |
| defect | undecided | 421 |
| repair | open | 489 |
| repair | proposed | 22 |
| repair | staged | 39 |
| repair | unnecessary | 82 |
| repair | verified | 10 |
| reason | bullshitBasisUnclear | 3 |
| reason | none | 207 |
| reason | partialMixed | 200 |
| reason | proposalNotClaim | 12 |
| reason | scopeNoteVerdict | 2 |
| reason | unverifiableEvidence | 218 |

Verdict × defect (verdicts unchanged; dimensions independent):

| Verdict | genuine | alreadyFenced | noDefect | undecided |
|---|---|---|---|---|
| LEGITIMATE | 59 | 2 | 0 | 0 |
| PARTIALLY LEGITIMATE | 86 | 9 | 5 | 200 |
| BULLSHIT | 0 | 31 | 17 | 3 |
| UNVERIFIABLE-AS-STATED | 0 | 0 | 0 | 218 |
| PROPOSAL | 0 | 0 | 12 | 0 |

### ReviewReceipt specification (spec only, not compiled in Aleph)

The intended typed form of a row. This is a **specification code block**:
it is not part of Aleph, is not imported by any Aleph module, and proves
nothing about Aleph. It was compiled standalone with Lean 4.35.0, core
only (no imports, no `sorry`/`admit`/axiom), solely to prove the spec is
well-formed; that receipt covers the spec's syntax/types only.

```lean
-- M08 specification only: NOT part of Aleph, not imported anywhere.
-- Compiled standalone, Lean core only, to prove the spec is well-formed.
namespace KimiTriageSpec

inductive Verdict where
  | legitimate | partiallyLegitimate | bullshit
  | unverifiableAsStated | proposal
deriving DecidableEq, Repr

inductive EvidenceStatus where
  | sourceVerified | localCopyVerified | suppliedOnly | unavailable
deriving DecidableEq, Repr

inductive ClaimStatus where
  | correct | incorrect | conditional | undecided
deriving DecidableEq, Repr

inductive DefectStatus where
  | genuine | alreadyFenced | noDefect | undecided
deriving DecidableEq, Repr

inductive RepairStatus where
  | unnecessary | proposed | staged | verified | open
deriving DecidableEq, Repr

/-- One ledger row: the original verdict is retained, never replaced by
    the four independent dimensions. -/
structure ReviewReceipt where
  id       : String
  verdict  : Verdict
  evidence : EvidenceStatus
  claim    : ClaimStatus
  defect   : DefectStatus
  repair   : RepairStatus
deriving DecidableEq, Repr

-- Example: K601-A1 (namespace collision, staged rename, compile-unverified).
def exampleReceipt : ReviewReceipt where
  id := "K601-A1"
  verdict := .legitimate
  evidence := .sourceVerified
  claim := .correct
  defect := .genuine
  repair := .staged

#check exampleReceipt
#guard exampleReceipt.repair = RepairStatus.staged

end KimiTriageSpec
```

### Appendix — per-row dimensions (TSV, 642 rows)

<!-- BEGIN TAXONOMY TSV -->
```tsv
id	evidence	claim	defect	repair	reason
K001	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K002	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K003	localCopyVerified	conditional	undecided	unnecessary	partialMixed
K004	unavailable	undecided	undecided	open	unverifiableEvidence
K005	localCopyVerified	conditional	undecided	proposed	partialMixed
K006	localCopyVerified	correct	genuine	open	none
K007	localCopyVerified	correct	genuine	open	none
K008	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K009	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K010	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K011	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K012	localCopyVerified	correct	genuine	open	none
K013	localCopyVerified	correct	genuine	staged	none
K014	localCopyVerified	correct	genuine	staged	none
K015	localCopyVerified	correct	genuine	staged	none
K016	localCopyVerified	conditional	undecided	staged	partialMixed
K017	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K018	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K019	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K020	localCopyVerified	correct	genuine	staged	none
K021	localCopyVerified	correct	genuine	staged	none
K022	localCopyVerified	correct	genuine	open	none
K023	suppliedOnly	conditional	noDefect	unnecessary	none
K024	localCopyVerified	correct	genuine	unnecessary	none
K025	localCopyVerified	correct	genuine	open	none
K026	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K027	suppliedOnly	conditional	undecided	unnecessary	partialMixed
K028	localCopyVerified	correct	alreadyFenced	unnecessary	none
K029	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K030	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K031	localCopyVerified	correct	genuine	unnecessary	none
K032	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K033	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K034	localCopyVerified	correct	genuine	unnecessary	none
K035	localCopyVerified	correct	alreadyFenced	unnecessary	none
K036	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K037	localCopyVerified	correct	alreadyFenced	unnecessary	none
K038	suppliedOnly	undecided	noDefect	proposed	proposalNotClaim
K039	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K040	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K041	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K042	suppliedOnly	conditional	undecided	proposed	partialMixed
K043	suppliedOnly	conditional	genuine	open	none
K044	suppliedOnly	conditional	genuine	open	none
K045	suppliedOnly	conditional	genuine	open	none
K046	suppliedOnly	conditional	genuine	proposed	none
K047	suppliedOnly	conditional	genuine	open	none
K048	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K049	localCopyVerified	conditional	undecided	open	partialMixed
K050	localCopyVerified	correct	genuine	open	none
K051	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K052	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K053	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K054	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K055	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K056	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K057	localCopyVerified	correct	alreadyFenced	unnecessary	none
K058	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K059	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K060	localCopyVerified	correct	genuine	unnecessary	none
K061	localCopyVerified	correct	alreadyFenced	unnecessary	none
K062	suppliedOnly	incorrect	noDefect	unnecessary	none
K063	suppliedOnly	incorrect	noDefect	unnecessary	none
K064	suppliedOnly	conditional	genuine	open	none
K065	localCopyVerified	correct	alreadyFenced	unnecessary	none
K066	localCopyVerified	correct	genuine	open	none
K067	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K068	localCopyVerified	conditional	undecided	unnecessary	partialMixed
K069	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K070	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K071	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K072	localCopyVerified	correct	genuine	unnecessary	none
K073	localCopyVerified	correct	genuine	unnecessary	none
K074	localCopyVerified	correct	genuine	open	none
K075	localCopyVerified	conditional	undecided	unnecessary	partialMixed
K076	suppliedOnly	undecided	noDefect	proposed	proposalNotClaim
K101-B1	sourceVerified	correct	genuine	staged	none
K101-B2	sourceVerified	correct	genuine	open	none
K101-B3	sourceVerified	correct	genuine	open	none
K101-B4	sourceVerified	correct	genuine	open	none
K101-B5	sourceVerified	correct	genuine	staged	none
K101-B6	sourceVerified	correct	genuine	staged	none
K101-B7	sourceVerified	correct	genuine	staged	none
K101-C1	sourceVerified	conditional	undecided	proposed	partialMixed
K101-C2	sourceVerified	conditional	undecided	open	partialMixed
K101-C3	sourceVerified	conditional	undecided	open	partialMixed
K101-C4	sourceVerified	conditional	undecided	open	partialMixed
K101-C5	unavailable	undecided	undecided	open	unverifiableEvidence
K101-C6	unavailable	undecided	undecided	open	unverifiableEvidence
K101-C7	unavailable	undecided	undecided	open	unverifiableEvidence
K101-C8	unavailable	undecided	undecided	open	unverifiableEvidence
K101-D1	unavailable	undecided	undecided	open	unverifiableEvidence
K101-D2	unavailable	undecided	undecided	open	unverifiableEvidence
K101-D3	unavailable	undecided	undecided	open	unverifiableEvidence
K101-D4	unavailable	undecided	undecided	open	unverifiableEvidence
K101-D5	unavailable	undecided	undecided	open	unverifiableEvidence
K101-D6	unavailable	undecided	undecided	open	unverifiableEvidence
K101-E1	sourceVerified	correct	genuine	staged	none
K101-E2	unavailable	undecided	undecided	open	unverifiableEvidence
K101-E3	unavailable	undecided	undecided	open	unverifiableEvidence
K101-E4	unavailable	undecided	undecided	open	unverifiableEvidence
K101-E5	unavailable	undecided	undecided	open	unverifiableEvidence
K101-E6	unavailable	undecided	undecided	open	unverifiableEvidence
K101-F1	unavailable	undecided	undecided	open	unverifiableEvidence
K101-F2	unavailable	undecided	undecided	open	unverifiableEvidence
K101-F3	unavailable	undecided	undecided	open	unverifiableEvidence
K101-F4	unavailable	undecided	undecided	open	unverifiableEvidence
K101-F6	unavailable	undecided	undecided	open	unverifiableEvidence
K101-F5	sourceVerified	conditional	undecided	staged	partialMixed
K101-F7	sourceVerified	correct	alreadyFenced	unnecessary	scopeNoteVerdict
K101-G1	unavailable	undecided	undecided	open	unverifiableEvidence
K101-G2	unavailable	undecided	undecided	open	unverifiableEvidence
K101-G3	unavailable	undecided	undecided	open	unverifiableEvidence
K101-G4	unavailable	undecided	undecided	open	unverifiableEvidence
K101-G5	sourceVerified	correct	genuine	open	none
K101-S1	sourceVerified	correct	genuine	open	none
K101-S2	unavailable	undecided	undecided	open	unverifiableEvidence
K101-S3	unavailable	undecided	undecided	open	unverifiableEvidence
K101-S4	unavailable	undecided	undecided	open	unverifiableEvidence
K101-S5	unavailable	undecided	undecided	open	unverifiableEvidence
K101-S6	sourceVerified	correct	genuine	open	none
K101-S7	unavailable	undecided	undecided	open	unverifiableEvidence
K101-PROP	suppliedOnly	undecided	noDefect	proposed	proposalNotClaim
K151-A1	unavailable	undecided	undecided	open	unverifiableEvidence
K151-A2	unavailable	undecided	undecided	open	unverifiableEvidence
K151-F1	unavailable	undecided	undecided	open	unverifiableEvidence
K151-F2	unavailable	undecided	undecided	open	unverifiableEvidence
K151-F3	unavailable	undecided	undecided	open	unverifiableEvidence
K151-F4	unavailable	undecided	undecided	open	unverifiableEvidence
K151-G1	unavailable	undecided	undecided	open	unverifiableEvidence
K151-G2	unavailable	undecided	undecided	open	unverifiableEvidence
K151-G3	unavailable	undecided	undecided	open	unverifiableEvidence
K151-G4	unavailable	undecided	undecided	open	unverifiableEvidence
K151-G5	unavailable	undecided	undecided	open	unverifiableEvidence
K151-G6	unavailable	undecided	undecided	open	unverifiableEvidence
K151-H1	unavailable	undecided	undecided	open	unverifiableEvidence
K151-H2	unavailable	undecided	undecided	open	unverifiableEvidence
K151-H3	unavailable	undecided	undecided	open	unverifiableEvidence
K151-H4	unavailable	undecided	undecided	open	unverifiableEvidence
K151-H5	unavailable	undecided	undecided	open	unverifiableEvidence
K151-H6	unavailable	undecided	undecided	open	unverifiableEvidence
K151-I1	unavailable	undecided	undecided	open	unverifiableEvidence
K151-I2	unavailable	undecided	undecided	open	unverifiableEvidence
K151-I3	unavailable	undecided	undecided	open	unverifiableEvidence
K151-I4	unavailable	undecided	undecided	open	unverifiableEvidence
K151-I6	unavailable	undecided	undecided	open	unverifiableEvidence
K151-I5	sourceVerified	correct	genuine	open	none
K151-S1	unavailable	undecided	undecided	open	unverifiableEvidence
K151-S2	unavailable	undecided	undecided	open	unverifiableEvidence
K151-S3	unavailable	undecided	undecided	open	unverifiableEvidence
K151-S4	unavailable	undecided	undecided	open	unverifiableEvidence
K151-S5	unavailable	undecided	undecided	open	unverifiableEvidence
K151-S6	unavailable	undecided	undecided	open	unverifiableEvidence
K151-PROP	suppliedOnly	undecided	noDefect	proposed	proposalNotClaim
K201-A1	unavailable	undecided	undecided	open	unverifiableEvidence
K201-A2	unavailable	undecided	undecided	open	unverifiableEvidence
K201-A3	suppliedOnly	conditional	noDefect	unnecessary	none
K201-C1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K201-C2	suppliedOnly	conditional	genuine	open	none
K201-D1	sourceVerified	correct	genuine	open	none
K201-D2	suppliedOnly	correct	genuine	staged	none
K201-E1	suppliedOnly	conditional	undecided	open	partialMixed
K201-E2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K201-F1	suppliedOnly	conditional	genuine	open	none
K201-F2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K201-G1	suppliedOnly	conditional	undecided	open	partialMixed
K201-H1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K201-H2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K201-H3	suppliedOnly	conditional	genuine	open	none
K201-I1	suppliedOnly	conditional	undecided	open	partialMixed
K201-I2	suppliedOnly	conditional	noDefect	unnecessary	none
K201-I3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K201-I4	suppliedOnly	conditional	undecided	open	partialMixed
K201-J1	suppliedOnly	conditional	genuine	proposed	none
K201-J2	suppliedOnly	conditional	genuine	open	none
K201-J3	suppliedOnly	conditional	genuine	open	none
K201-J4	suppliedOnly	conditional	genuine	open	none
K201-J5	suppliedOnly	conditional	genuine	open	none
K201-S1	suppliedOnly	conditional	undecided	open	partialMixed
K201-S2	suppliedOnly	conditional	undecided	open	partialMixed
K201-S3	suppliedOnly	conditional	undecided	open	partialMixed
K201-S4	suppliedOnly	conditional	undecided	open	partialMixed
K201-S5	suppliedOnly	conditional	undecided	open	partialMixed
K201-S6	sourceVerified	correct	alreadyFenced	unnecessary	scopeNoteVerdict
K201-S7	suppliedOnly	conditional	undecided	open	partialMixed
K201-S8	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K201-S9	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K201-S10	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K201-S11	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K201-PROPOSAL	suppliedOnly	conditional	genuine	staged	none
K251-A1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-A2	unavailable	undecided	undecided	open	unverifiableEvidence
K251-A3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-A4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-A5	suppliedOnly	conditional	undecided	proposed	partialMixed
K251-B1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-B2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-B3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-B4	suppliedOnly	conditional	undecided	open	partialMixed
K251-B5	suppliedOnly	conditional	undecided	open	partialMixed
K251-C1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-C2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-D1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-D2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-D3	suppliedOnly	conditional	undecided	open	partialMixed
K251-D4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-D5	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-D6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-F1	suppliedOnly	conditional	undecided	open	partialMixed
K251-F2	suppliedOnly	conditional	undecided	open	partialMixed
K251-G1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-G2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-G3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-G4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-G5	suppliedOnly	conditional	undecided	open	partialMixed
K251-H1	suppliedOnly	conditional	genuine	open	none
K251-H2	suppliedOnly	conditional	undecided	open	partialMixed
K251-H3	suppliedOnly	conditional	undecided	open	partialMixed
K251-H4	suppliedOnly	conditional	undecided	open	partialMixed
K251-I1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-I2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-I3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-I4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-I5	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-J1	suppliedOnly	conditional	undecided	open	partialMixed
K251-J2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-J3	suppliedOnly	conditional	undecided	open	partialMixed
K251-T1	suppliedOnly	conditional	undecided	open	partialMixed
K251-T2	suppliedOnly	conditional	undecided	open	partialMixed
K251-T3	suppliedOnly	conditional	undecided	open	partialMixed
K251-T4	suppliedOnly	conditional	undecided	open	partialMixed
K251-T5	suppliedOnly	conditional	undecided	open	partialMixed
K251-T6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-T7	suppliedOnly	conditional	undecided	proposed	partialMixed
K251-T8	suppliedOnly	conditional	undecided	open	partialMixed
K251-T9	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K251-PROPOSAL	suppliedOnly	conditional	genuine	staged	none
K301-A1	sourceVerified	incorrect	noDefect	unnecessary	none
K301-A2	unavailable	undecided	undecided	open	unverifiableEvidence
K301-A3	unavailable	undecided	undecided	open	unverifiableEvidence
K301-A4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K301-A5	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K301-A6	suppliedOnly	correct	alreadyFenced	unnecessary	none
K301-A7	suppliedOnly	conditional	genuine	unnecessary	none
K301-B1	suppliedOnly	conditional	genuine	open	none
K301-B2	suppliedOnly	conditional	genuine	open	none
K301-C1	suppliedOnly	conditional	undecided	open	partialMixed
K301-C2	suppliedOnly	conditional	undecided	open	partialMixed
K301-D1	suppliedOnly	conditional	undecided	open	partialMixed
K301-D2	suppliedOnly	conditional	undecided	open	partialMixed
K301-E1	suppliedOnly	conditional	genuine	open	none
K301-E2	suppliedOnly	conditional	undecided	open	partialMixed
K301-F1	sourceVerified	correct	alreadyFenced	unnecessary	none
K301-F2	sourceVerified	conditional	undecided	open	partialMixed
K301-F3	sourceVerified	conditional	undecided	open	partialMixed
K301-F4	sourceVerified	conditional	undecided	unnecessary	partialMixed
K301-F5	suppliedOnly	conditional	undecided	open	partialMixed
K301-F6	suppliedOnly	conditional	undecided	open	partialMixed
K301-F7	suppliedOnly	conditional	undecided	open	partialMixed
K301-G1	suppliedOnly	conditional	undecided	open	partialMixed
K301-G2	suppliedOnly	conditional	undecided	open	partialMixed
K301-G3	suppliedOnly	conditional	undecided	open	partialMixed
K301-G4	suppliedOnly	conditional	undecided	open	partialMixed
K301-G5	suppliedOnly	incorrect	noDefect	unnecessary	none
K301-H1	suppliedOnly	conditional	undecided	open	partialMixed
K301-H2	sourceVerified	correct	alreadyFenced	unnecessary	none
K301-H3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K301-H4	suppliedOnly	conditional	undecided	open	partialMixed
K301-H5	suppliedOnly	conditional	genuine	open	none
K301-I1	suppliedOnly	conditional	undecided	open	partialMixed
K301-I2	suppliedOnly	conditional	undecided	open	partialMixed
K301-I3	sourceVerified	correct	genuine	staged	none
K301-J1	suppliedOnly	conditional	undecided	unnecessary	partialMixed
K301-J2	unavailable	undecided	undecided	open	unverifiableEvidence
K301-J3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K301-J4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K301-J5	unavailable	undecided	undecided	open	unverifiableEvidence
K301-J6	suppliedOnly	conditional	undecided	open	partialMixed
K301-S1	suppliedOnly	incorrect	noDefect	unnecessary	none
K301-S2	suppliedOnly	conditional	undecided	open	partialMixed
K301-S3	suppliedOnly	conditional	undecided	open	partialMixed
K301-S4	suppliedOnly	conditional	undecided	open	partialMixed
K301-S5	sourceVerified	conditional	undecided	open	partialMixed
K301-S6	unavailable	undecided	undecided	open	unverifiableEvidence
K301-S7	suppliedOnly	conditional	undecided	open	partialMixed
K301-S8	suppliedOnly	conditional	undecided	open	partialMixed
K301-S9	suppliedOnly	correct	alreadyFenced	unnecessary	none
K301-S10	suppliedOnly	conditional	undecided	open	partialMixed
K301-S11	suppliedOnly	incorrect	noDefect	unnecessary	none
K301-S12	suppliedOnly	conditional	undecided	open	partialMixed
K301-PROPOSAL	suppliedOnly	conditional	undecided	proposed	partialMixed
K351-A1	suppliedOnly	conditional	genuine	open	none
K351-A2	suppliedOnly	conditional	undecided	open	partialMixed
K351-A3	suppliedOnly	conditional	undecided	open	partialMixed
K351-A4	suppliedOnly	conditional	undecided	open	partialMixed
K351-A5	suppliedOnly	conditional	undecided	open	partialMixed
K351-A6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K351-A7	suppliedOnly	conditional	undecided	open	partialMixed
K351-A8	suppliedOnly	conditional	undecided	open	partialMixed
K351-A9	suppliedOnly	conditional	genuine	open	none
K351-A10	suppliedOnly	conditional	undecided	open	partialMixed
K351-B1	suppliedOnly	conditional	undecided	open	partialMixed
K351-B2	suppliedOnly	conditional	undecided	open	partialMixed
K351-B3	suppliedOnly	conditional	undecided	open	partialMixed
K351-C1	suppliedOnly	conditional	genuine	open	none
K351-C2	suppliedOnly	conditional	genuine	staged	none
K351-C3	suppliedOnly	conditional	undecided	open	partialMixed
K351-C4	suppliedOnly	conditional	undecided	open	partialMixed
K351-C5	suppliedOnly	conditional	undecided	open	partialMixed
K351-C6	suppliedOnly	conditional	undecided	open	partialMixed
K351-D1	suppliedOnly	conditional	undecided	open	partialMixed
K351-D2	suppliedOnly	conditional	undecided	open	partialMixed
K351-D3	suppliedOnly	conditional	undecided	open	partialMixed
K351-D4	suppliedOnly	conditional	genuine	open	none
K351-D5	suppliedOnly	conditional	undecided	open	partialMixed
K351-D6	suppliedOnly	conditional	undecided	open	partialMixed
K351-D7	suppliedOnly	conditional	undecided	open	partialMixed
K351-D8	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K351-D9	suppliedOnly	incorrect	noDefect	unnecessary	none
K351-E1	suppliedOnly	conditional	genuine	open	none
K351-E2	suppliedOnly	conditional	undecided	open	partialMixed
K351-E3	suppliedOnly	conditional	genuine	open	none
K351-E4	suppliedOnly	conditional	genuine	unnecessary	none
K351-E5	suppliedOnly	conditional	genuine	open	none
K351-E6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K351-E7	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K351-F1	suppliedOnly	conditional	undecided	open	partialMixed
K351-F2	suppliedOnly	conditional	undecided	open	partialMixed
K351-F3	suppliedOnly	conditional	undecided	open	partialMixed
K351-F4	suppliedOnly	conditional	undecided	open	partialMixed
K351-G1	suppliedOnly	conditional	undecided	open	partialMixed
K351-G2	suppliedOnly	conditional	undecided	open	partialMixed
K351-G3	unavailable	undecided	undecided	open	unverifiableEvidence
K351-G4	suppliedOnly	conditional	genuine	open	none
K351-G5	suppliedOnly	conditional	undecided	open	partialMixed
K351-G6	suppliedOnly	conditional	undecided	open	partialMixed
K351-G7	suppliedOnly	conditional	undecided	open	partialMixed
K351-G8	suppliedOnly	conditional	genuine	staged	none
K351-H1	suppliedOnly	conditional	undecided	open	partialMixed
K351-H2	suppliedOnly	conditional	undecided	open	partialMixed
K351-H3	suppliedOnly	conditional	undecided	open	partialMixed
K351-H4	suppliedOnly	conditional	undecided	open	partialMixed
K351-I1	suppliedOnly	conditional	undecided	open	partialMixed
K351-I2	suppliedOnly	conditional	genuine	open	none
K351-I3	suppliedOnly	conditional	undecided	open	partialMixed
K351-I4	suppliedOnly	conditional	undecided	open	partialMixed
K351-I5	suppliedOnly	conditional	undecided	open	partialMixed
K351-I6	suppliedOnly	conditional	undecided	open	partialMixed
K351-I7	suppliedOnly	incorrect	noDefect	unnecessary	none
K351-I8	suppliedOnly	conditional	undecided	open	partialMixed
K351-I9	suppliedOnly	conditional	undecided	open	partialMixed
K351-I10	suppliedOnly	conditional	undecided	proposed	partialMixed
K351-J1	unavailable	undecided	undecided	open	unverifiableEvidence
K351-J2	suppliedOnly	conditional	undecided	open	partialMixed
K351-J3	suppliedOnly	conditional	undecided	open	partialMixed
K351-J4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K351-S1	suppliedOnly	incorrect	noDefect	unnecessary	none
K351-S2	suppliedOnly	conditional	undecided	open	partialMixed
K351-S3	suppliedOnly	correct	alreadyFenced	unnecessary	none
K351-S4	suppliedOnly	incorrect	noDefect	unnecessary	none
K351-S5	suppliedOnly	conditional	undecided	open	partialMixed
K351-S6	suppliedOnly	conditional	undecided	open	partialMixed
K351-S7	suppliedOnly	incorrect	noDefect	unnecessary	none
K351-S8	suppliedOnly	conditional	undecided	open	partialMixed
K351-S9	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K351-S10	suppliedOnly	incorrect	noDefect	unnecessary	none
K351-S11	suppliedOnly	conditional	undecided	open	partialMixed
K351-S12	suppliedOnly	conditional	undecided	open	partialMixed
K351-PROPOSAL	suppliedOnly	conditional	undecided	proposed	partialMixed
K401-A1	unavailable	undecided	undecided	open	unverifiableEvidence
K401-A2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-A3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-A4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-A5	suppliedOnly	conditional	genuine	unnecessary	none
K401-B1	sourceVerified	conditional	undecided	staged	partialMixed
K401-B2	sourceVerified	correct	genuine	staged	none
K401-B3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-B4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-B5	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-B6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-B7	suppliedOnly	conditional	noDefect	unnecessary	none
K401-C1	sourceVerified	conditional	undecided	staged	partialMixed
K401-C2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-C3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-C4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-C5	suppliedOnly	conditional	undecided	open	partialMixed
K401-C6	suppliedOnly	conditional	undecided	open	partialMixed
K401-C7	suppliedOnly	conditional	undecided	open	partialMixed
K401-C8	suppliedOnly	conditional	undecided	open	partialMixed
K401-C9	sourceVerified	correct	genuine	verified	none
K401-C10	suppliedOnly	conditional	noDefect	unnecessary	none
K401-D1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-D2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-D3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-D4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-D5	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-D6	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-E1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-E2	suppliedOnly	conditional	undecided	open	partialMixed
K401-E3	sourceVerified	correct	genuine	verified	none
K401-E4	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-E5	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-F1	suppliedOnly	conditional	genuine	open	none
K401-F2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-F3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-F4	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-F5	unavailable	undecided	undecided	open	unverifiableEvidence
K401-F6	suppliedOnly	conditional	undecided	open	partialMixed
K401-G1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-G2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-G3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-G4	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-H1	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-H2	suppliedOnly	conditional	undecided	open	partialMixed
K401-H3	suppliedOnly	conditional	undecided	open	partialMixed
K401-H4	suppliedOnly	undecided	undecided	unnecessary	bullshitBasisUnclear
K401-H5	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-H6	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-I1	suppliedOnly	conditional	undecided	open	partialMixed
K401-I2	sourceVerified	correct	genuine	open	none
K401-I3	sourceVerified	conditional	undecided	open	partialMixed
K401-I4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-I5	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-I6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-I7	unavailable	undecided	undecided	open	unverifiableEvidence
K401-I8	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-S1	sourceVerified	correct	alreadyFenced	unnecessary	none
K401-S2	sourceVerified	incorrect	noDefect	unnecessary	none
K401-S3	sourceVerified	conditional	undecided	open	partialMixed
K401-S4	suppliedOnly	conditional	noDefect	unnecessary	none
K401-S5	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-S6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K401-S7	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-S8	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-S9	suppliedOnly	conditional	undecided	open	partialMixed
K401-S10	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K401-S11	suppliedOnly	undecided	undecided	unnecessary	bullshitBasisUnclear
K401-S12	suppliedOnly	undecided	undecided	unnecessary	bullshitBasisUnclear
K401-P1	suppliedOnly	conditional	undecided	open	partialMixed
K401-P2	suppliedOnly	conditional	undecided	open	partialMixed
K401-P3	suppliedOnly	conditional	undecided	open	partialMixed
K451-A1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-A2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-A3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-A4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-A5	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-A6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-A7	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-A8	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-A9	suppliedOnly	conditional	undecided	open	partialMixed
K451-B1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B2a	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B2b	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B2c	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B2d	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B2e	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B2f	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B2g	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B2h	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-B5	suppliedOnly	conditional	genuine	open	none
K451-C1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-C2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-C3	suppliedOnly	conditional	genuine	open	none
K451-C4	suppliedOnly	conditional	genuine	open	none
K451-C5	suppliedOnly	conditional	genuine	open	none
K451-C6	suppliedOnly	conditional	genuine	open	none
K451-C7	suppliedOnly	conditional	undecided	open	partialMixed
K451-C8	suppliedOnly	conditional	noDefect	unnecessary	none
K451-D1	suppliedOnly	conditional	undecided	open	partialMixed
K451-D2	suppliedOnly	conditional	undecided	open	partialMixed
K451-D3	suppliedOnly	conditional	undecided	open	partialMixed
K451-D4	suppliedOnly	conditional	undecided	open	partialMixed
K451-D5	suppliedOnly	conditional	undecided	open	partialMixed
K451-D6	suppliedOnly	conditional	undecided	open	partialMixed
K451-D7	suppliedOnly	conditional	undecided	open	partialMixed
K451-D8	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-D9	suppliedOnly	conditional	undecided	open	partialMixed
K451-D10	suppliedOnly	conditional	undecided	open	partialMixed
K451-D11	suppliedOnly	conditional	undecided	open	partialMixed
K451-D12	suppliedOnly	conditional	undecided	open	partialMixed
K451-E1	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-E2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-E3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-E4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-E5	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-E6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-E7	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-E8	suppliedOnly	conditional	undecided	open	partialMixed
K451-F1	suppliedOnly	conditional	undecided	open	partialMixed
K451-F2	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-F3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-G1	suppliedOnly	conditional	undecided	open	partialMixed
K451-G2	suppliedOnly	conditional	undecided	open	partialMixed
K451-G3	suppliedOnly	conditional	undecided	open	partialMixed
K451-G4	suppliedOnly	conditional	undecided	open	partialMixed
K451-G5	suppliedOnly	conditional	undecided	open	partialMixed
K451-G6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-H1	suppliedOnly	conditional	undecided	open	partialMixed
K451-H2	suppliedOnly	conditional	undecided	open	partialMixed
K451-H3	suppliedOnly	conditional	undecided	open	partialMixed
K451-H4	suppliedOnly	conditional	undecided	open	partialMixed
K451-H5	suppliedOnly	conditional	undecided	open	partialMixed
K451-H6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-I1	suppliedOnly	conditional	noDefect	unnecessary	none
K451-I2	suppliedOnly	conditional	undecided	open	partialMixed
K451-I3	suppliedOnly	conditional	genuine	open	none
K451-J1	suppliedOnly	conditional	undecided	open	partialMixed
K451-J2	unavailable	undecided	undecided	open	unverifiableEvidence
K451-J3	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-J4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-J5	suppliedOnly	conditional	undecided	open	partialMixed
K451-S1	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K451-S2	suppliedOnly	conditional	undecided	open	partialMixed
K451-S3	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K451-S4	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-S5	suppliedOnly	conditional	alreadyFenced	unnecessary	none
K451-S6	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-S7	suppliedOnly	undecided	undecided	open	unverifiableEvidence
K451-P1	suppliedOnly	conditional	undecided	open	partialMixed
K451-P2	suppliedOnly	conditional	undecided	open	partialMixed
K451-P3	suppliedOnly	conditional	undecided	open	partialMixed
K501-A1	sourceVerified	correct	genuine	open	none
K501-A2	sourceVerified	correct	genuine	open	none
K501-B1	sourceVerified	correct	genuine	verified	none
K501-B2	sourceVerified	correct	genuine	open	none
K501-B3	sourceVerified	correct	genuine	open	none
K501-B4	sourceVerified	incorrect	noDefect	unnecessary	none
K501-C1	sourceVerified	correct	genuine	verified	none
K501-C2	sourceVerified	correct	genuine	staged	none
K501-C3	sourceVerified	conditional	undecided	open	partialMixed
K501-D1	sourceVerified	conditional	undecided	open	partialMixed
K501-D2	sourceVerified	conditional	undecided	open	partialMixed
K501-D3	sourceVerified	conditional	undecided	open	partialMixed
K501-D4	sourceVerified	correct	genuine	open	none
K501-D5	sourceVerified	conditional	undecided	open	partialMixed
K501-E1	sourceVerified	correct	genuine	staged	none
K501-F1	sourceVerified	correct	alreadyFenced	unnecessary	none
K501-H1	sourceVerified	correct	genuine	open	none
K501-H2	sourceVerified	correct	genuine	open	none
K501-H3	sourceVerified	conditional	undecided	open	partialMixed
K501-H4	sourceVerified	correct	alreadyFenced	unnecessary	none
K501-H5	sourceVerified	correct	alreadyFenced	unnecessary	none
K501-H6	sourceVerified	conditional	undecided	open	partialMixed
K501-I1	sourceVerified	correct	genuine	open	none
K501-I2	sourceVerified	correct	genuine	open	none
K501-I3	sourceVerified	correct	genuine	open	none
K501-I4	sourceVerified	correct	genuine	open	none
K551-A1	sourceVerified	conditional	undecided	open	partialMixed
K551-A2	sourceVerified	correct	genuine	open	none
K551-D1	sourceVerified	conditional	undecided	staged	partialMixed
K551-D2	sourceVerified	conditional	undecided	open	partialMixed
K551-D3	sourceVerified	correct	alreadyFenced	unnecessary	none
K551-E1	sourceVerified	correct	genuine	staged	none
K551-E2	sourceVerified	correct	genuine	open	none
K551-F1	sourceVerified	conditional	undecided	open	partialMixed
K551-F2	sourceVerified	correct	genuine	open	none
K551-F3	sourceVerified	correct	genuine	open	none
K551-F4	sourceVerified	conditional	undecided	open	partialMixed
K551-F5	sourceVerified	correct	genuine	open	none
K551-F6	sourceVerified	correct	genuine	open	none
K551-F7	sourceVerified	correct	genuine	open	none
K551-F8	sourceVerified	correct	genuine	open	none
K551-G1	sourceVerified	conditional	undecided	staged	partialMixed
K551-H1	sourceVerified	correct	genuine	open	none
K551-H2	sourceVerified	correct	genuine	open	none
K551-H3	sourceVerified	conditional	undecided	open	partialMixed
K551-H4	sourceVerified	correct	genuine	open	none
K551-I1	sourceVerified	correct	genuine	staged	none
K551-I2	sourceVerified	correct	alreadyFenced	unnecessary	none
K551-I3	sourceVerified	conditional	undecided	open	partialMixed
K551-I4	sourceVerified	correct	alreadyFenced	unnecessary	none
K551-I5	sourceVerified	conditional	undecided	open	partialMixed
K551-I6	sourceVerified	correct	genuine	staged	none
K601-A1	sourceVerified	correct	genuine	staged	none
K601-B1	sourceVerified	correct	genuine	staged	none
K601-B2	sourceVerified	correct	genuine	staged	none
K601-B3	sourceVerified	conditional	undecided	open	partialMixed
K601-B4	sourceVerified	correct	alreadyFenced	unnecessary	none
K601-B5	sourceVerified	correct	genuine	open	none
K601-B6	sourceVerified	correct	genuine	staged	none
K601-B7	sourceVerified	correct	genuine	open	none
K601-B8	sourceVerified	correct	genuine	verified	none
K601-B9	sourceVerified	correct	genuine	verified	none
K601-F1	sourceVerified	correct	genuine	verified	none
K601-F2	sourceVerified	correct	genuine	open	none
K601-F3	sourceVerified	correct	genuine	open	none
K601-F4	sourceVerified	correct	genuine	open	none
K601-G1	sourceVerified	correct	genuine	open	none
K601-G2	sourceVerified	correct	genuine	open	none
K601-G3	sourceVerified	correct	genuine	open	none
K601-G4	sourceVerified	correct	genuine	open	none
K601-H1	sourceVerified	correct	genuine	verified	none
K601-H2	sourceVerified	correct	genuine	staged	none
K601-I1	sourceVerified	correct	genuine	verified	none
K601-I2	sourceVerified	correct	genuine	open	none
K601-I3	sourceVerified	correct	genuine	open	none
K601-I4	sourceVerified	correct	genuine	verified	none
K601-I5	sourceVerified	conditional	undecided	open	partialMixed
K601-I6	sourceVerified	conditional	undecided	open	partialMixed
K601-I7	sourceVerified	correct	genuine	staged	none
K601-J1	sourceVerified	conditional	undecided	open	partialMixed
K601-J2	sourceVerified	correct	genuine	open	none
K501-S1	sourceVerified	conditional	undecided	open	partialMixed
K501-S2	unavailable	undecided	undecided	open	unverifiableEvidence
K501-S3	sourceVerified	correct	genuine	open	none
K501-S4	sourceVerified	correct	genuine	open	none
K501-S5	sourceVerified	correct	genuine	staged	none
K501-S6	sourceVerified	correct	alreadyFenced	unnecessary	none
K501-S7	sourceVerified	correct	genuine	staged	none
K501-S8	sourceVerified	correct	alreadyFenced	unnecessary	none
K501-S9	sourceVerified	correct	alreadyFenced	unnecessary	none
K501-S10	sourceVerified	correct	genuine	open	none
K501-S11	sourceVerified	correct	alreadyFenced	unnecessary	none
K551-S1	sourceVerified	conditional	undecided	open	partialMixed
K551-S2	unavailable	undecided	undecided	open	unverifiableEvidence
K551-S3	sourceVerified	conditional	undecided	open	partialMixed
K551-S4	sourceVerified	conditional	undecided	open	partialMixed
K551-S5	sourceVerified	correct	genuine	staged	none
K551-S6	sourceVerified	conditional	undecided	open	partialMixed
K551-S7a	sourceVerified	correct	genuine	staged	none
K551-S7b	sourceVerified	conditional	undecided	open	partialMixed
K551-S8	sourceVerified	correct	alreadyFenced	unnecessary	none
K601-S1	sourceVerified	conditional	undecided	open	partialMixed
K601-S2	unavailable	undecided	undecided	open	unverifiableEvidence
K601-S3	sourceVerified	correct	genuine	staged	none
K601-S4	sourceVerified	correct	genuine	open	none
K601-S5	sourceVerified	correct	genuine	open	none
K601-S6	unavailable	undecided	undecided	open	unverifiableEvidence
K601-S7	sourceVerified	correct	genuine	open	none
K601-S8	sourceVerified	correct	genuine	open	none
K601-S9	sourceVerified	conditional	undecided	open	partialMixed
K601-S10	sourceVerified	correct	alreadyFenced	unnecessary	none
K501-P1	sourceVerified	undecided	noDefect	proposed	proposalNotClaim
K501-P2	sourceVerified	undecided	noDefect	proposed	proposalNotClaim
K551-P1	sourceVerified	undecided	noDefect	proposed	proposalNotClaim
K551-P2	sourceVerified	undecided	noDefect	proposed	proposalNotClaim
K551-P3	sourceVerified	undecided	noDefect	proposed	proposalNotClaim
K601-P1	sourceVerified	undecided	noDefect	proposed	proposalNotClaim
K601-P2	sourceVerified	undecided	noDefect	proposed	proposalNotClaim
K601-P3	sourceVerified	undecided	noDefect	proposed	proposalNotClaim
```
<!-- END TAXONOMY TSV -->

## M09 — Detector-category handoff to Aleph IR/NF

The categories below are **audit signals requiring classification, not
automatic defects**. Each names a shape that *can* be an overclaim and
*can* be legitimate: a projection theorem can be a legitimate interface
lemma, a declared census can be an honest fixture, an alias can be the
correct compatibility surface. A detector hit therefore owes a
classification (in M08 terms: claim/defect/repair status with evidence),
never a verdict by shape alone. Instances are mapped only where this
ledger's rows support them, with their evidence status; conditional († /
supplied-only) instances are candidates for fetch-repair first, not
findings.

**Handoff**: implementation belongs to the Aleph IR/NF detector work
(PR #1273). Nothing here is implemented in this PR, and `fm/aleph_ir/` is
untouched by it. The detector question in each row is the handoff spec:
what the IR/NF detector must decide, with what evidence, before the signal
may be reported as a defect.

| Category | Audit signal | Why it is not automatically a defect | Ledger instances (evidence) | Detector question for IR/NF |
|---|---|---|---|---|
| HYPOTHESIS_PROJECTION | Theorem conclusion is a projection of a hypothesis (e.g. `h.1`, supplied step bound) | Legitimate interface lemma when the hypothesis is the priced interface and the name/doc says so | K601-F1 `no_authority_without_descent` is `h.1` (sourceVerified, LEGITIMATE, staged fence); K601-B4 `closure_round_bound_allPairs` projects supplied `hstep`, docstring explicitly conditional (sourceVerified, PARTIALLY) | Is the projected hypothesis named/priced at the interface, and does the theorem name claim more than the projection? |
| RECORD_PROJECTION | Conclusion reads a field of a supplied record/structure | Record accessors are normal API; defect only when presented as derivation | K601-F2 `authority_descent` is a structure field, supplied not derived; K601-F3 field projections; K601-I4 proof is `c.h_valid` (all sourceVerified, LEGITIMATE) | Is the field's provenance (supplied vs derived) tracked in the IR, and is any consumer citing it as derived? |
| DECLARED_CENSUS | Counts/tables are declared literals or `#guard`s wearing census names | Honest fixture when labelled declared; defect when presented as computed enumeration | K601-B6 `totalDeclaredCandidates = 111` tautological, duplicated minima; K601-B7 declared `BaselineTreeSummary` fields; K601-B9 144/64 declared Bool tables; K601-I7 census counts are `#guard`s; K020 `matrixCells` metadata with only length checks (source/localVerified, LEGITIMATE) | Can the detector distinguish declared literals from computed enumerations in the IR, and flag only unlabelled presentation as computed? |
| REFLEXIVE_CERTIFICATE | Certificate/authority/audit status asserted by comment, string, or command presence | Declared status is legitimate bookkeeping when never cited as checked | K101-F7 `AuthorityEffect: None` is comment text (sourceVerified, LEGITIMATE scope note); K501-A2 `#print axioms` commands are requests, not output; K601-I4 `oracleVerified` conclusion from supplied field | Does any consumer treat the declaration as verification? Detector must track citation-as-proof, not mere presence |
| UNUSED_PREMISE | Hypothesis/argument unused in proof (incl. underscore-named) | Disclosed unused premises can be interface stability; defect when the name claims the premise matters | K601-I1 unused `t`, `h_num_pos`, `base_mass` (linter-confirmed, LEGITIMATE); K501-H4 `_hdistinct` unused and underscore-disclosed (PARTIALLY); K351-C3 unused `_hcop` (suppliedOnly — candidate only) | Is the premise disclosed as unused, and does the statement/name imply dependence on it? |
| SEMANTIC_ALIAS | Two names, one definition (abbrev/defeq alias, exact-name alias) | Aliases are the correct compatibility/crosswalk surface when ownership is singular | K006 `PrimitiveDifference.Irrefl` is an abbrev alias, not a copy; K050 `FibreConstant` defeq alias (localCopyVerified, PARTIALLY); staged exact-name aliases e.g. K401-C9 (sourceVerified) | Does the alias have one canonical owner in the IR, or two definitions that can drift? |
| NAMESPACE_COLLISION | Same namespace + declaration names in two modules, carriers differing | Shared namespace is fine until names collide; collision is a build/co-import fact, not a style point | K601-A1 `.187`/`.188` both `WitnessedDifference.WdpBatch8`, 25 shared names, Int vs Rat carriers; staged rename to `WdpBatch8Rat`, compile-unverified (sourceVerified, LEGITIMATE) | Can the detector report name-level collisions across modules before co-import, with carrier types? |
| SELF_COMPARISON | A check compares a quantity to itself / both sides from one source, so mismatch is impossible | Self-consistency checks are legitimate controls when labelled as such | K551-E1 both unary counters derived from the same `u`, mismatch field literally unchanged, header agreement not computed (sourceVerified, LEGITIMATE, staged independent census, values pending M03) | Are the two sides independently derived in the IR dataflow, or does one side's provenance contain the other? |
| SCOPE_MISMATCH | Name/doc/headline scope stronger than the statement (incl. this ledger's own M04 overclaim) | Broad names with explicit fences are a documentation debt, not a false theorem | K501-E1/K551-I1 Heyting table values without laws (staged laws; Kripke semantics interpretive); K501-B1 `rank_is_minimum` without rank/minimum-family content; K401-C1 univalence name, header already fences; M04 governing-fence overclaim, corrected above | Does name/doc scope exceed statement scope, and is there an explicit fence at the same site? |
| UNVERIFIED_DESCENT | Descent/authority/quotient step supplied as field or hypothesis, construction owed | Priced descent hypotheses are legitimate Terms; defect only when authority is claimed without the construction | K601-F1/F2 authority descent supplied, not constructed (sourceVerified, LEGITIMATE; obligation O6); K601-P3 proposal to make evidence-producing assumptions explicit (PROPOSAL) | Is descent evidence constructed, priced as a hypothesis, or silently assumed — and which consumers rely on it? |

## Follow-up obligations (recorded, not implemented in this PR)

- **Co-import regression CI gate.** `fm/lean/verification/WdpBatch8CoImportCheck.lean`
  is compiled locally (M02) but not wired into an automated verification
  target. Follow-up: CI should compile changed Aleph modules, their
  required dependencies, and affected regression checks, including modules
  absent from `Aleph.lean` (only 5/26 modified modules are in its import
  surface). Local compilation is evidence for this bounded repair, not
  protection against future regressions.
- **421 undecided defect rows — separate research effort.** The residue is
  three distinct problems requiring different mechanisms, not one queue:
  unverifiable evidence 218 (fetch-repair), mixed or insufficient
  adjudication 200 (`partialMixed`; note-splitting/re-adjudication), unclear
  rejection basis 3 (`bullshitBasisUnclear`). The principal remaining
  obligation is evidence acquisition and adjudication, not indiscriminate
  theorem repair. Do not expand this PR to resolve them.
- **IR/NF architecture note.** The review system should maintain four
  independent structures, R = E × C × D × F (evidence status × claim
  correctness × defect classification × repair status, per M08), with any
  compilation receipt kept separate from repair status: a theorem can
  compile while still failing its intended semantic claim. No single
  quality score per declaration. Handoff to the Aleph IR/NF detector work
  (PR #1273); nothing implemented here.
