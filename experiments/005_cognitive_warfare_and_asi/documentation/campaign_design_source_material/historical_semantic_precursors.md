# Historical Semantic Precursors

**AuthorityEffect:** None.

This note distills the salvageable conceptual and structural ideas (roughly the durable ~10%) from three archived historical drafts in this directory:

- `semantic_field_equations.md`
- `semantic_primacy.md`
- `semantic_reality_engineering.md`

Unsupported metaphysics, speculative physics, consciousness claims, "Carroll weapon" and possession rhetoric, and unjustified pseudo-equations have been discarded. The three original files are archived externally and removed from the working directory after saving this summary.

## Salvageable Precursors

### 1. Cross-observer invariance and presentation relativity
- **Source kernel:** Observer-indexed comparisons leave no absolute, observer-free distance (`semantic_field_equations.md` §1); symbolic descriptions take multiple interchangeable forms—category-theoretic, topos-theoretic, homotopy-type-theoretic, discrete automaton—none uniquely privileged (`semantic_field_equations.md` §18); stable regularities are those invariant across observers and representations (`semantic_primacy.md` Part I §3, Part III §3, Part VII §1; `semantic_reality_engineering.md` collective stability constraint).
- **Anomalon connection:** Formalized without metaphysical claims in ORPNI (`experiments/003_*`, `experiments/004_*`) and `Aleph` presentation/non-identifiability modules (`0.2.3.1.7.ObserverRelativeNonidentifiability`, `0.3.5.0.0.Paper001Contextual`, `0.4.3.0.0.PresentationTransport`).

### 2. Self-modification versus self-authorization
- **Source kernel:** Arbitrary self-rewriting breaks the continuity and integrity conditions that define the modifying system; permitted changes must follow bounded, coherent transitions rather than unilateral self-declaration (`semantic_primacy.md` Part II §2–§3; `semantic_reality_engineering.md` note that an individual observer cannot override shared stability constraints).
- **Anomalon connection:** Captured separately from identity metaphysics by non-self-authorization and proposal-fidelity boundaries (`0.0.0.0.5.AuthIncompleteness`, `0.8.6.0.0.ProposalFidelityCore`, `0.8.6.0.3.AuthorityFirewall`).

### 3. Internal observation and external authority
- **Source kernel:** A finite observer embedded in a space cannot hold a complete internal model of the space containing itself without infinite regress (`semantic_field_equations.md` §6), and stepping outside to inspect a framework only invokes another framework (`semantic_field_equations.md` §8; `semantic_primacy.md` Part I §1–§2, Part VII §4).
- **Anomalon connection:** Matches the repository's `Terms` posture (no outside viewer; results hold only on shared, declared terms between parties) and the `InternalMetatheory` and `RetentionAndRefusal` modules.

### 4. Represented emptiness versus absence
- **Source kernel:** An explicitly encoded empty/null symbol (`|∅⟩`) remains a non-trivial state within the representation, distinct from total absence (`semantic_field_equations.md` §12).
- **Anomalon connection:** Corresponds to `PrimitiveDifference`, `ZeroEquivalence`, and treating typed refusal verdicts as distinct outputs rather than silence or missing data.

### 5. Temporal reconstruction from finite transitions
- **Source kernel:** Elapsed change is indexed to an observer's trajectory rather than a single global clock (`semantic_field_equations.md` §3): past states appear as compressed memory, the present as active configuration, and the future as adjacent reachable states, while irreversible transformations obstruct backward recovery (`semantic_primacy.md` Part II §4).
- **Anomalon connection:** Connects to `OccurrenceLadder`, `ANA-080-DDC` (finite deformation/erasure vs recovery), and `0.2.3.1.3.FiberDescent`.

### 6. Projection-induced loss of distinctions
- **Source kernel:** Multi-stage measurement and transduction chains filter distinctions at every step (`semantic_primacy.md` Part I §2), and coarse-grained scales cannot directly reconstruct erased fine-grained distinctions (`semantic_primacy.md` Part III §2).
- **Anomalon connection:** Directly addressed by Projection Obstruction (`atlas/papers/003_projection_obstruction/`, `0.0.0.0.3.Obstruction`, `1.2.0.0.41.ReportDescent`, `1.2.0.0.46.SummarySufficiency`).

### 7. Presentation transformations versus valid lifts on shared terms
- **Source kernel:** Switching symbolic substrates or transforming configurations preserves structure only along coherence-preserving, bounded moves that satisfy shared consistency constraints (`semantic_field_equations.md` §11, §18; `semantic_primacy.md` Part II §3, Part VII §2).
- **Anomalon connection:** Developed formally through refinement, institutional translation, and gauge classification (`0.0.0.0.4.Refinement`, `0.3.5.1.0.Paper002Institutions`, `0.4.1.*`).

## Discarded Material

Excluded without replacement:

- Semantic manifolds, relevance metric tensors, d'Alembertian/Schrödinger/Hamiltonian/uncertainty-principle analogies, and meme-diffusion or "possession" differential equations (`semantic_field_equations.md` §1–§2, §4–§5, §7, §14–§16; `semantic_reality_engineering.md`).
- Claims that meaning replaces physical matter, that physical laws are linguistic conventions, or that energy equals semantic cost (`semantic_primacy.md`).
- Consciousness eigenvalue hierarchies, enlightenment phase transitions, free-will/death claims, LLM-perception claims, and "Carroll weapon" / self-propagating-text rhetoric.

## Scope & Status

This document is a historical index only. It supports locating the conceptual precursors behind the Anomalon modules cited above. It does not support any formal, empirical, or physical claim beyond what those cited modules establish on their own declared terms.


## Atlas Compilation Index (Preserved Research Evidence)

The three Atlas files in this directory (`atlas.md`, 21.6 MB; `atlas_claim_ledger.md`, 22.8 MB; `atlas_change_log.md`, 58 KB) are **distinct** from `atlas/documentation/{atlas.md, atlas_change_log.md, atlas_claim_ledger.md}`. They preserve the imported `cognitive_warfare` research compilation and are **not deleted** (see blocker note below). Results are indexed here by reference to surviving local Lean modules (`experiments/ana_000_to_cog_war_asi/lean4/*.lean`) and Rust checkers (`code/rust/`) rather than reproducing proofs.

- **Fibrewise recovery and future-equivalence partitions:** Occupied-image factorization ($q = d \circ C \iff \forall x,x',\; C(x)=C(x') \Rightarrow q(x)=q(x')$), separating occupied-image decoders from total readouts on unused labels; fixed-length side-record lower bound $\lceil\log_2 m\rceil$ on nonempty finite domains where $m = \max_y |q(C^{-1}(y))|$; maximal future equivalence $x \sim_{\mathrm{future}} y \iff \forall w,\; r(F_w(x))=r(F_w(y))$, stable under allowed updates. Local refs: `lean4/Finite.lean`, `lean4/ReportFibers.lean`, `lean4/CheckedArchive.lean`.
- **Minimal memory and shortest distinguishing words:** Memory-state lower bound from distinct future-equivalence classes, constructive realization from a stable partition, and first split depth equal to shortest distinguishing update word length (with no revisited state pair). Local refs: `lean4/ReportFibers.lean`, `lean4/FinitePrefixBudget.lean`, `lean4/MinimumRSI.lean`.
- **Whole-fibre acceptance and authorization:** Greatest sound report-only acceptance predicate $A(y) \iff \forall x,\; r(x)=y \Rightarrow P(x)$ (vacuous on unoccupied fibres; specifies a set without supplying a general decision algorithm) and $\operatorname{Authorized}(e,m) = e \land m$ separating evaluation from an independent mandate. Local refs: `lean4/WholeFiberAcceptance.lean`, `lean4/Institution.lean`, `lean4/InquiryBoundary.lean`.
- **Exact minimax recovery and statistical deficiency certificates:** Scalar midpoint minimax $(b_y - a_y)/2$ on finite record fibres; half-$L_1$ bounded-loss transfer; finite Le Cam deficiency via exact rational primal-dual LP, weighted-event lower bounds, least-favorable priors, column-priced recovery, and perturbation brackets. Local refs: `lean4/FiberMinimax.lean`, `lean4/BoundedLoss.lean`, `lean4/AdaptiveQueries.lean`.
- **Intervention quotients and compatible lifts:** Adaptive state-changing intervention planning, horizon-independent closed-refusal certificates, coarsest exact value-preserving intervention quotients with first-split distinguishing witnesses, and state-abstraction lifts requiring checked permission, outcome coverage, and tolerance bounds. Local refs: `lean4/InterventionPlanning.lean`, `lean4/CertifiedGuardedTransitionPlanner.lean`.
- **Cochain defects, report-grounded ranking, and probabilistic gluing:** Simplicial coboundary identity $d^{k+1}d^k = 0$ (closed does not imply exact; closed nonexact circulation witnesses); delayed-delivery signed mismatch cancellation; rewiring closure; report-grounded strict ranking (common rank exists iff precedence graph is acyclic; pairwise compatibility does not imply joint compatibility); latency/staleness seed-palette bounds; and deterministic vs probabilistic gluing, running-intersection factorization, elimination-bag LP, and symmetric binary-cycle contextual fractions. Local refs: `lean4/CochainExactness.lean`, `lean4/ReportGroundedRanking.lean`, `lean4/SharedReportRanking.lean`, `lean4/JointReportStopping.lean`, `lean4/LatencyEndpoints.lean`, `lean4/WeightedProfileDefect.lean`, `lean4/ContextGraphBoundary.lean`, `lean4/OneClickGluing.lean`, `lean4/FiniteSupportGluing.lean`, `lean4/RationalChshGluing.lean`, `lean4/BinaryCycleFeasibility.lean`, `lean4/CapBoundedElimination.lean`.
- **Verification inventory and open obligations:** `atlas_claim_ledger.md` logs 40,781 entries: 599 Lean replays, 725 source-bound Lean receipts, 95 written-and-executable evidences, 1 finite Rust replay, and 1,394 supplied inputs/definitions. Most entries remain owed (27,109 source claim reviews, 4,582 implementation reviews, 1,816 executable replays, 1,347 evidence reviews, 1,296 evidence matches, 1,043 mathematical reviews, 330 research proposals, 229 provenance reviews, 166 projection replays, 49 Lean replays). The 29 local `lean4/*.lean` files and `code/rust/` survive on disk (`atlas_change_log.md` cites 110 `../dag/derivations/*` directories, of which 3 appear under local `derivations/` and 107 are absent from this checkout). Three recurring obligations from `atlas.md` §7 remain open: (1) extension beyond occupied images, (2) transfer outside finite fixtures, and (3) explicit operational and authority bridges (`lean4/ProofKnowledgeObligations.lean`). Unreviewed source claims and conjectures are not established results.

## Additional Conceptual Distinctions (From Archived Essays)

Extracted from `civil_religion_paradox.md`, `cognitive_jailbreaks.md`, and `computational_reality.md`, discarding speculative metaphysics, unsupported historical claims, psychological exploitation instructions, consciousness theories, and computational ontology. Deduplicated against Sections 1–7 above.

- **Negative definition versus positive construction** (`civil_religion_paradox.md` Part I §1–§2): Defining a concept solely by opposition depends on an external contrast; positive instantiation requires concrete operational rules and constraints.
- **Obstruction removal versus constructive witnessing** (`civil_religion_paradox.md` Parts I–V): Destabilizing or refuting an existing position does not supply a constructive witness for an alternative.
- **Parsing versus acceptance versus validation** (`cognitive_jailbreaks.md` Part I §1–§2): Loading a clause or negated expression into working context to parse syntax is distinct from accepting its premise or validating it against evidence.
- **Resource exhaustion versus logical resolution** (`cognitive_jailbreaks.md` Part I §3–§6, Part III): Saturating bounded working capacity or looping on self-reference degrades evaluation without resolving logical validity; aligns with exhausted-budget versus unresolved verdicts in `lean4/InquiryBoundary.lean`.
- **Computational universality versus efficiency** (`computational_reality.md` Part I §1–§2, Part III §1): Theoretical simulation capacity (Turing machines, Rule 110) does not remove finite resource, complexity, or tractability bounds.
- **Substrate-independent patterns and implementation correspondence** (`computational_reality.md` Part I §3–§4): Abstract patterns may recur across substrates, but any claim about a concrete physical or software system requires an explicit implementation correspondence.
- **Self-modification versus invariant preservation** (`computational_reality.md` Part II §3, Part III §1; `civil_religion_paradox.md` Part V §8–§12): Extends Section 2 above—runtime self-modification is bounded by the coherence and integrity invariants that preserve system validity.
- **Undecidability versus instance-specific prediction** (`computational_reality.md` Part III §2, Part V §1–§2): General halting and irreducibility limits obstruct arbitrary shortcut prediction without precluding bounded, instance-specific replay or verification.

## Observer-Context Consolidation (`observer_context/`, 2026-11-15 run)

Distilled from the 22 files under `experiments/ana_000_to_cog_war_asi/observer_context/` (`3,664` words), then removed. Zero code or test imports referenced this directory; the 15 `manuscript.md` / `positive.json` / `negative.json` files survive LF-identically under `dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/` (`DER-10583`–`DER-10585`). Billing, generation logistics, obsolete worktree paths, repetitive briefs, and operational manipulation material were discarded.

### Surviving Edition Bindings (`ASSUMED` archive pin `51ef9154c86276f4bd740e93f21fe0a6f672d5bf`; Lean not re-run here)

- **Observation vs salience (`N-OBS-02`, Paper 013):** `atlas/archive/013_same_assertion_benchmark/lean4/SameAssertion.lean` (22 theorems). Case A shifts salience with the admitted evidence mask fixed (supported world set unchanged); Case B adds a rule-admitted observation (supported set changes).
- **Report vs finding vs authorization (`N-OBS-10`, Paper 014):** `atlas/archive/014_evaluation_authority_separation/lean4/EvaluationSeparation.lean` (12 theorems). Report, finding, and mandate-gated authorization stay disjoint; salience and confidence grant no authority (`SRC-e2197507111a929d` remains `SOURCE_CLAIM_OWED_REVIEW`).
- **Process witness vs self-report (`U-DEC-01`, Paper 009 ed. 0.2):** `atlas/archive/009_compressed_assertions_and_epistemic_integrity/editions/0.2/lean4/ProcessWitnessEdition.lean` (9 theorems). A self-report without an execution trace stays unclassified; authority remains `none`.
- **Logged suppression vs dropped correction (`U-DEC-10`, Paper 011 ed. 0.2):** `atlas/archive/011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/lean4/SuppressionEdition.lean` (10 theorems). Suppression is observable only when logged before blocking and does not require the incumbent claim to be false.
- **Local vs global completeness (`ASSUMED` scope):** The four editions rest on Papers 009–011; `320` archive digests remained unread, and `2,463` DAG nodes touching Papers 004 and 006–008 remained owed.

### Five Replay Directories (Executed with Python; `attempt.py` Not Mirrored in `cw_migration`)

- **`N-DEC-07` (`FAILED` negative script; positive `CHECKED`):** Trichotomy over `correction` / `retraction` / `suppression` (suppression requires `logged_before_block`). `positive.json` exited `0`; `negative.json` exited `1` (`[]`) because `correction` already requires `withdrawn=false`, so `e4={replaces:true,withdrawn:true,blocked:false}` matches only `retraction`. The failure is a fixture-definition bug, not a refutation of disjointness.
- **`N-SIT-07` (`FAILED` positive script; negative `CHECKED`):** Four-role tuple `(enacted, embodied, extended, embedded)` vs 1-bit valence. `positive.json` contains contradictory rows `(1,0,1,0) -> 0` and `(1,0,1,0) -> 1`, so no Boolean `f : {0,1}^4 -> {0,1}` fits; `negative.json` fits `r0 xor r1`. `attempt.py` exited `1` silently because `((fn>>idx[k])&1) in v` tests membership in `{0,1}` (tautology on conflict) rather than single-valued consistency.
- **`U-DEC-15` (`CHECKED` bookkeeping):** Discharge requires `proposal` ∧ `receipt.status=="pass"` ∧ nonempty `receipt.hash`. Without stored receipts, `U-DEC-06,07,08,11,12,13,14` (`SRC-*` IDs) stay outstanding (`2,463/2,463` owed; `U-DEC-11`, `U-DEC-14` cite unchecked Lean theorems).
- **`U-MAT-06` (`CHECKED` finite integer witness):** `Q=[[1],[1]]` (acting as `Q^T`), `d=[1,-1]`, `s1=(1,0)`, `s2=(0,1)`. Exact check: `Q^T s1 = Q^T s2 = [1]`, `Q^T d = [0]`, `s1 - s2 = d`; orientation is lost, and raising salience `0.2 -> 0.9` leaks neither evidence nor authority (negative adds `"the swap feels deep"` and `act`).
- **`U-MAT-07` (`CHECKED` exact-rational ranks; prose typo corrected):** Filled triangle `K3` (`V=[0,1,2]`, `E=[[0,1],[0,2],[1,2]]`, `T=[[0,1,2]]`), `Q=[[1,0,0],[0,1,1]]`. Verified: `∂₁∂₂ = 0`, `rank(∂₁)=2`, `rank(∂₂)=1`, `rank(Q∂₁)=1`, residual dim `rank(∂₁)-rank(Q∂₁)=1`, `H¹` dim `3-2-1=0`. (`manuscript.md` swapped `rank ∂₁` and `rank ∂₂` as `3−1−2=0`.) A nonzero `ker Q ∩ im D` occurs in a contractible complex and does not by itself witness a topological hole.

### Unresolved Formalization Obligations (`CONJECTURE` / Open)

- HoTT or higher-category lift of the triangle cover is unformalized (assumptions undischarged).
- Trichotomy (`N-DEC-07`), non-redundant fifth-role formalization (`N-SIT-07`), and `U-DEC-11`/`U-DEC-14` Lean theorems remain unformalized here.
- `dag/taxonomy/{estate_folders,file_estate}.tsv` retain historical inventory rows for the deleted directory (all marked `no-direct-reference`).

