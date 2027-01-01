# Consolidated Operations and Foundational Antibodies — `ANA-000-ALEPH`

**AuthorityEffect:** None.
**Scope:** Consolidated by mathematical failure mechanism from `experiments/006_below_above_outside_lean` (`AB01`–`AB36`, `A01`–`A25`, `A1`–`A30`, `AD01`–`AD20`, `AB001`–`AB060` in `mergedjson.json`, `OP018`–`OP037`) and `atlas/ANA-000-ALEPH`. No claim of an exhaustive inventory of antibodies or a single all-purpose operad is made (`A29`/`A30` explicitly obstruct naive claims).

---

## Part 1 — 12 Typed Candidate Mathematical Operations (`FOP-01`..`FOP-12`)

Every operation carries `AuthorityEffect: None`. **Operadic status:** Under `A29` (`AlephCore.LiftForgetAndOperadBoundaries.A29_one_color_binary_operad_infinite_arities`, `A29_no_finite_cover`), no finite 1-color operad with a binary operation exists under total substitution; under `A30` (`A30_non_iso_binary_hom_sets`), multi-input composition demands do not determine a unique operad. Accordingly, `FOP-01`..`FOP-12` are **typed partial operations / candidate transformations**, not a claimed all-purpose operad.

| ID | Operation | Input Requirements | Output | Preconditions (Terms) | Preserved Properties | Failure Conditions | Evidence Requirements | Authority |
|---|---|---|---|---|---|---|---|---|
| `FOP-01` | Detect obstruction | `(pi : X → R, need : X → Q, xs : List X)` | `Option (X × X)` | `DecidableEq R`, `DecidableEq Q`, finite explicit list `xs` | Returned pair satisfies `O pi need a b`; `none` covers `xs × xs` | Unlisted elements; undecidable equality | `findObstructionList_some_sound` / `none_complete` | `None` |
| `FOP-02` | Construct witness | `(pi, need, a, b)` with proof `pi a = pi b ∧ need a ≠ need b` | `AlephCore.Kernel.Cert` | Explicit host elements `a, b` | `Cert.isO`, `Cert.toWitnessed` | Missing equality or inequality proof | Typechecked `Cert` term | `None` |
| `FOP-03` | Restrict presentation | `(d : ∀ i, α → β i, 𝒞, 𝒞')` with `𝒞 ⊆ 𝒞'` | Refined relation `ThetaFam d 𝒞` | Explicit context set `𝒞` closed under `G` | `thetaFam_context_antitone`, `thetaFam_congr` | Unrestricted `𝒞` collapses `ThetaFam` to `=` | `AlephIR.KernelCongruence` proof | `None` |
| `FOP-04` | Withdraw term / commitment | State `(A, D, O)` and target atom `k ∈ A` | `(A \ {k}, D, O')` | Explicit dependency tracking on protected `D` | Non-vacuous only if `D ⊆ Obs(A \ {k})` verified | Removing `k` breaks protected demand `D` | Explicit re-check of `D ⊆ Obs` | `None` |
| `FOP-05` | Refine representation | `(pi : X → R, need : X → Q)` | `Joint pi need : X → R × Q` | Both functions supplied on shared carrier `X` | `joint_adequate`, `joint_least` (separation preorder) | Does not guarantee cost-minimality | `Aleph.Refinement.joint_least` | `None` |
| `FOP-06` | Establish factorization | `(pi : X → R, need : X → Q)` | `d : R → Q` with `∀ x, d (pi x) = need x` | Fiber constancy + (`report` surjective OR `Nonempty Q` + choice/finite search) | `decoder_preserves_fibers` | Split fiber (`O`) or empty-source non-surjective map (`emptyReport`) | Constructive `d` or explicit choice tag | `None` |
| `FOP-07` | Construct countermodel | Negated target claim `¬ C` + finite carrier `M` | `M` with checks `M ⊨ P₁ ∧ ... ∧ Pₙ ∧ ¬ C` | `M` satisfies ALL declared premises of `C` | Refutes `C` in declared class only | Violating any premise of `C` invalidates witness | Compiled Lean theorem on finite inductive | `None` |
| `FOP-08` | Compare presentations | Two models `M₁, M₂` of same interface | Isomorphism proof or `¬ Iso M₁ M₂` | Exact morphism definition preserving distinguished marks & maps | `mSep_not_iso_mCol`, `mSep_not_iso_mSwap`, `mCol_not_iso_mSwap` | Changing interface signature invalidates comparison | Compiled `Iso` / `¬ Iso` proof | `None` |
| `FOP-09` | Check joint adequacy | Family of local demands `{dᵢ}` on shared interface | Joint solution or `¬ ∃ z, ∧ᵢ dᵢ(z)` | Shared output type vs tagged product declared | `tagged_joint_exists` when tagged | Untagging collides (`untagged_joint_impossible`) | Compiled finite witness | `None` |
| `FOP-10` | Normalize | State/term + declared rewrite system `(R, rank)` | Normal form `nf` | Terminating well-founded rank + local confluence | Unique NF when terminating & locally confluent (`newman_confluent`) | Non-confluence (`fork_not_confluent`) or lost demand | `Acc` proof + local confluence | `None` |
| `FOP-11` | Verify preservation | Step `(s → s')` and protected predicate `D` | Witness `D s → D s'` | `Obs` isotone or explicit step-safety check | `extension_can_destroy_protected_demand` blocked | Assuming isotonicity from the label "extend" | Step-level proof on `D` | `None` |
| `FOP-12` | Eliminate redundant terms | Candidate term `t` in finite profile `x` | Strictly smaller profile `y` or local-irreducibility note | Exact comparison order declared (`triLe` vs `triSize` vs cost) | Preserves `Sufficient` | Treating local irreducibility as inclusion-minimal (`pqr_locally_irreducible_not_inclusion_minimal`) | Exhaustive check inside declared order | `None` |

**Crosswalk to `mergedjson.json` operons (`OP018`–`OP037`):** The 20 process-style entries `OP018`–`OP037` from `delusional_idea/archive/mergedjson.json` map onto `FOP-01`..`FOP-12` as workflow orchestrations rather than independent mathematical operad generators; none carry a Lean operad-law proof in that archive.

---

## Part 2 — 17 Consolidated Foundational Antibodies (`FAB-01`..`FAB-17`)

Each antibody consolidates recurring failure mechanisms across the six historical numbering streams:
- `AB01`–`AB36`: `anhypostatic_calculus/{v000,v001}.md`
- `AC-AB01`–`AC-AB10`: Anhypostatic Rounds 1–4 review (`v000`–`v003`)
- `A01`–`A25`: `GAMMA38` v1–v5 (`001`–`008`)
- `A1`–`A30`: `UAWD` (`001`–`004`)
- `AD01`–`AD20`: `SPK-001-D1` (`delusional_idea/001`–`002`)
- `AB001`–`AB060`: `delusional_idea/archive/mergedjson.json` (40 inherited + 20 new)

| ID | Failure Mechanism | What It Refutes | Lean Witness / Anchor | Source ID Crosswalk |
|---|---|---|---|---|
| `FAB-01` | **Hidden carrier** | Claiming zero host types/containers when `Type`, `Bool`, or `Fin n` is already used | `AlephCore.Fence.exposure_at_least`, `empty_source_fiber_constant_not_factors` | `A1`, `A3`, `AB01`, `AB02`, `A01`, `AD01`, `AB001`, `AB002` |
| `FAB-02` | **Hidden persistence** | Assuming re-identifiable bearer across occasions from a single-use mark | `AlephCore.HostCommitmentsAndBoundary.single_use_unit_warrant_unique`, `ind_ne_id_witness` | `AB03`, `AB04`, `AB12`, `AB21`, `A03`, `AB004`, `AB044` |
| `FAB-03` | **Hidden equality** | Treating `Eq`, comparison, or quotient equivalence as free or deriving it from bare difference | `AlephCore.FoundationalEquivalences.irrefl_not_symm_witness`, `directedEdge_not_O` | `A2`, `A4`, `AB05`, `AB22`, `A04`, `AB005`, `AB020` |
| `FAB-04` | **Hidden relation** | Importing pairing, cut, order, or incidence graphs without declaring terms | `AlephCore.LiftForgetAndOperadBoundaries.pairable_subsingleton`, `cut_laws_independent` | `A5`, `A6`, `AB06`, `AB23`, `A05`, `AD04`, `AB006`, `AB041` |
| `FAB-05` | **Hidden observer** | Treating an observer readout or reference frame as perspective-free | `AlephCore.FoundationalEquivalences.observer_zeroRel_iff_kernel_zeroRel`, `Aleph.RelativeClocks.no_common_clock` | `A7`, `AB07`, `AB24`, `A07`, `AD07`, `AB007`, `AB043`, `AB044` |
| `FAB-06` | **Hidden temporal order** | Smuggling sequence, global clock, or associative composition into one-shot moves | `AlephCore.HostCommitmentsAndBoundary.oneshot_non_assoc_witness`, `oneshot_no_left_identity` | `AB08`, `AB25`, `A08`, `AD08`, `AB008`, `AB041`, `AB042` |
| `FAB-07` | **Circular derivation** | Using the target structure (or an equivalent axiom) to derive itself | `AlephCore.HostCommitmentsAndBoundary.vacuous_premise_soundness_gap`, `AlephCore.Fence.nothing_follows` | `A8`, `AB09`, `AB26`, `A09`, `AD09`, `AB009`, `AB015` |
| `FAB-08` | **Vacuous theorem** | Treating `False → C` or empty-domain properties as inhabited evidence | `AlephCore.HostCommitmentsAndBoundary.vacuous_premise_soundness_gap`, `AlephCore.FoundationalEquivalences.empty_source_fiber_constant_not_factors` | `A10`, `A11`, `AB10`, `AB27`, `A10`, `AB010`, `AB031`, `AB054` |
| `FAB-09` | **Definition-relative necessity** | Promoting a result inside a chosen model class to an unrestricted impossibility | `AlephCore.LiftForgetAndOperadBoundaries.no_local_pr_box` (fenced to deterministic local `Bool → Bool`), `A29_no_finite_cover` | `A12`, `A13`, `A29`, `AB11`, `AB28`, `A12`, `AD11`, `AB012`, `AB043` |
| `FAB-10` | **Unsupported minimality** | Equating local irreducibility, inclusion-minimality, cardinality-minimality, and leastness | `One.TwoRulesObstructionAlgebra.no_least_repair`, `pq_locally_irreducible_not_card_min`, `pqr_locally_irreducible_not_inclusion_minimal`, `confluent_allows_nonminimal_step` | `A14`, `A15`, `A21`, `AB13`, `AB36`, `A14`, `AB014`, `AB034`, `AB048` |
| `FAB-11` | **Demand substitution** | Counting a changed demand or renamed interface as repairing the original obstruction | `One.TwoRulesObstructionAlgebra.demand_change_ne_obstruction_removal` (`AB34`) | `A16`, `AB14`, `AB34`, `A16`, `AD14`, `AB016`, `AB037` |
| `FAB-12` | **Witness laundering** | Treating failed search as exhaustion proof, refusal as negation, or quotient as recovery | `One.TwoRulesObstructionAlgebra.termination_not_progress`, `AlephCore.HostCommitmentsAndBoundary.refusal_ne_negation`, `One.TwoRulesObstructionAlgebra.extension_can_destroy_protected_demand` | `A17`, `A18`, `AB15`, `AB32`, `AB35`, `A18`, `AB018`, `AB048`, `AB050` |
| `FAB-13` | **False globalization** | Inferring joint/global consistency from local satisfiability or unary continuations | `AlephCore.HostCommitmentsAndBoundary.untagged_joint_impossible`, `AlephCore.LiftForgetAndOperadBoundaries.binary_breaks_unary_on_three`, `AlephCore.LiftForgetAndOperadBoundaries.no_upper_safe_eq` | `A19`, `A22`–`A25`, `AB16`, `AB17`, `AB29`, `A21`–`A25`, `AD16`, `AB021`, `AB042`, `AB049` |
| `FAB-14` | **Representation as ontology** | Treating a Lean encoding, syntax, or residual label as the thing represented | `AlephCore.HostCommitmentsAndBoundary.interpretation_underdetermination`, `AlephCore.LiftForgetAndOperadBoundaries.finite_underdetermination`, `residual_capacity_non_multiplicative` | `A26`, `A27`, `A30`, `AB18`, `AB30`, `A19`, `AD18`, `AB027`, `AB051`–`AB060` |
| `FAB-15` | **Verification as authority** | Treating a satisfied local check or receipt as granting authorization | `One.TwoRulesObstructionAlgebra.warrant_does_not_entail_authority` (`AB33`), `One.DifferentialAudit.receipt_never_authority` | `A28`, `AB19`, `AB31`, `AB33`, `A20`, `AD19`, `AB033`, `AB038` |
| `FAB-16` | **Duplicate math disguised by names** | Maintaining competing owners for identical definitions (`O`, `Factors`, `Joint`, `Kernel`) | `AlephCore.FoundationalEquivalences.{one_O_iff_aleph_O, one_factors_iff_aleph_factors, one_joint_eq_aleph_joint, fiberConstant_iff_authAdequate, dynamics_future_iff_thetaFam}` | `A20` (normalized to `A2`), `AB20`, `AD20`, `AB003`, `AB039`, `AB040` |
| `FAB-17` | **Foundational regression** | Repeatedly replacing a rejected starting term with another unexamined starting term (shifting the square without withdrawing it) | *Procedural / audit control* (no single finite Lean theorem) | `AC-AB10` |

> **Canonical Lean locations (`fm/lean/Aleph/Core/`, migrated 2026-12-27):** `AlephCore.Fence`, `AlephCore.FoundationalEquivalences` (`0.2.FoundationalEquivalences.lean`), `One.TwoRulesObstructionAlgebra` (`0.3`–`0.4`), `AlephCore.LiftForgetAndOperadBoundaries` (`0.5`–`0.7`), and `AlephCore.HostCommitmentsAndBoundary` (`0.8`–`0.9`).

> Note on crosswalk completeness: Individual archive IDs (`AB001`–`AB040` inherited, `AB041`–`AB060` new in `mergedjson.json`; `A1`–`A30` in `UAWD`; `AB01`–`AB36` in `anhypostatic_calculus`) are grouped above by shared mathematical failure mechanism so the catalog stays bounded at 17 distinct mechanisms rather than repeating prose variants. Specific unmapped narrative/formatting hints (`AB054` YAML indentation) are mechanical lint checks, not foundational mathematical antibodies.

### Anhypostatic Rounds 1–4 Crosswalk (`AC-AB01`..`AC-AB10` → `FAB-01`..`FAB-17`)

| Candidate ID | Name | Rejection Condition | Mapped Canonical Mechanism(s) |
|---|---|---|---|
| `AC-AB01` | Parser Capture | Supplying the representational structure whose emergence is being investigated | `FAB-01` (Hidden carrier) + `FAB-07` (Circular derivation) |
| `AC-AB02` | Alignment–Identity Conflation | Treating correspondence as persistent bearer identity | `FAB-02` (Hidden persistence) + `FAB-03` (Hidden equality) |
| `AC-AB03` | Capacity–Persistence Conflation | Treating discriminating capacity as evidence of persistent storage or existence | `FAB-02` (Hidden persistence) + `FAB-14` (Representation as ontology) |
| `AC-AB04` | Symmetry Inflation | Claiming a symmetry obstruction without declaring the admissible transformations | `FAB-09` (Definition-relative necessity) + `FAB-04` (Hidden relation) |
| `AC-AB05` | Jointness Inflation | Treating a joint predicate as a derivation of participation | `FAB-13` (False globalization) + `FAB-14` (Representation as ontology) |
| `AC-AB06` | Experimental Circularity | Designing an experiment that reconstructs the terms supplied to it | `FAB-07` (Circular derivation) |
| `AC-AB07` | Representational Priority | Assuming one presentation is more ontologically prior than another | `FAB-14` (Representation as ontology) |
| `AC-AB08` | Semantic Substitution | Mistaking unfamiliar symbols for unfamiliar mathematical structures | `FAB-14` (Representation as ontology) + `FAB-16` (Duplicate math disguised by names) |
| `AC-AB09` | Criterion Reification | Treating applicability of a criterion as existence of a persistent checker | `FAB-02` (Hidden persistence) + `FAB-05` (Hidden observer) + `FAB-14` |
| `AC-AB10` | Foundational Regression | Repeatedly replacing a rejected primitive with another unexamined primitive | `FAB-17` (new distinct procedural control) |

**Round 5–6 candidates (not yet deduplicated, no `FAB` numbers assigned):** `v005.md` proposes six candidate antibodies — *Glyph-identity laundering*, *Parser-invariance inflation*, *Warrant/authority conflation*, *Bridge-free transfer*, *Jointness-by-input packaging*, *Withdrawal ambiguity* — of which *Warrant/authority conflation* overlaps `FAB-15`/`AC-AB05`-adjacent territory and *Jointness-by-input packaging* overlaps `AC-AB05`; the remaining four have no current `AC-AB`/`FAB` counterpart and await a dedup pass. `v006.md` proposes five candidate research operations (*Bridge-indexed joint test*, *All-bridge collapse test*, *Gap-topology audit*, *Recovery/authority separation*, *Withdrawal-order audit*), each demonstrated only in its finite host class and `CONJECTURED` generally by its source. Neither set is promoted to the `FAB`/`FOP` registers by this note.

The five inline `v003.md` candidate controls (*Bridge laundering*, *Pattern/endpoint equivocation*, *One-shot/reuse inflation*, *Jointness-by-packaging*, *Certificate/authority conflation*) map directly to `FAB-04`/`FAB-14`, `FAB-16`/`AC-AB02`, `FAB-02`, `AC-AB05`, and `FAB-15` respectively. The five `v003.md` proposed diagnostic operations (*Local-symmetry test*, *Bridge-withdrawal test*, *Contrast-level/endpoint-level split*, *One-shot/reusable split*, *Joint-dependence test*) are specializations of `FOP-07`, `FOP-04`, `FOP-08`, `FOP-11`, and `FOP-09`.

## Claim Hygiene Summary

1. **What it supports:** Twelve typed partial operations and seventeen mechanism-distinct antibodies (`FAB-01`..`FAB-16` anchored to compiled Lean `v4.35.0` theorems; `FAB-17` procedural), with `AC-AB01`..`AC-AB10` deduplicated cleanly.
2. **What it does not support:** Exhaustiveness over all mathematical failure modes, closure of `FOP-01`..`FOP-12` into a finite 1-color binary operad, or a Lean theorem capturing `FAB-17`.
3. **Narrowest defensible claim:** `FAB-01`..`FAB-16` each have an explicit Lean countermodel or equivalence witness in the pinned tree; `AC-AB01`..`AC-AB09` are covered by existing mechanisms, and only `AC-AB10` adds a distinct procedural check (`FAB-17`).
4. **Next test needed:** Encode a concrete multi-sorted colored composition contract with `A29`-safe typing and check whether `FOP-01`/`FOP-06`/`FOP-09` satisfy strict substitution associativity or yield a further `A30`-type underdetermination witness.

---

## TRC crosswalk — Two Rules consolidation candidates (2027-01-01)

Candidate names from the Symbol Game consolidation commission,
deduplicated against the canonical registers above. **No new
`FOP`/`FAB` numbers are minted and no new files are created.**
`AuthorityEffect: None`.

### Candidate operations -> existing FOP identities

| Candidate | Disposition |
|---|---|
| DEMAND-DESCENT | Existing: `FOP-06` Establish factorization (+ `FOP-01`/`FOP-02`); Lean owners `Aleph.Obstruction.realized_fiber_decode_iff`, `FiniteControlDescent.canDecodeAll_iff_sound`. No new identity. |
| FAITHFUL-REFINEMENT | Existing: `FOP-05` Refine representation; Lean owner `Aleph.Refinement.Joint` / `joint_adequate` / `joint_least`. No new identity. |
| OBSTRUCTION-WITNESS | Existing: `FOP-01` Detect obstruction + `FOP-02` Construct witness. No new identity. |
| COVERAGE-CERTIFICATION | No existing FOP identity; recorded here as an *epistemic host disposition*, not a mathematical operation: `TwoRulesConsolidation.ObstructionStatus` / `statusOfSearch` / `statusOfCoveringSearch`, bound to `AlephCore.ExecutableObstructionSearch.findObstructionList` (soundness/completeness). Not promoted to an FOP. |
| CONTEXTUAL-QUOTIENT | Existing owners: `SemanticQuotient`, `BehavioralQuotient`, `ContextualCongruence` (`equivD`). No new identity. |
| ADMISSIBLE-LIFT | Existing: `FiniteControlDescent.liftKernel` / `stableLiftKernel`; CODA licensed lift contracts. No new identity. |

### Candidate antibodies -> existing FAB identities / fences

| Candidate | Disposition |
|---|---|
| DEMAND-DRIFT | Existing mechanism: `FAB-11` Demand substitution (AB34). The literal string occurs only in `experiments/sg0/regge_walk/` prompts; no second canonical identity created. |
| FALSE-GREEN | Existing: LGGR Vol V §3 false-green theorem; `bell_local_green_global_red`; `CyclePeriod.globallyGreen_iff_exact`. Pervasive term, no new FAB minted. Kept distinct in its two forms (coverage defect vs gluing defect) per ANA-090 TRC-L01. |
| UNOBSERVED-IS-NOT-ABSENT | Existing mechanism: `FAB-12` Witness laundering (failed search != exhaustion); Lean `TwoRulesConsolidation.tr016_hidden_obstruction`, `statusOfSearch_ne_certifiedAbsent`. No new FAB minted. |
| ORACLE-REFINEMENT | **New named fence, recorded here only (no FAB number):** treating the abstract repair `(p, d)` as if it computed the unknown demand `d`. Existence of `Joint` is not acquisition. Anchor: `Aleph.Refinement` (existence) vs any claimed acquisition procedure, which must be supplied and costed separately. |
| FUTURE-DISTINCTION-LOSS | Existing mechanisms: `FiniteControlDescent.q8_rotation_unsound`, `cycle_period_loss_unsound`, `TwoShipMemory.Q8.sign_loss`; E countermodel `Aleph.Discovery.Pfp.enablement_not_faithful` (owner), new finite R countermodel `TwoRulesConsolidation.label_preserving_not_result_preserving` (three states). No new FAB minted. |
| STALE-CERTIFICATE | Existing only as a lowercase AlephIR refusal reason (`stale-certificate`); custody rule recorded at ANA-100 TRC-C02: a certificate belongs to its original terms. No new FAB minted. |
| HIDDEN-EVENT-IDENTIFICATION | **New named fence, recorded here only (no FAB number):** silently identifying events across ships/records without an explicitly witnessed correspondence. Anchor: ANA-200 D1 status (TRC-S03, OPEN). |
| HOLONOMY-IS-NOT-NECESSARILY-CURVATURE | Existing fence, three in-tree statements: TwoShipsVideos section heading, two_ships_walk standing fence, ANA-200 `CR-18`. No new FAB minted. |
| OBSERVATIONAL-EQUIVALENCE-IS-NOT-PHYSICAL-IDENTITY | Existing: ANA-000 `RN-002` (wiring identity vs observational indistinguishability); ANA-200 `TS-C-07`. No new FAB minted. |
