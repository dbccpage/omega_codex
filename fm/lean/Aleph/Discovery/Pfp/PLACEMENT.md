# Placement map — Discovery/Pfp pieces 1, 1.1, 2, 3, 4, 5, 6, 7

AuthorityEffect: None. Base `cf80c893245e0de65906f4d519d406d766444569`.
Ledger: `CLAIM_LEDGER.tsv`, 679 rows, canonical IDs unique
(`<unit>:<source_claim_id>#<k>`; source IDs preserved verbatim and
not unique). Relationship, source verification, and formalization
record are separate fields. (Piece-2 PLACEMENT counts understated
CONDITIONAL by 3 — 470 printed vs 473 in the ledger; corrected
here from the ledger itself, piece 3.)

## Counts

Relationship: CONDITIONAL 477, EXTERNAL 62, NOT_PORTED 59,
OPEN 40, COUNTEREXAMPLE 33, EXACT 7, GENERALIZATION 1.
Formalization: kernel-checked 131 rows (EXACT 30,
SPECIALIZATION 11, PARTIAL 90), owned-external 12 (EXACT 7,
PARTIAL 5), none 536. (Piece 7: 34 rows newly kernel-checked;
non002 C5 OPEN→COUNTEREXAMPLE and C8/C9/C11/C15 reclassified
per source ledgers — refuted/withdrawn/continuum/negative
boundary; pfp001-05 sparse existence and pfp002-03/12 analytic
rows EXTERNAL; implementation rows NOT_PORTED.)
(Piece 6: AF-20 and non012 C14 retired into 2+3 atomic rows,
676 → 679; 33 rows newly kernel-checked.)
(Piece 5: compounds P3-20/P3-21/AVF-030-C11 retired into
3+4+2 atomic rows, 670 → 676; two-signal table, Lemma A, Lemma C
owned-external EXACT via DetectorAdmissionLemmas, Lemma B
owned-external PARTIAL in Nat form.) Source
claims stay unchecked-by-us wherever the Lean residue is weaker
(PARTIAL / SPECIALIZATION rows); checking a ledger's labels does
not promote its claims. Values `unchecked` wherever numeric
outside the slices.

Inventory depth (current ledger): ledger+paper 321,
ledger+monograph 264, full-body 63, ledger(stub)+paper 20 (stub
rows reclassified NOT_PORTED — shared harness table, not paper
claims), listing-only 2 (publication/tools). All pfp
000–021 paper bodies, operads paper.md, and non_pfp monographs
001–016 have now been fetched; depths are recorded per row.

## Placement by claim group

- **Joins existing owner (do not rebuild):** 012 §3A atomic parts
  01A1/01A2/01A4 → ProposalAdmissionBridge (EXACT, statement
  verified piece 1.1); adequacy/coarsest refinement →
  TransformationDescent/ObservationalAdequacy; authorization
  adequacy → AuthIncompleteness; scoped authorization →
  ScopedAuthorization; detector admission → DetectorAdmissionLemmas;
  receipt licensing → ReceiptAdmission; two-signal table,
  Lemma A collapse, Lemma C screening →
  DetectorAdmissionLemmas (EXACT, statement-read piece 5);
  Lemma B Hill threshold → DetectorAdmissionLemmas in Nat
  cleared-denominator form (real exponent priced); static signature
  quotient/factorization and finite representative construction →
  Compression/SummarySufficiency (statement-read piece 3).
- **Owner-recovery required (not EXACT):** 01A3 representative
  construction, 01A5 coarsest partition, 01A6 minimum cardinality.
- **New Discovery/Pfp-local, pending Jeremy's review:** piece-1
  core (pipeline/scan/scope/sort separation), piece-2 core
  (014 decode/encode/recovery/fuel/antibody/binding), piece-3 core
  (016 partial-action/cost exact quotient, future profile,
  signature splitting), piece-4 core (015 assignment gluing +
  disagreement checker, non004 scalar descent curvature, Bell
  marginal obstruction), piece-5 core (calibration coverage,
  detector composition, bound receipts/BoundChecker, custody
  chain, subset-verify blindness, witness gate), piece-6 core
  (seven guards, role/refusal/descent, NGD counts, eight gates,
  selector, boundary), piece-7 core (finite obstruction Φ,
  weak duality/certificate, cycle formula, signed gauge,
  aggregation/degree separations; grant attenuation/revocation section is a
  labelled imported extension bound to no source row — papers
  state no delegation/revocation calculus). Promotion
  homes if accepted: pipeline/
  scope near ProposalAdmissionBridge; sort separation near
  AuthIncompleteness; re-entry/fuel has no current owner
  (DeclarationOwners search, 0 hits) — new module or
  Discovery-local, Jeremy's call; future-faithful compression
  beside Discovery/ObservationalAdequacy as its dynamic/cost
  extension; assignment gluing beside JointReports/CyclePeriod
  (readout and triangle-period owners, distinct statements) or
  Discovery-local; scalar curvature beside IntegerCochains as
  its curved generalization; calibration/detector composition
  beside DetectorAdmissionLemmas; bound receipts/custody beside
  ReceiptAdmission or Discovery-local (no custody owner exists
  at declaration level); descent adjunction beside
  ProposalAdmissionBridge/AuthIncompleteness or Discovery-local;
  seven/eight-guard predicates beside AuthIncompleteness
  (guard truth/authenticity priced); selector beside
  Compression/SummarySufficiency or Discovery-local; grant
  extension has no owner and no source claim — promotion only
  if Jeremy wants a grant calculus in Aleph (COGOPS
  warrant/mandate sibling not duplicated). Import wiring into
  `Aleph.lean`/lakefile is a promotion step (outside Pfp scope).
- **GENERALIZATION row settled (piece 3):** 016 stability =
  adequacy for every totalised action plus fibre-constant label,
  enablement, and enabled cost; strictly stronger than Discovery
  adequacy (cost countermodel). Genuine generalization, not an
  instance, not owned. See OWNER_RECOVERY.md piece-3 diffs.
- **Extends owner (done piece 6):** non010 seven-guard and
  non014 eight-gate extend AuthIncompleteness as asserted-Bool
  predicates (guard truth priced; all-green does not construct
  evidence/authority). 015 gluing done piece 4; detectors/
  custody done piece 5; authority series non010/012–016 done
  piece 6 (non011 was piece 5). ScopedChecker identity binding
  settled piece 5 (authenticity priced).
- **External, owned elsewhere:** operads OP/WOL-OP/SW rows
  (OP-22/23/24 NONCLAIMs NOT_PORTED); S(n)/MSS-N grammar; classical
  Lp/Schatten/spectral analysis (analytic Terms priced; finite
  matrix certificates source-claimed). 017 Theorem 3 operad ideal
  EXTERNAL, licence check before reuse.
- **Not ported, with reason:** empirical/model-pilot rows, guides,
  archive audit, harness study (019 NOT_RUN; 019-08/09 nonclaims),
  workflow design, publication/tools, unexecuted channels,
  018 six-operation trace (finite test evidence, not a theorem),
  stub-ledger harness rows, 016 bounded-context campaign
  (NOT_RUN; enablement shape only formalized).
- **Open:** 42 rows, incl. AF-07/08/09 (piece-6 verdicts: all
  still OPEN with exact missing hypotheses in ledger notes —
  federation adapter; MAJOR-3 coherence/bicategory; C4 verifier
  soundness itself), 012 premises F01–F06, 014 native adapter,
  019 measured effects, 016 Appendix S adversarial model and
  native Source-25 target, non014 gate-minimality counterfeit
  catalog PL-027-1.

## What pieces 1–7 do not establish

Checker completeness/usefulness (refuse-all is sound), natural-
language adequacy, producer authentication, operational authority
or guard satisfaction, empirical/model performance, analytic
claims, C₁₀/OP-18 correctness, Woland v013 conformance, adapter
construction, scheduler/wall-clock behaviour, stochastic or
hidden-state faithfulness, a physical observer, splitting
termination/`|X|-1` bound in Lean (priced counting Term, owners
cited; finite controls only), general cycle-erasure/simple-path
optimum in Lean (controls + source replay), quotient-carrier
isomorphism without section data, Banach/contractive descent,
general finite-poset saturated-chain completion (diamond case
only), categorical presheaf interface, all-degree curved
algebra, LP duality or the Bell `Γ = 0` criterion (support
obstruction only), gauge rectification, metric/cyclotomic
geometry, sheaf condition or infinite covers, authority of a
glued object, cryptographic unforgeability or signature
authenticity, producer authentication, object-capability
non-constructibility, statistical detector error rates, or
that any CONDITIONAL row's hypotheses match
its candidate owner's, guard truth or replay matching,
detector adequacy/exhaustion/evidence-ceiling certificates,
four-encoding federation, MAJOR-3 coherence, C4 verifier
soundness, probabilistic NGD beyond finite counts, physical
authority or family exhaustiveness, metaphysical role
necessity, or (grant extension) identifier authenticity,
legal authority, or any source-paper delegation/revocation
claim — none is stated in non010/012–016; LP attainment/strong
duality/basic-solution sparsity, analytic Lp/Schatten/spectral/
thermal/Fock claims (supplied values stay supplied), general
signed-gauge sufficiency beyond path/triangle, DetectorAdequacy
(PL-014-2), or that Φ bounds storage width. Finite-checkable
statements are separate from analytic Terms;
dynamics/hamilton_jacobi/commutators untouched.

## Ordered queue

1. **Operadic composition interface (018 + operads):** OP-18/C₁₀
   binding only, licence check first.
2. **Channels, frontier, workflow mathematics (017/020/021):**
   statement-level residue; 017 Theorems 1–12 now ledgered,
   empirical assertions not revalidated.

Open, carried: AF-07 federation adapter, AF-08 MAJOR-3
coherence, AF-09 C4 soundness, 016 Appendix S adversarial
model, native Source-25 target, 01A3/01A5/01A6 owner recovery,
non004 H² promotion (C15), identifier/anchor authenticity
Terms, PL-027-1 gate counterfeit catalog.


Piece 8 placement: `Diagnostics.lean` Pfp-local pending review;
promotion homes beside piece-7 Φ (ratio/closure), piece-3
profile (continuation equivalence — relation-maximality form),
or Discovery adequacy.  Deletion blindness, ε-ratio masking,
quotient-vs-raw estimate separation are negative-boundary
results with no existing owner.  Not established: statistical
classifier diagnostics (not stated in sources), real
attainment/operator-norm/LP duality, float-interface
correctness, convergence, authority of selected proposals.

Piece 9 placement: `OperadicInterface.lean` Pfp-local pending
review; promotion home beside the external OP-18 kernel as its
Aleph-side interface specification, or Discovery-local.  Ledger
700 → 705 rows (PFP018-CONTRACT retired into 6 atomic rows);
relationship CONDITIONAL 494, EXTERNAL 62, NOT_PORTED 61,
COUNTEREXAMPLE 40, OPEN 40, EXACT 7, GENERALIZATION 1;
formalization kernel-checked 173 (EXACT 36, SPECIALIZATION 11,
PARTIAL 126), owned-external 13, none 519.  Licence gate and
prototype/live checker non-equivalences in OWNER_RECOVERY.md.
Not established: C₁₀/OP-18 kernel correctness, tree grafting/
evaluation/hashing parity, symmetric equivariance (OP-22
NONCLAIM), empirical executor/LLM behaviour (OP-23), promotion
authority (OP-24), callback semantic correctness, hash
properties, Woland v014 binding.  Queue next: channels/
frontier/workflow residue (017/020/021), then queue exhausted
except open carried items.


## Piece 10 placement + complete corpus disposition (queue closer)

`ChannelsFrontier.lean` Pfp-local pending review; promotion home
beside ProposalAdmissionBridge/AuthIncompleteness (channel
boundary) or Discovery-local.  017 Theorems 2–11 remain
CONDITIONAL ledger rows whose finite residue is owned by
pieces 4/7/8/9 modules or priced analytic Terms; empirical
campaigns NOT_PORTED.  020 matrix/orthogonality/noise claims
EXTERNAL, empirical/provider claims NOT_PORTED, identity-prefix
and tolerance residue kernel-checked PARTIAL (23/1200 supplied,
not recomputed).  021 WF6–WF23/WF49 OPEN designs (design ≠
execution, refused checked admission), WF24–49 NOT_PORTED
workflow-design/empirical, DAG/stage finite residue bound.
Publication (15 listing entries) and tools (9 files) listings
fetched piece 10; depth listing+manifest, NOT_PORTED
duplicate-rendering/tooling, no independent claims.

### Disposition by unit (recomputed from CLAIM_LEDGER.tsv)

| Unit | Rows | Kernel | Owned-ext | None | Relationships |
|---|---:|---:|---:|---:|---|
| pfp000 | 12 | 0 | 0 | 12 | CONDITIONAL 8, COUNTEREXAMPLE 1, NOT_PORTED 2, OPEN 1 |
| pfp001 | 10 | 6 | 0 | 4 | CONDITIONAL 5, COUNTEREXAMPLE 1, EXTERNAL 1, NOT_PORTED 3 |
| pfp002 | 12 | 4 | 0 | 8 | CONDITIONAL 5, EXTERNAL 2, NOT_PORTED 5 |
| pfp003 | 39 | 4 | 9 | 26 | CONDITIONAL 31, COUNTEREXAMPLE 2, EXACT 4, EXTERNAL 1, NOT_PORTED 1 |
| pfp004 | 22 | 4 | 0 | 18 | CONDITIONAL 20, EXTERNAL 1, NOT_PORTED 1 |
| pfp005 | 23 | 0 | 0 | 23 | CONDITIONAL 17, COUNTEREXAMPLE 1, EXTERNAL 1, NOT_PORTED 4 |
| pfp006 | 22 | 0 | 0 | 22 | CONDITIONAL 21, EXTERNAL 1 |
| pfp007 | 14 | 0 | 0 | 14 | CONDITIONAL 11, EXTERNAL 1, NOT_PORTED 2 |
| pfp008 | 20 | 0 | 0 | 20 | CONDITIONAL 19, EXTERNAL 1 |
| pfp009 | 22 | 0 | 0 | 22 | CONDITIONAL 18, COUNTEREXAMPLE 3, EXTERNAL 1 |
| pfp010 | 48 | 0 | 0 | 48 | CONDITIONAL 41, COUNTEREXAMPLE 1, NOT_PORTED 4, OPEN 2 |
| pfp011 | 1 | 0 | 0 | 1 | NOT_PORTED 1 |
| pfp012 | 20 | 2 | 3 | 15 | CONDITIONAL 15, EXACT 3, NOT_PORTED 2 |
| pfp013 | 9 | 1 | 0 | 8 | CONDITIONAL 7, COUNTEREXAMPLE 1, EXTERNAL 1 |
| pfp014 | 13 | 7 | 0 | 6 | CONDITIONAL 6, COUNTEREXAMPLE 2, NOT_PORTED 4, OPEN 1 |
| pfp015 | 10 | 6 | 0 | 4 | CONDITIONAL 6, NOT_PORTED 4 |
| pfp016 | 21 | 14 | 0 | 7 | CONDITIONAL 8, COUNTEREXAMPLE 5, GENERALIZATION 1, NOT_PORTED 5, OPEN 2 |
| pfp017 | 16 | 2 | 0 | 14 | CONDITIONAL 11, EXTERNAL 1, NOT_PORTED 4 |
| pfp018 | 10 | 5 | 0 | 5 | CONDITIONAL 3, NOT_PORTED 7 |
| pfp019 | 9 | 0 | 0 | 9 | CONDITIONAL 5, EXTERNAL 1, NOT_PORTED 2, OPEN 1 |
| pfp020 | 13 | 4 | 0 | 9 | CONDITIONAL 5, COUNTEREXAMPLE 1, EXTERNAL 4, NOT_PORTED 3 |
| pfp021 | 11 | 4 | 0 | 7 | CONDITIONAL 7, EXTERNAL 1, NOT_PORTED 1, OPEN 2 |
| operads | 32 | 10 | 0 | 22 | EXTERNAL 29, NOT_PORTED 3 |
| non001 | 20 | 7 | 0 | 13 | CONDITIONAL 9, EXTERNAL 11 |
| non002 | 28 | 6 | 0 | 22 | CONDITIONAL 9, COUNTEREXAMPLE 3, EXTERNAL 5, NOT_PORTED 2, OPEN 9 |
| non003 | 23 | 5 | 0 | 18 | CONDITIONAL 19, COUNTEREXAMPLE 1, OPEN 3 |
| non004 | 27 | 14 | 0 | 13 | CONDITIONAL 26, OPEN 1 |
| non005 | 7 | 0 | 0 | 7 | CONDITIONAL 7 |
| non006 | 15 | 13 | 1 | 1 | CONDITIONAL 9, COUNTEREXAMPLE 6 |
| non007 | 7 | 7 | 0 | 0 | CONDITIONAL 5, COUNTEREXAMPLE 2 |
| non008 | 7 | 7 | 0 | 0 | CONDITIONAL 5, COUNTEREXAMPLE 2 |
| non009 | 25 | 6 | 0 | 19 | CONDITIONAL 18, COUNTEREXAMPLE 1, NOT_PORTED 1, OPEN 5 |
| non010 | 25 | 4 | 0 | 21 | CONDITIONAL 17, EXTERNAL 1, OPEN 7 |
| non011 | 14 | 10 | 0 | 4 | CONDITIONAL 11, COUNTEREXAMPLE 2, NOT_PORTED 1 |
| non012 | 16 | 10 | 0 | 6 | CONDITIONAL 14, COUNTEREXAMPLE 2 |
| non013 | 18 | 4 | 0 | 14 | CONDITIONAL 15, COUNTEREXAMPLE 3 |
| non014 | 33 | 6 | 0 | 27 | CONDITIONAL 28, EXTERNAL 1, OPEN 4 |
| non015 | 14 | 6 | 0 | 8 | CONDITIONAL 12, EXTERNAL 1, NOT_PORTED 1 |
| non016 | 18 | 5 | 0 | 13 | CONDITIONAL 15, OPEN 3 |
| pfp-misc | 2 | 0 | 0 | 2 | NOT_PORTED 2 |

Totals: 708 rows.  Relationship × formalization:
CONDITIONAL 488 (kernel 140, owned-external 6, none 342);
EXTERNAL 66 (kernel 10, none 56); NOT_PORTED 65 (kernel 4,
none 61); OPEN 41 (kernel 3, none 38); COUNTEREXAMPLE 40
(kernel 25, none 15); EXACT 7 (owned-external 7);
GENERALIZATION 1 (kernel 1).  Depth: ledger+paper 329,
ledger+monograph 268, full-body 89, ledger(stub)+paper 20,
listing+manifest 2.  No row lacks a disposition (validator
PASS + self-test PASS, piece 10).  Piece coverage: 1 core
012/013/non010 sorts; 2 014; 3 016; 4 015+non004; 5
003/004/non011; 6 non010/012–016; 7 pfp001/002+non001–003/009;
8 non006–008; 9 018+operads; 10 017/020/021+publication/tools.
Units with no kernel-bound rows (pfp000/005–011/019, non005)
are inventory-complete with CONDITIONAL/NOT_PORTED/OPEN
dispositions — guide/empirical/harness/frontier prose, not
unexamined gaps.

### Open carried (exact missing hypotheses)

AF-07 federation: common adapter + per-encoding factorization
proof.  AF-08 MAJOR-3: comparison-cell/pentagon/unit/naturality
data.  AF-09: C4 verifier soundness itself.  PL-027-1 gate
counterfeit catalog.  016 Appendix S adversarial/stochastic
model; Source-25 native bindings.  01A3 representative
construction, 01A5 coarsest partition, 01A6 minimum
cardinality owner recovery.  non004 H² promotion (C15).
Identifier/anchor authenticity (who mints IDs, anchor custody).
DetectorAdequacy PL-014-2.  Licence discrepancies: 018 package
missing LICENSE-CODE vs collection README; operads folder no
licence file; OP-18 prototype unspecified + cited path absent.
OP-18 prototype/live convention call (Jeremy's).

### Promotion decision package (options, not executed)

1. **Rebase onto current main — DONE 2026-12-13** (merge-main
   via update_pull_request_branch, base 6205e723, clean).
   CI re-verification on new base: see RECEIPT wiring pass.
2. **Wire into Aleph.lean — DONE 2026-12-13** (10 import lines;
   no lakefile change, Aleph lib roots=["Aleph"]). 4.33.0 pin
   reconciled: OperadicInterface lemma renames, ChannelsFrontier
   Packet/Edge collision renames; joint import + isolated build
   pass both toolchains; axiom footprints identical both.
   Full aggregate build/import-boundary: CI route job evidence,
   local full-tree run fenced (no checkout).
3. **Module-by-module promotion homes**: ProposalFidelityCore
   near ProposalAdmissionBridge; ReentryScopeFuel new module
   (no owner); FutureFaithfulCompression beside
   ObservationalAdequacy; Gluing beside JointReports/
   IntegerCochains; DetectorCustody near DetectorAdmissionLemmas;
   AuthorityFirewall near AuthIncompleteness (grant extension
   labelled imported — consider dropping on promotion);
   FiniteObstruction beside CyclePeriod/IntegerCochains;
   Diagnostics beside FiniteObstruction; OperadicInterface as
   Aleph-side OP-18 interface spec (licence call first);
   ChannelsFrontier near ProposalAdmissionBridge.  Alternative:
   keep all ten Discovery/Pfp-local as a checked annex.
   Consequence of promotion: declaration-owner registry and
   import closure must be updated; duplicate-owner risk if
   canonical owners move meanwhile.
4. **Merge as-is without wiring**: preserves checked annex,
   aggregate integration remains unverified — explicitly the
   weakest option.

### Cross-PR consolidation note (prepared, not executed)

PR #1275 (COGOPS) and PR #1276 (Pfp) share the kernel
x ~_F y iff forall f in F, f(x) = f(y); a report must refine
this equivalence to retain the observations F represents.
Correspondences: FutureEquiv (1275) / FutureEq +
futureProfile (1276 FutureFaithfulCompression);
SummaryDecidesAll / Stable + Faithful; profile counting
capacity / future-profile quotient coarsest faithful;
priced refinement / cost-sensitive faithful compression;
warrant-mandate admission / authority firewall.  Pfp supplies
the dynamic specialization (transitions, enablement, labels,
accumulated costs); COGOPS supplies quantitative capacity
and pricing.  Canonical promotion should consolidate one
future-equivalence definition rather than preserve two
systems: options (a) canonical home beside
ObservationalAdequacy with both PRs' results restated as
specializations, (b) new shared Discovery module imported by
both annexes, (c) keep annexes separate with a proved
translation theorem.  No code consolidation in PR #1276;
decision is Jeremy's at promotion.
