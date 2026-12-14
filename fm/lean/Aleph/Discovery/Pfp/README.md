# Discovery/Pfp — Proposal Fidelity Protocol expansion, pieces 1–10

See the [numbered owners](../OWNERS.tsv) and [current review and replay](../README.md). Earlier build results and placement plans below describe their original revisions.

AuthorityEffect: None. Base: `main` at
`cf80c893245e0de65906f4d519d406d766444569`. Additive only under
`fm/lean/Aleph/Discovery/Pfp/`; manuscripts untouched; no merge.

Piece 1 was the full map plus the foundational finite-core slice.
Piece 2 is fetch-repair (all previously unfetched paper/monograph
bodies fetched sequentially, ledger upgraded and corrected) plus
the 014 re-entry/scope/fuel finite core.  Piece 3 is the 016
future-faithful compression finite core and settles the ledger's
GENERALIZATION row against Discovery adequacy.  Piece 4 is the
015 + non004 local-to-global gluing finite core (assignment
gluing, disagreement checker, scalar descent curvature, Bell
marginal obstruction).  Piece 5 is the 003 + 004 + non011
detectors/custody finite core (calibration coverage/sharpness,
detector composition, identity-bound receipts settling
ScopedChecker binding, custody chain tamper classes,
subset-verification blindness, witness gate).  Piece 6 is the
non010 + non012–016 authority series finite core (seven guards,
role non-impersonation/refusal pipeline, maximal sound descent
adjunction, finite NGD counts, eight-gate stack with necessity-as-
policy/sufficiency-refused, terminal selector, anomalon boundary,
plus a labelled imported grant extension — the papers state no
delegation/revocation calculus).

| File | Contents |
|---|---|
| `CLAIM_LEDGER.tsv` | 708 statement-level rows across all of `atlas/papers/008_proposal_fidelity_protocol/` (pfp 000–021 + publication/tools, operads, non_pfp 001–016). Relationship and verification status are separate fields. Piece 2: 573 depth upgrades, 26 rows added, 20 stub-ledger rows reclassified, 4 named corrections; piece 1.1: canonical claim IDs + validator, PFP-SHAPE-01A split into 6 atomic rows, formalization record fields. |
| `ProposalFidelityCore.lean` | Piece-1 kernel-checked finite core (Lean 4.35.0, core-only): terminal-sort separation, partial-step pipeline preservation + violation scan, receipt scope, host-acceptance soundness, authorization countermodels. 20 theorems (piece 1.1: violatesOn_iff, clean-scan coverage, ScopedChecker, authorization projection). |
| `ReentryScopeFuel.lean` | Piece-2 kernel-checked finite core (014): backward/forward composition, recovery law, shared-fuel bound, soundness≠coverage, antibody transfer, certificate binding (stale parent / changed task / fuel reset refused). 27 theorems; imports `ProposalFidelityCore`. |
| `controls/test_proposal_fidelity_core.py` | Exact Python controls, piece 1: 1,717 checks by class (exhaustive 1,486 / oracle 216 / witness 11 / boundary 4). |
| `controls/test_reentry_scope_fuel.py` | Exact Python controls, piece 2: 182,845 checks by class (exhaustive 182,832 / witness 13; `Fraction` charges, no floats). |
| `FutureFaithfulCompression.lean` | Piece-3 kernel-checked finite core (016): exact-quotient fibre conditions (necessity; sufficiency from supplied section), word legality/cost and resolution-cost preservation, future profile = coarsest faithful compression, signature splitting (stabilization conditional), horizon/class countermodels, adequacy bridge. 44 theorems; imports `ProposalFidelityCore`. |
| `controls/test_future_faithful_compression.py` | Exact Python controls, piece 3: 11,598,514 checks by class (exhaustive 10,812,040 / oracle 786,434 / witness 30 / boundary 10; `Fraction` costs, no floats). |
| `Gluing.lean` | Piece-4 kernel-checked finite core (015+non004): pairwise-agreement gluing iff, uniqueness on covered variables, uncovered/empty-domain boundaries, three-cycle local-green/global-red, disagreement checker, refinement monotonicity, report-level gauge gluing, scalar curvature/flatness/diamond completion, `d1 d0 = K`, `δ2 K = 0`, payload packet, Bell marginal obstruction. 53 theorems; standalone (no Pfp imports). |
| `controls/test_gluing.py` | Exact Python controls, piece 4: 1,073,126 checks by class (exhaustive 1,066,604 / oracle 6,501 / witness 12 / boundary 9; integers/`Fraction`, no floats). |
| `DetectorCustody.lean` | Piece-5 kernel-checked finite core (003/004/non011): calibration completeness + omitted-class sharpness, detector sound/complete composition, bound receipts + BoundChecker identity binding, custody chain (detected vs undetectable tamper), subset-verify blindness, rehash-vs-anchor, fail-closed gate. 47 theorems; imports `ProposalFidelityCore`. |
| `controls/test_detector_custody.py` | Exact Python controls, piece 5: 10,694 checks by class (exhaustive 8,774 / oracle 1,898 / witness 19 / boundary 3; integers/`Fraction`, no floats). |
| `AuthorityFirewall.lean` | Piece-6 kernel-checked finite core (non010/012–016): seven guards + asserted-guard countermodel, role/failure bijection, refusal pipeline, descent adjunction/exactness/mixed-fibre/composition/conjunction/empty-fibre, finite NGD counts, eight-gate stack, selector/plenitude, boundary lift/roles, imported grant attenuation/revocation extension (no source row). 72 theorems; imports ProposalFidelityCore + DetectorCustody. |
| `controls/test_authority_firewall.py` | Exact Python controls, piece 6: 3,952 checks by class (exhaustive 3,152 / oracle 769 / witness 16 / boundary 15; integers/`Fraction`, no floats). |
| `FiniteObstruction.lean` | Piece-7 kernel-checked finite core (pfp001/002, non001–003/009): edge-list cost/pairing, weak duality, certificate Φ, exactness iff attained zero, gauge-shift invariance, cycle lower bound/attainment, NSP split uniqueness, dyadic descent, signed gauge parity/path, stoquastic flip, pairing, aggregation monotonicity, plaquette/degree/tolerance/collapsing-detector, Φ distinct from curvature/width. 55 theorems, no Classical.choice; standalone. |
| `controls/test_finite_obstruction.py` | Exact Python controls, piece 7: 671,582 checks by class (exhaustive 626,734 / oracle 44,780 / witness 57 / boundary 11; integers/`Fraction`, no floats). |
| `Diagnostics.lean` | Piece-8 kernel-checked finite core (non006–008): ratio/ε-ratio conventions, Prop 4.1 label independence, continuation-stable equivalence largest (Thm 6.1), local≠global exactness, deletion blindness, tolerance ranking, observer quotient-vs-raw estimates, transfer/unobserved blindness, cumulative tolerance. 60 theorems, no Classical.choice; standalone. |
| `controls/test_diagnostics.py` | Exact Python controls, piece 8: 20,628 checks by class (exhaustive 16,115 / oracle 4,479 / witness 29 / boundary 5; integers/`Fraction`, no floats). |
| `OperadicInterface.lean` | Piece-9 kernel-checked finite core (018 + operads): port erasure/refinement order, base-vs-exact checker disagreement (swap, Audit boundary, settled-code and facet-order splits), structural identity, signature plugging + graft checker, quotient-not-strict, slice/residual, match≠fidelity, admission vs discovery/compilation, C/R/E/I/M/T trace + disposition. 66 theorems, no Classical.choice; imports `ProposalFidelityCore`. Licence gate in OWNER_RECOVERY.md; C₁₀ kernel EXTERNAL, not duplicated. |
| `controls/test_operadic_interface.py` | Exact Python controls, piece 9: 102,085 checks by class (exhaustive 84,762 / oracle 17,295 / witness 8 / boundary 20; integers/`Fraction`, no floats). |
| `controls/validate_claim_ledger.py` | Ledger schema validator + self-test (duplicate-ID / missing-locator / old-schema fixtures must fail). |
| `OWNER_RECOVERY.md` | Canonical owners recovered before building; piece-2 statement-level diffs vs name-only owners. |
| `PLACEMENT.md` | Where each claim group fits into Aleph, priced Terms, non-establishments, ordered queue. |
| `RECEIPT.md` | Commands, versions, what passed, what was not run, fences, open obligations. |

Piece 7 is the finite obstruction calculus (pfp001/002 +
non001–003/009): scaled-integer Φ as least attained cost, weak
duality/certificate optimality, cycle formula, NSP uniqueness,
signed-gauge parity, aggregation passivity, degree separation,
and Φ-vs-curvature/Bell/width separations.

Piece 8 is selection/control diagnostics (non006–008):
diagnostic-trace policy, ε-ratio masking, continuation-stable
equivalence, deletion blindness, tolerance ranking, observer
quotient-vs-raw coordinate estimates.  These are obstruction
diagnostics, not statistical classifier diagnostics; no
sensitivity/specificity/base-rate claims are stated in the
sources.

Piece 9 is the operadic interface (018 + operads paper),
licence gate first: abstract port/checker/plugging/admission/
trace residue formalized from scratch; the C₁₀/OP-18 kernel
stays EXTERNAL and unduplicated.

Piece 10 closes the queue (017 channels, 020 frontier residue,
021 workflow DAG, publication/tools depth closure).  The 008
corpus disposition is complete in `PLACEMENT.md`: every unit
pfp 000–021, operads, non_pfp 001–016, publication/tools has a
ledger disposition; no row lacks relationship/formalization
status.  The numbered modules are now imported by Aleph.lean. Open-carried items and
a fresh aggregate Lean replay remain separate obligations.

| `ChannelsFrontier.lean` | Piece-10 kernel-checked finite core (017/020/021): channel-independent soundness, metadata-leak/vacuous countermodels, registered-unexecuted refusal, status-label vs certificate, identity-prefix action/defect invariance, tolerance verdicts, workflow ranking/stage-trace/terminal absorption. 49 theorems, no Classical.choice; standalone. |
| `controls/test_channels_frontier.py` | Exact Python controls, piece 10: 996 checks by class (exhaustive 772 / oracle 184 / witness 15 / boundary 25; integers/Fraction, no floats). |

## Final totals (recomputed from ledger/modules, piece 10)

Ledger 708 rows; relationship CONDITIONAL 488, EXTERNAL 66,
NOT_PORTED 65, OPEN 41, COUNTEREXAMPLE 40, EXACT 7,
GENERALIZATION 1.  Formalization kernel-checked 183
(EXACT 36, SPECIALIZATION 12, PARTIAL 135), owned-external 13
(EXACT 7, PARTIAL 6), none 512.  Ten Pfp modules, 493
kernel-checked theorems (core-only, both 4.33.0 pin and
4.35.0, identical footprints; review remediation included):
259 axiom-free, 127 propext-only, 3 Quot.sound-only, 81
propext+Quot.sound, 23 propext+Classical.choice+Quot.sound
(all 23 in piece 3, via core Rat lemmas), no sorryAx.
Controls across pieces 1–10: 13,666,139 checks by class
(exhaustive 12,803,195 / oracle 862,556 / witness 203 /
boundary 92), exact arithmetic, no floats.
