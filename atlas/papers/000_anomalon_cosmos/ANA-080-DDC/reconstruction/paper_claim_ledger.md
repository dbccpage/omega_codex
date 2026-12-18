# Claim Ledger — DDC Reconstruction Zero

**Companion to:** `paper.md` (reconstruction version; intended destination
`reconstruction/paper_claim_ledger.md` inside ANA-080-DDC — see paper §0.1).
Does **not** overwrite the historical `paper_claim_ledger.md`.
**AuthorityEffect:** None. **Pushed:** no.

Status vocabulary (paper §0.2): `DEFINITION`, `DERIVED-FINITE`,
`DESTINATION`, `OBLIGATION`, `TERM`, `SUPPLIED-HISTORICAL`,
`REFUTED-AS-STATED`. Relationship (what a claim corresponds to
historically) and verification status are separate columns; an exact
intended correspondence does not promote verification. Evidence class is
one of: definition, proof in paper, finite exhaustive check, supplied
assertion, none yet. No claim in this ledger is kernel-checked.

| ID | Claim (short form) | Paper § | Status | Evidence class | Historical relationship | Does not establish |
|---|---|---|---|---|---|---|
| DDC-001 | No container/metric/cochain primitive; all three are destinations | §0 | DEFINITION | definition | Inverts historical §§3,6 starting furniture | That recovery (Stages 5–6) succeeds |
| DDC-002 | Rename trio staged byte-identical in this PR (not landed at head 3deaf5d7); reconstruction trio under `reconstruction/`, historical files untouched | §0.1 | SUPPLIED-HISTORICAL | verified fetch head 3deaf5d7, SHA-256 match RESERVOIR_INVENTORY.md | ANA-080-DDC rename | Old-name deletions / inbound-reference search (still owed historically) |
| DDC-003 | Epistemic labels; compound claim takes weakest part | §0.2 | DEFINITION | definition | New; replaces historical type tags | Any claim's truth |
| DDC-004 | Stage 0 primitives: reports, demands, verdicts; finite presentation is bookkeeping, not container | §1 | DEFINITION | definition | New foundation under historical §1 | Distance, topology, semantics of demands |
| DDC-005 | Two-reports obstruction: `p(x)=p(y)`, `q(x)≠q(y)`; resolutions are refine-report or change-world | §1 | DERIVED-FINITE | proof in paper (Thm 1 closes the third shape) | Two-reports obstruction (atlas 000) | That either resolution is available/affordable |
| DDC-006 | Erasure = post-processing `g∘p`; kernel only grows | §2 | DEFINITION | definition | Descent `D` minus its ledger (historical §4) | Loss accounting (Stage 7) |
| DDC-007 | Repair = new distinctions separating a collapsed `q`-separated pair; not computable from `p` output alone | §2 | DEFINITION | definition + Thm 1 | Exact Repair `E` (historical §4) | Repair existence, cost, choice among refinements |
| DDC-008 | Thm 1(1): no decoder through a collision | §3 | DERIVED-FINITE | proof in paper; finite exhaustive check `check_repair_erasure.py` (729 pairs, n=3) | Report-factorisation / collision-blocks-decoder | Infinite or approximate decoding |
| DDC-009 | Thm 1(2): erasure cannot repair, for every post-processing `g` | §3 | DERIVED-FINITE | proof in paper; 10,692 erasure cases in finite check | New as stated; fences historical `E`/`D` confusion | That declared new distinctions are legitimate (that's `C`/`Λ` pricing) |
| DDC-010 | Thm 1(3): decoder exists iff `p` is `q`-compatible | §3 | DERIVED-FINITE | proof in paper; finite exhaustive check | New exact form of repair success | Uniqueness/canonicity of decoder or refinement |
| DDC-011 | "Repair by transforming report output alone" is false under genuine collision | §3 Cor. | REFUTED-AS-STATED | proof (Thm 1(2)) | Falsifier for mislabelled `E` | That any given system mislabels (case-by-case) |
| DDC-012 | Declared comparisons/faces only; undeclared pair has no edge value (not zero) | §4 | DEFINITION | definition | Adapter-conditionality (historical §3) | Any graph/complex structure |
| DDC-013 | `Γ2` verdict: some declared face sum ≠ 0 (local closure defect) | §4 | DEFINITION | definition | `Γ2` (historical §6), magnitude removed | `Γ2` magnitude or monotonicity (Stage 6) |
| DDC-014 | `Φ1` verdict: no potential exactly repairs `ω` (global survivor) | §4 | DEFINITION | definition | `Φ1` (historical §6), magnitude removed | `Φ1` magnitude; cycle-sum equivalence (DDC-016) |
| DDC-015 | `Φ1=0 ⇒ Γ2=0`; converse fails (3-cycle `(1,1,1)`, no declared face: verdicts `(≠0,0)`) | §4 | DERIVED-FINITE | proof in paper (telescoping + witness) | Local-green/global-red demo; exact `(Φ1,Γ2)=(3,0)` example with magnitude demoted | Stability under adding faces/comparisons (false in general, §4) |
| DDC-016 | `Φ1≠0` ⟺ some cycle sum ≠ 0 on finite declared comparisons | §4 | DESTINATION | none yet (propagation argument owed to Stage 5) | `ker d1 / im d0` bookkeeping | — until Stage 5 writes it |
| DDC-017 | Trichotomy `ExactClass` / `ActiveClosureFailure` / `ClosedResidual` with precedence `(≠0,≠0) → ActiveClosureFailure` | §5 | DESTINATION (precedence rule itself DEFINITION) | supplied routing + Stage-2 verdicts | Historical §6 diagnostic classes | Termination of routing; `E`/`Λ` availability |
| DDC-018 | §6 coordinate assignment adopted; historical §23.1 FSM swaps `Φ1`/`Γ2` and must not be coded literally | §5 | SUPPLIED-HISTORICAL | supplied assertion (paper-semantics review 2026-12-16) | Historical §§6 vs 23.1 inconsistency | Corrected FSM (Stage 4) |
| DDC-019 | Axis split: diagnostic ≠ terminal ≠ extension ≠ authority; `ExactClass` ≠ true | §5 | DEFINITION | definition | Historical §6 invariant | Any authority grant, ever |
| DDC-020 | Alphabet `{E,R,C,I,Λ,D,M,T}` as forced roles, per-letter derivation status table | §6 | DESTINATION (C, E roles DERIVED-FINITE; R, M, Λ, D DESTINATION; I, T OBLIGATION) | mixed — weakest part governs | Historical §§1,4 alphabet | Alphabet completeness; successor rules |
| DDC-021 | No `P` letter; `CP` unparseable; `UnknownLetter` is Rust-owner parser name, not paper semantics | §6 | SUPPLIED-HISTORICAL | supplied assertion | Rust tape-rule owner | Parser behaviour in any implementation |
| DDC-022 | After-`M` set `{C,Λ,T}`, `T` absorbing, empty-tape refusal: adopted-or-derived in Stage 4, not Stage-2 facts; empty-tape refusal tensions identity tape `ε_s` | §6 | SUPPLIED-HISTORICAL | supplied assertion | Rust owner vs historical paper (OE010-03, §7) | Which resolution Stage 4 picks |
| DDC-023 | Stage 3: receipts, partial tape composition, replay checker re-deriving verdicts | §7 | OBLIGATION | none yet | Historical §§5,16; candidate normal forms as fixtures | Normal-form theorem (Stage 9) |
| DDC-024 | Stage 4: alphabet typing, successor rules, corrected FSM, intake vs in-tape refusals | §7 | OBLIGATION | none yet | Historical §7 candidate laws; §23 FSM | Alphabet completeness (Stage 9) |
| DDC-025 | Stage 5: construct `C^0,C^1,C^2,d0,d1` from declared structure; prove `d1∘d0=0`; Hodge only under declared inner product | §7 | OBLIGATION (Hodge split TERM-priced) | none yet | Historical §3, OE010-01 (`[INTERPRETIVE]` there) | Metric magnitudes (Stage 6) |
| DDC-026 | Stage 6: observer/norm magnitudes for `Φ1,Γ2`; `E` monotonicity; detector adequacy + collapse tests; progress guard | §7 | OBLIGATION | none yet | Historical §§15,19,23.3 | Cross-detector comparisons |
| DDC-027 | Stage 7: LCE licensing for `Λ`; loss ledger for `D`; deformation admissibility (Maurer–Cartan form to re-derive) | §7 | OBLIGATION | none yet | Historical §§7,16; OE010-05 | Lift minimality (historical open list) |
| DDC-028 | Stage 8: `I` requires verifiable receipt; `AuthorityEffect: None` everywhere; shape-complete ≠ verified | §7 | OBLIGATION | none yet | Historical §7; OE010-04 | External authority routes (outside DDC by definition) |
| DDC-029 | Stage 9: trace equivalence, normal forms, alphabet completeness, composition laws | §7 | OBLIGATION | none yet | Historical §16 (equivalence undefined there) | Universal completeness unless proved here |
| DDC-030 | Stage 10: analytic/external lifts only via Terms table; adapters fenced non-core; ledger or retire historical body-only OE010-14…17 | §7 | OBLIGATION / TERM | none yet | Historical §§18–23; ledger/body mismatch | Any continuum/QM claim without its Terms row |
| DDC-031 | Nonclaims: no discreteness-of-reality, QM, continuum, consciousness, semantic-truth, or authority claim at any stage | §0 | SUPPLIED-HISTORICAL | supplied assertion, retained | Historical §0 nonclaims | — |

## Coverage and gaps (honest fences)

- **Historical claims not yet mapped:** OE010-02 (RuntimeStep binding),
  OE010-06 (trajectory recorder), OE010-07 (projection-context
  congruence), OE010-08 (worked integral example; historical floats
  45.0/50.0 are supplied values, exact value 50 to be recomputed if
  retained), OE010-09…13 (bound historically to an absent `docs/` file),
  OE010-14…17 (body-only; see DDC-030). None is silently dropped: each
  is owed a row — recovered, retired, or carried as open — by the stage
  that touches it (Stages 3, 7, 9, 10 respectively). Until then this
  ledger's coverage of the historical paper is partial and says so.
- **Counts:** 31 claims — DEFINITION 9, DERIVED-FINITE 5,
  REFUTED-AS-STATED 1, DESTINATION 3, OBLIGATION 8 (one shared with
  TERM), SUPPLIED-HISTORICAL 5. Recounted from the table above at draft
  time; recount again before citing after any edit.
- **Verification actually run for this draft:**
  `python3 check_repair_erasure.py` → `OK pairs=729 erasure_cases=10692
  controls=2` (exact integers, no floats). No Lean, no Rust, no repo
  fetch was run for this slice; DDC-002, DDC-018, DDC-021, DDC-022 rest
  on supplied project record and are labelled accordingly.
