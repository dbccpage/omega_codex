# PR #1513 final integration repair receipt

Head: `f8f2b630` (current commit verified for this receipt; prior repair head
`770d8510`, base `main` `e47dfa4f` as recorded in the common-core audit).
`AuthorityEffect: None`. Nothing in this receipt authorizes merge, deletion,
or retirement; those stay with the repository owner.

## Verification census (recomputed at f8f2b630 stage)

- Runner: `bash experiments/common_core_controls/run_controls.sh` exit 0,
  pinned Lean 4.33.0 (d8b18978), LEAN/AXIOM_AUDIT/PYTHON exits 0, 50 theorems
  audited, axioms only {propext, Quot.sound}, no sorryAx/Classical.choice;
  Python 64 pairs, 120 replay traces. Adversarial probing found 5 fail-open
  holes in the original runner (private/indented/attr-prefixed theorem audit
  evasion, empty files, broken unauthorized-axiom parser); repaired runner
  staged, positive exit 0, all 15 negative cases exit 1.
- Axiom audit exhaustive: AdversarialControls 50/50 sorryAx 0 unauthorized 0
  Classical 0 (41 axiom-free); AlephOwnerControls 7/7 sorryAx 0, sole
  Classical.choice in owner_decoder_of_fiber_const (Prop existential, not
  executable extraction), mirror-closure fence.
- Census: 003 14 thm, 004 13, 005 12, AdversarialControls 50,
  AlephOwnerControls 7.
- Lake: root lakefile.toml exists at head (prior 'no root lakefile' claim
  corrected); staged registration adds 4 libs (003/004/005/controls), no
  needs, not defaultTargets. Mini-project shape test: controls + 003 build
  exit 0; 004/005 exit 1 only from renamed owners absent in Dec-13 mirror;
  exact-tree lake build owed.
- pr-fast run 50254683846: base-reproducible stale workflow paths
  (anomalon...pr_fast_gate module absent at root; omega_engine/crates_rs
  absent), workflow blob identical base/head/main, logs fenced (403).

## Controls and their fences

- `run_controls.sh` is fail-closed and references `AdversarialControls.lean`
  only. `tracesUpTo2` includes the empty trace (13 traces, length <= 2 over
  {0,1,2}).
- Standalone `AdversarialControls.lean`/`controls.py` are independent
  reference models, labelled as such; they do **not** exercise canonical
  Aleph implementations. In particular `exhausted_pool_no_repair`/
  `pool_no_repair` and the `refusedBudget`/`poolRefused` verdict separation
  are reference-model results, not canonical-owner results.
- `AlephOwnerControls.lean` is import-based, exercising canonical owners
  (`FiberDescent` obstruction checker / `factors_of_fiberConstant` / joint
  refinement, `TaskBoundReplay` replay receipt + checked budget refusal),
  with no shadow definitions. Verified against local mirror oleans only (census above).
- Repository-integrated build: root lakefile registration staged (see census);
  exact-tree lake build of the four targets and exact-tree CI owed. PR compile
  receipts for the 003/004/005 modules remain supplied, not recomputed here.
- Ownership: `Bij`/`DiffObs`/`PresIso` canonical owner is Aleph
  `FamilyClosureNaturality`, `Pres` is `PresentationIdentity`, transport is
  `PresentationTransport`; local compatibility definitions are retained with
  explicit fences, delete-and-import owed (no shims as a landing state).
- Extractor: none in Aleph (`obstructionIn` is a Bool checker with Prop
  soundness only); executable extraction of an obstruction pair/`Cert`
  remains open and UNSUPPORTED in the DAG.

## Common-core DAG verification (Slice C)

`experiments/common_core_003_005.md` was checked node by node and repaired
with an explicit "Seven distinctions, kept separate" section plus a
pool-exhaustion line in the graph. The seven notions are now distinguished
in the document itself:

1. Independently declared protected demand — supplied input, no canonical
   protected demand, kernel-to-demand UNSUPPORTED.
2. Retained distinctions — witnessed vs separating vs faithful kept as three
   notions; transport conditional on invertible commuting change; criterion
   retention conditional on exact roundtrip.
3. Descent obstruction — not-`FiberConstant`, witnessed `O` pair, and
   not-`Factors` as related but distinct nodes; failure of total decoding
   alone is not an obstruction (empty-source boundary).
4. Admissible repair — admission of a side record is a supplied hypothesis;
   adjoining the demand itself is trivial/vacuous; no owner decides
   admissibility or cost; no refinement-or-refusal dichotomy.
5. Exhaustion of a declared repair pool — pool-relative only (reference-model
   control; `TaskBoundReplay.checked_pool_refusal` owner-referenced only);
   does not conclude no repair outside the pool or not-`Factors` in general.
6. Budget refusal — `refusedBudget` verdict carrying no information about
   the target, distinct from `refuted`/`supported`/`poolRefused`/
   impossibility.
7. Certificate replay — supplied `ProofCertificate` to `checkProof`/`replay`
   to `Derivable`; `Obstruction.Cert`/`CheckedTrace`/`ProofCertificate`
   distinct; independent replay UNSUPPORTED.

Cross-cutting: classical existence is not executable extraction (subtype/total
decoders via `Classical.choose`/`[Nonempty Q]`, realized-fiber decoder
choice-free; finite checker is not an extractor), and replay is not authority
(replay-to-authorization UNSUPPORTED).

## Claim-ledger verification (Slice C spot-check)

- **CEC-17 is `UNSUPPORTED / OUT_OF_SCOPE`, not `REFUTED`** (005 ledger):
  "absence of a derivation is not a counterexample; every result is a finite
  statement on a declared synthetic carrier and establishes no claim about
  general intelligence, consciousness, alignment, or autonomous authority."
  No ledger row in 004 or 005 is classified `REFUTED`; `REFUTED` appears
  only in the status-label definitions.
- CEC-15 (correction) is fenced as trivial adjunction; CEC-16 keeps
  `refusedBudget` distinct from `refuted` and `supported`; CEC-10's boundary
  states demo replay only, independent replay not established, despite its
  title.
- CEC-05 carries an explicit downgrade (cited declarations absent from
  `CecWitnesses.lean`; finite subclaims proved, custody/authority
  UNVERIFIED) — the compound row must not be read as unqualified PROVED.
- 004: completing-extension existence and cohomological/irreducibility
  readings are `CONJECTURE` (fenced), DOWN-application claims `UNVERIFIED`;
  joint-report adequacy is constancy on joint fibers, strictly weaker than
  constancy on each report's fibers separately, and
  `correction_after_obstruction` is trivial adjunction, not substantive
  repair (ledger correction note).

## What this receipt does not establish

Exact-tree lake build / CI at final head;
exact-tree or aggregate builds; empirical claims in the three papers;
owners not fetched for the audit (listed in the common-core document);
any cognitive, alignment, or authority reading of the graph.
`AuthorityEffect: None`.
