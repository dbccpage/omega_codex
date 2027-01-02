# ANA-054-OPERADS — Operads: One Kernel-Checked Kernel, Several Fenced Namesakes

**AuthorityEffect:** None.
**Status:** v0.1.0 (initial population of the ANA-054 scaffold; the four scaffold files were 0 bytes at both the pin and live main — owners census §3.1).
**Base commit for all censuses cited:** `9b3d51bf65e3898bcbc21edf6162d2fdccd7a4d6` (`dbccpage/omega_codex`, live main at census time).
**Evidence classes used in this paper:** `kernel-checked Lean` / `Rust test` / `finite check` / `prose-only` / `supplied`. Every numbered claim appears in `paper_claim_ledger.md` with its evidence class and a does-not-establish line. Claims about a tree whose content census is incomplete are marked with that tree's census status, never upgraded.

---

## 1. What this paper is, and what it refuses to be

The estate uses the word "operad" for at least four different structures, in at least
five source trees, in three languages. They are not the same structure, they do not
share types, and no existing artefact binds them to one another (owners census Gap 9).
This paper does three things:

1. It states **which convention the ANA-054 foundational layer follows** (§3): the
   concrete planar coloured kernel formalized in Lean in the Moscow Operads modules —
   the only operad material in the estate whose laws are kernel-checked.
2. It **presents the conflicting conventions without resolving them silently** (§2):
   each namesake is described in its own terms, fenced, and assigned an evidence class.
3. It records, per source, **what each tree actually contributes** (§§5–9), including
   the trees whose contribution is a disciplined *refusal* to claim an operad.

This paper does **not** state an abstract operad definition in Lean, because none
exists in the estate (owners census Gap 1). It does not claim the Moscow kernel is an
instance of an abstract definition, because there is no abstract definition for it to
be an instance of. It does not merge, quotient, or identify any two of the
implementations below; where a source itself concedes non-equivalence (Tree 1's
`OWNERSHIP.md`), the concession is quoted, not repaired.

## 2. The definition landscape — conflicts presented, not resolved

### 2.1 The Moscow Lean kernel: concrete, planar, coloured, kernel-checked

`fm/lean/OmegaEngine/Moscow/Operads/` (6 modules + barrel, 4,416 lines, **332
column-0 declarations**; the inherited figure "366 declarations" is irreproducible
under either the column-0 (332) or any-indentation (398) convention and is not used —
ANA054-C02) defines **one concrete construction**, not an abstract operad:

- `Colours.lean`: a fixed finite colour type `Colour` with `allColours_length = 10`
  and `allColours_nodup`, both kernel-checked; `Polarity`, `ResidualEffect`,
  `Terms` with `terms_combine_assoc`, and a `Receipt` type with
  `receipt_non_authority`.
- `Planar.lean`: `structure OperadOp` (typed input list, output colour, polarity,
  terms, and a structural `isIdentity : Bool` anti-spoofing field), `PlanarTree`,
  and a **partial** grafting operation `graftAt` with refusal theorems
  (`graftAt_none_of_oob`, `graftAt_none_of_mismatch`), sequential and parallel
  grafting associativity (`graftAt_seq_assoc`, `graftAt_par_assoc`), `composeAt`
  with `composeAt_ok_sound`, and left-unit laws for `normalize`/leaves.
- `Subcolours.lean`: OP-18 subcolours and an erasure construction (`eraseOp`,
  `eraseTree`, `eraseTree_preserves_graftAt`, `refines_iff_erase`).
- `WolandSwarm.lean`: `InputPerm`, a genuine permutation **group** on input lists,
  with `routeInputs` a homomorphism and
  `graftReindexed_equivariant_and_wellTyped` — equivariance of *planar reindexing
  of swarm trees*, not a symmetric-group action on operation sets.
- `AxiomAudit.lean`: 148 `#print axioms` commands; its header claims at most
  `propext`/`Quot.sound`, zero `sorryAx`, zero custom axioms. That claim is
  **recorded in source, not re-run by the censuses** (no build was performed).

What this kernel is **not**: there is no `Operad` structure or class, no total
composition γ, no standalone partial-composition family ∘ᵢ with its own laws, no
symmetric operad (the word "symmetric" occurs 0 times in the six files), no free
operad, no algebra over an operad, no cooperad/Koszul/bar–cobar material, and no
named classical operad (As, Com, Lie, Eₙ) constructed. A large share of the 332
declarations is application overlay (anti-op screening, Treg supervision at
τ = 2/5 with exact-rational boundary theorems, swarm machinery), not operad
foundations. Evidence class: `kernel-checked Lean` for the declarations as
typechecked by their landing PRs; this paper's censuses performed text census
only, no build.

### 2.2 The government contract definition: symmetric, contract-shaped, ShapeOnly

`omega_engine_government/contracts/contracts_oe/mathematics/operad_theory/operad.contract.yaml`
(the only operad file in Trees 5–6) states the classical symmetric operad
`P = {P(n), γ, η, Σ}` in a symmetric monoidal category V: total composition γ,
unit η, Σₙ actions, with associativity, unitality, and equivariance as required
laws, four negative tests, and replay requirements. Its own descriptor fences it:
`status: mathematical_wip`, `evidence_ceiling: ShapeOnly`,
`authority_effect: none`, `proof_obligations: []`, `runtime_enforcement: false`;
Koszul duality, algebras, and modular/cyclic/**colored** operads are explicitly
deferred WIP. Evidence class: `prose-only` (YAML shape statement; no Lean, no
Rust, no proof obligations exist in either government tree).

**Conflict with §2.1, stated plainly:** the contract definition is symmetric,
total, single-sorted (one sequence P(n)), and abstract; the Moscow kernel is
planar, partial (grafting), coloured, and concrete. Neither is a reformulation of
the other. §3 rules which one ANA-054 follows; the contract definition remains
the estate's reference statement of the classical notion and is cited as such,
not implemented by this paper.

### 2.3 Tree 1's Python: a coloured multicategory that calls itself an operad — by its own admission

`omega_engine_operads/` (Tree 1; 4,066 files, Python only — 0 `.lean`, 0 `.rs`)
contains **three incompatible implementations** sharing names:

1. `domain/operad/` (52 files): a "Coloured Planar Non-symmetric Operad" —
   `OperationSignature` over exactly **10 fixed colours** (`State, Proof, Paper,
   Code, Contract, Receipt, Ledger, Diagram, Audit, Post`), partial composition
   `ColouredOperad.partial_compose` (∘ᵢ, 0-indexed slot splice) that computes a
   composite signature **without registering it** — the registry is not closed
   under its own composition (census flag F3). Unit *existence* is enforced
   (`ensure_units`); unit *laws* and associativity are not stated for this
   implementation. Its module docstring claims it "enforces multi-coloured
   operad axioms, unit laws, …" — an overclaim the code does not support
   (flag F5), recorded here as an overclaim, not adopted.
2. `skill_operad/` (286 files): a JSON-backed registry whose `compose()` is a
   **stored composition-table lookup** returning `None` for undeclared triples —
   a *presented* structure, not a computed one. Its own ownership document
   (`skill_operad/_docs/OWNERSHIP.md`) states the correct name and the
   non-equivalence, verbatim in substance: the structure in use is a
   "coloured non-symmetric multicategory (planar / ordered slots)"; "No skill
   is equivariant; symmetric-group scaffolding is unused"; and the two registry
   APIs "have not been quotiented or collapsed." The code nevertheless ships
   reachable symmetric-closure machinery (`permute`, `ensure_symmetric_closure`,
   an orbit engine) that is vacuous on the admitted data (only arity-1
   identities are marked equivariant), and `ensure_units()` writes the unit
   table entries that `validate_units()` then reads back — a circularity the
   tree itself partially fences via `unit_law_evidence()` returning
   `UNAVAILABLE` (flag F4). This paper adopts OWNERSHIP.md's admission as the
   authoritative description of this implementation.
3. `domain/pfp_operad/` (45 files): a polarized triad
   (constructive/interrogative/corrective) whose `partial_compose` is defined
   only for constructive–constructive pairs over plain strings — a
   workflow/patch-proposal structure in operad vocabulary.

Tree 1 also carries vocabulary without the structures: "cohomology degree" and
"obstruction class" are an enum and a string-labelling dataclass (no complex, no
differential, no d² = 0 check); its "HoTT" module is a re-export shim its own
documentation calls "path metaphors." And **the tree does not stand alone**: 255
non-receipt Python files import `omega_engine_operations`, 70 import
`omega_engine_woland`, and `ffi.py` imports `omega_engine_operating_system` —
none in-tree — so no build/test claim about Tree 1 alone is made anywhere in
this paper (flag F1). Evidence class: `prose-only` / `supplied` for its
receipts; `finite check` only for `law_audit.py` (§6.1).

### 2.4 The Rust owners: general theory, computationally held, canon undecided

Per the owners census (§2; figures from 2026-12-25 local heads, existence
tree-verified at live main):

- The `operad` crate at `src/math/operad_theory` (Tree 4, §7) is the general-
  theory owner: `PlanarColoredOperad`, `SymmetricColoredOperad`,
  `OperadVariant`, cooperad/Koszul/bar–cobar modules, little-disks and Eₙ-side
  builders, `OperadAlgebra` — 34 `.rs` files, 83 in-source `#[test]`s plus 49
  integration tests, exact-arithmetic dependencies. Its axioms are enforced by
  constructors and tests, **not proved**, and no Lean statement binds it.
- `src/math/category_theory/operad.rs` (493 lines, 4 tests) is a **second,
  independent** Rust operad definition. Which of the two is canonical is
  undecided in the sources (owners Gap 8); this paper does not decide it —
  that ruling is Jeremy's, and until it lands both are fenced as competing.
- `omega_moscow_operads` (`code/rust/omega_engine/moscow/operads`,
  PolyForm-Noncommercial-1.0.0) is a consolidation/re-export crate whose 7 path
  dependencies all resolve at live main; it re-exports the theory crate's
  operads and adds its own `subcolours` and `woland_swarm_operad` modules.
- Homology (E∞, L∞) and higher-category (dendroidal sets, operadic nerve)
  operad material exists Rust-side only; the ∞-operad side is an explicit
  non-goal of ANA-054 v1 (owners Gap 11).

Evidence class: `Rust test` where test counts are cited; all such figures are
`supplied` from the owners census at Dec 25 heads, not re-run here.

### 2.5 The operator ≠ operad firewall (government contracts, Tree 5)

In `omega_engine_government/contracts/contracts_oe/operators/`, "Operator" is an
Omega Engine **OS runtime** notion: a deterministic, stateless, unary,
single-step typed morphism over admitted state, `AuthorityEffect: None`, subject
to the Phi non-increase law — not an n-ary operation in a collection P(n). The
trees themselves firewall the collision:

- `generator.yaml`, claim `OP-GENERATOR-NO-OPERAD-CLAIM`: "A Generator may emit
  operator-shaped candidates but does not prove operad closure or
  generativity"; its `composition_and_operad_firewall` records
  `closure_claim_status: "not_proven"`, "A generator tape is evidence of
  proposal history, not executable operad composition", "String labels are
  not operators."
- `meta.yaml`: a `composition_firewall` to the same effect, and Lean obligation
  META-L5, "Meta does not prove operator closure or generativity."
- All 24 Lean obligations in Trees 5–6 (CON-L0…L3, GEN-L0…L5, META-L0…L13)
  carry `status: "needed"` — stated nowhere in Lean, proved nowhere. This paper
  registers them as open obligations; it does not discharge any of them.
- The descriptor field `operator_classes` in `operad.contract.yaml` and
  `meta_judgment.contract.yaml` is a governance field
  (`may_support: []`, `must_not_self_assign: true`), not a mathematical class
  of operad operations, and must not be read mathematically.
- The root `os:operator` contract that five Tree 5 files extend is **absent
  from both trees**; Trees 5–6 ground the subclasses and the firewalls, not
  the OS operator definition itself.

ANA-054 adopts this firewall as its own naming law: in this package, "operad"
means §2.1/§2.2 material only; OS operators are never cited as operad
operations, and no composition claim is made for them.

## 3. The ANA-054 convention ruling

**The ANA-054 foundational layer follows the Moscow planar coloured kernel
(§2.1).** Rationale, in one line each:

- It is the only operad material in the estate with kernel-checked laws.
- Its conventions are explicit and finite: fixed colour set, planar/ordered
  inputs, partial grafting composition with stated refusal behaviour.
- Every alternative is either shape-only (§2.2), self-described as a
  multicategory with unquotiented duplicate APIs (§2.3), computationally
  tested but unproved and canon-undecided (§2.4), or content-unestablished
  (§§8–9).

Consequences of the ruling:

- "Operad" in ANA-054's foundational layer means: coloured operations
  (`OperadOp`), planar trees (`PlanarTree`), partial grafting (`graftAt`,
  `composeAt`) with its proved associativity and unit-on-normalize laws, the
  subcolour erasure construction, and planar input reindexing (`InputPerm`).
- The symmetric contract definition (§2.2) is the package's **reference
  definition of the classical notion** and its scope fence: symmetric
  operads, total γ, equivariance axioms, free operads, algebras, Koszul/
  bar–cobar, and named classical examples are **gaps, not claims** (ledger
  §Obligations; owners Gaps 1–7, 11).
- Tree 7's contracts (§9) bind ANA-054 to delegate substitution to the
  existing Rust `omega_operads` owner rather than re-implementing it, and to
  route sequential composition of authority effects through the existing
  `omega_types::authority_lattice` `compose_sequential`, not a new lattice.
- **AuthorityEffect: None throughout this package.** No claim in this paper,
  and no artefact it cites, mints, promotes, or certifies authority.
  Validation, transport, and checking are not authority (Tree 7, §9).

## 4. Licensing fence for reuse

The Rust operad crates cited here carry **PolyForm-Noncommercial-1.0.0**
(explicitly in `omega_moscow_operads`' `Cargo.toml`; via workspace license for
the `src/` crates; via a standalone `LICENSE` file with Required Notice naming
Jeremy H. Carroll for `code/rust/math/operad_theory`). Referencing and
cross-linking them from this package is unproblematic; **copying** their code
into ANA-054 would inherit PolyForm-Noncommercial terms and must not be
relicensed, and the Required Notice must travel with any `operad_theory`
copy. No code is copied into this package by this paper. (The standalone
Woland `MIT OR Apache-2.0` decision does not cover these crates.)

## 5. Source S1 — the Lean kernel (decomposition source; D2 layer PENDING)

The foundational layer proper is the Moscow Lean kernel of §2.1, owned at
`fm/lean/OmegaEngine/Moscow/Operads/` — it is **already owned and is not
moved** by ANA-054. The D2 worker's staged Lean layer and its declaration-level
crosswalk (`census/d2_lean_crosswalk.md`) had **not been received** when this
paper was finalized; every D2-dependent statement in the ledger is marked
PENDING and no staged Lean path is asserted. What this paper claims about the
kernel rests on the owners census (text census at live main; no build run).

## 6. Source S2 — Tree 1, `omega_engine_operads/` (Python; decomposition disposition in CROSSWALK.md)

Tree 1's contribution to ANA-054 is **documentary and negative-positive**: it is
the estate's largest worked example of the naming conflicts of §2, and it
contains a small number of honest artefacts worth citing by name.

### 6.1 The honest artefact: `law_audit.py`

`domain/operad/law_audit.py` builds a composition table from a **supplied**
dict and evaluates declared associativity law instances against it, enforcing
the index-shift condition `k = i + j` and returning `CONFIRMED` / `REFUTED` /
`UNVERIFIABLE`. Its own docstring: "Finite associativity-table checks; no
authority or general-law claim." Evidence class: `finite check` — of a
supplied finite table, nothing more. It is the tree's best operad artefact and
the only Tree 1 component this paper cites as a checker.

### 6.2 The admission: `skill_operad/_docs/OWNERSHIP.md`

Cited in §2.3. Together with `unit_law_evidence()`'s explicit `UNAVAILABLE`
verdict and the claim-hygiene documentation ("An LLM reading, citing, or
reciting a markdown rule does not constitute verification"), these are Tree 1's
honest core, and the paper preserves them in the sources' own terms.

### 6.3 The registry data

`skill_operad/json/` (`operad_signature.json`, `composition_matrix.json`,
`capability_catalog.v1.json`, `operand_registry.json`,
`prompt_family_operads.json`, `anti_skill_catalog.v1.json`,
`evidence_trace.json`) is the actual catalogue of skills typed as operations
over the 10 colours — data, cited as `supplied`, not verified by this paper.

### 6.4 The content estate

`skills/` (627 files), `patterns/` (210), `catalog/`, `rules/`,
`documentation/`, `workflows/` are human-facing content. They are cited in
paper only at group level and are **not absorbed**: nothing in the staged
ANA-054 layers reproduces them, and the crosswalk holds them accordingly.

### 6.5 The receipts subtree — held, by rule

`receipts/` is 1,576 files / 21,075,220 bytes (68% of the tree's bytes):
verdict JSONs, stdout/stderr logs, `.snapshot` source copies, and whole
predecessor-tree copies. Receipts are **run history, not mathematics**; they
are not covered by absorption into paper or code, none was recomputed in the
censuses, and the whole subtree is HELD in the deletion ledger with that
reason. Some receipts are genuinely adversarial (mutation/bypass logs); that
makes them worth retaining, not worth deleting.

### 6.6 Disposition summary for Tree 1

No Tree 1 file is deletion-eligible in this pass (see DELETION_LEDGER.md):
citation in this paper is not declaration-level coverage, the Python
declarations have no staged owner, and the tree does not stand alone (F1), so
even its test-shaped surface (1,649 `test_*` definitions — a count of
definitions, not of passing tests; no execution was run) cannot be re-homed
by citation. Per-file dispositions: `crosswalk_appendix_tree1.md`.

## 7. Source S3 — Tree 4, `src/math/operad_theory/` (review-only; SURVIVES untouched)

Tree 4 is a standalone Rust crate (own `Cargo.toml`, `lib.rs`, `python.rs`,
and seven subtrees: `applications`, `catalog`, `deformation`, `foundation`,
`geometric`, `kernel`, `realization`) and is the estate's general operad-theory
owner (§2.4). **It survives untouched; it is not a decomposition source and
nothing in it is deletion-eligible.** Two fences: (i) its content census is
PARTIAL — enumeration stopped at the top level under a GitHub HTTP 429 hard
stop, so interior API, tests, arithmetic, and conventions are **not
established by the Tree 4 census** (the richer figures in §2.4 come from the
owners census at Dec 25 local heads and are labelled `supplied`); (ii) pin vs
live main divergence for this tree is **none, proven** by identical top-level
blob SHAs and recursive tree SHAs at both refs. A duplicate layout exists at
`code/rust/math/operad_theory` (owners §2) — a duplicate-owner smell recorded
here, not resolved here.

## 8. Sources S4/S5 — Trees 2 & 3, `src/omega_engine/operad_canon/` and `src/omega_engine/pfp_operads/` (decomposition sources; content NOT ESTABLISHED)

Inventory is complete for both trees at both refs (198 files; zero pin↔main
divergence): `operad_canon` 23 files / 511,698 bytes; `pfp_operads` 175 files /
3,864,754 bytes. **File contents were NOT reviewed** — the GitHub connector hit
HTTP 429 mid-fetch (hard stop, no retries), and successful per-file calls
returned confirmations without bodies. Everything content-level about these
trees is therefore **NOT ESTABLISHED**, and this paper claims nothing about
their `Operad` definitions, tests, conventions, or arithmetic. What the
inventory alone establishes, and all this paper asserts:

- `operad_canon` has three competing candidate roots (`lib.rs`,
  `operads_lib.rs`, `operad_canon.rs`), no `Cargo.toml`, and a 240,881-byte
  `mergedrust.rs` (47% of the tree) beside the split modules it apparently
  merges — a double-ownership risk, declaration-level duplication NOT
  ESTABLISHED.
- `pfp_operads` has no `lib.rs`/`mod.rs`/`Cargo.toml` at all (closest
  candidate `lib_1.rs`), a 1,917,294-byte `mergedrust.rs` (49.6% of the tree),
  74 divergent `_1`/`_2` duplicate files with no recorded authority marker,
  and 19 committed run/judge/witness JSON artifacts inside a source tree.
- Neither tree's same-named file is a copy of the other's; neither supersedes
  the other on any inventory evidence.

Because content is not established, **no file in Trees 2–3 is deletion-eligible**
and no declaration-level coverage is claimed for any of them; the D1 Rust
worker's crosswalk, if it establishes content coverage from the local clone,
supersedes this section's fence for the files it covers (ledger, PENDING).
Per-file dispositions: `crosswalk_appendix_trees23_code.md`.

## 9. Source S6 — Trees 5, 6, 7 (review-only: government contracts and _law packets)

### 9.1 Trees 5–6 (contracts)

Contribution: the reference symmetric definition (§2.2) and the operator≠operad
firewall (§2.5). Provenance, recorded exactly as found: **no author names,
copyright notices, license texts, or acknowledgements appear in any of the 12
files**; the only provenance present is per-claim `provenance:` doctrine
strings — `"Operator OS Doctrine"`, `"Decoder OS Doctrine"`,
`"Encoder OS Doctrine"`, `"Projector OS Doctrine PROJ-L1"`, `"Retractor OS
Doctrine RET-L1"`, and similar — and Tree 6's operad contract carries no
provenance field at all. Boilerplate assessment (census): 0 of 12 files are
pure boilerplate; projector and retractor are thin/near-stub; the rest are
substantive over a shared rules skeleton. These trees are cited in paper only;
they are outside the deletion scope.

### 9.2 Tree 7 — `omega_engine_government/_law/40_packets/` (578 files)

Review-only. Findings this paper relies on:

- Every `omega_operads_*` packet is a `rust_file_contract` for the **existing
  Rust crate `omega_operads`** (`crates_rs/omega_operads/src/…`): the `planar`
  contract owns only the signature half (`OperadOperation` with `arity`,
  `source_colours`, `target_colour`) and **delegates substitution to the
  existing operad owner**; `operad_runtime` handles only bounded planar
  inventory terms "normalized by the existing sovereign kernel." ANA-054 must
  not re-implement substitution (§3).
- A second, type-level operad owner exists in the same tree's contracts:
  `omega_types::operad` (`Region, LocalObs, Composition, OperadMetrics`). The
  packets do not reconcile it with `omega_operads::planar`; this paper records
  the non-reconciliation and follows §3's ruling (the Lean kernel) rather than
  picking between the two Rust owners.
- The tree's one explicit composition **law** is the Symbol Game ∂² = 0
  packet pair: `boundary_law_verified` is true iff all compositions
  `d_{k-1} * d_k` vanish identically (evidence ceiling `LocalReplay`;
  a verified-flag on a report, class `supplied` here — not recomputed).
- All 10 `omega_operads_*` contracts carry `authority_effect: none` and
  `evidence_ceiling: LocalReplay`; tree-wide, nothing claims above
  `LocalReplay`, and no Moscow/Woland material appears anywhere in the 578
  files. All 289 Python files are generated twins of their sibling YAML
  (docstring: "Generated by Omega Contract Governance Engine.
  AuthorityEffect: None."); the YAML is the source of truth.
- Provenance: council owners `L3_logos_techne` (169 YAMLs) and
  `L3_nous_glossa` (11); **no personal names** appear in this tree.

## 10. Source S7 — `code/rust/omega_engine/` (decomposition source; D1 layer PENDING)

At base `9b3d51bf` this path contains exactly 7 files — the
`omega_moscow_operads` crate (`moscow/operads/Cargo.toml`, `src/{lib,parity,
subcolours,woland_swarm_operad}.rs`, `tests/{parity_vectors,
woland_swarm_operad}.rs`). The D1 worker's Rust crosswalk
(`census/d1_rust_crosswalk.md`) had **not been received** at finalization;
these files are dispositioned PENDING in the crosswalk, held in the deletion
ledger, and no coverage is claimed for them here.

### 10.1 Empirical workflow skeletons (`docs/operads_workflows/`)

A 20-folder review of the assembled workflow run sets (full census and
fences in `docs/operads_workflows_skeleton_digest.md`) extracted two
broad process families actually run — **not an exhaustive execution
semantics**: direct arms with no host check, multi-call self-critique,
deterministic-replay vs live planning arms, and a pre-dispatch refusal
all occur as variants. **Census fence:** the assembled folder lives in
Jeremy's Windows workspace and is not on GitHub main; this census was
run over the canonical source trees the folders were assembled from
(`experiments/omega_engine/operads/` for Track A, 166 files;
`omega_engine_operads/receipts/` for Track B), and the assembled
folder's stated total of 465 files was not directly recounted.

- **Track A — Pilot / Host-Checked Loop** (`observed` / `finite
  check`). `request -> response -> host_check -> sqlite ledger ->
  run.json + run.sha256`, over 23 `run.json` records. The terminal
  status is a typed outcome: `completed` ×15, `representation_refused`
  ×3, `artifact_validation_failure` ×3, `certificate_refused` ×1,
  `admission_failure` ×1; every record's `accuracy_status` is
  `unscored_no_evaluator_feedback`. Refusals are recorded, hashed
  runs, distinct from each other, from absence, and from completion —
  with one custody exception: the pre-dispatch `admission_failure`
  run has no ledger of calls, because no call was dispatched. The
  checked arms are where the refusals occur, against ungated/direct
  arms that completed; since all records are unscored, this shows in
  this model only that the checked arms exhibited different terminal
  behaviour. It does not show correct discrimination or improved
  accuracy: true/false acceptance and refusal were not measured.
- **Track B — Mutation-Gated Contract Loop** (`observed` / `finite
  check`). `Red -> Minimal Green -> Guard / Mutation Kill -> Restored
  Green -> Final Green`. The guards with a recorded mutation kill are:
  `nonzero_slot_shift`, `inventory_type_guard`, `step_guard`,
  `unguarded_operation_lookup`, `body_byte_binding_guard`,
  `external_digest_guard`, `nested_colour_key_equality`,
  `array_recursion`, `duplicate_guard`, `single_hit_bound`,
  `task_subject_guard` (and further kills listed in the digest). A
  guard claiming *mutation-tested* status must have such a kill, with
  a named mutation, selector test, expected failure and restoration
  evidence; guard validity can also rest on other evidence classes
  (proof, exhaustive finite check, independent comparison), and a
  kill shows sensitivity of one suite to one mutation, not guard
  correctness in general.
- **Lean formalization, repaired** (`lean/WorkflowSkeleton.lean`).
  The v1 single operation `seq` was withdrawn as a general
  sequencing: it satisfied `seq witnessed unknown = witnessed`,
  losing an unresolved obligation. The repaired file distinguishes
  three operations with explicit contracts — `WorkflowOutcome.agg`
  (evidence aggregation; lossy; must not authorize completion),
  `WorkflowOutcome.obl` (required-obligation composition; a
  composite is discharged only if every component is,
  `obl_discharged`), and `WorkflowOutcome.seqExec` (sequential
  execution) — and indexes outcomes by demand (`DemandOutcome`,
  `summarize`), with the unindexed algebra demoted to a lossy
  summary of a stated demand list (`summarize_omits_demand`,
  `counterexample_two_demands`). Finite counterexamples are theorems
  (`counterexample_witnessed_candidate_unknown_verification`,
  `counterexample_two_refusals`,
  `counterexample_local_success_global_unresolved`).
  `guardedGraft` over `PlanarGraftSystem` is a guarded composition
  **primitive**, not a formalization of mutation testing; mutation
  evidence has its own contract (`MutationKill`,
  `MutationKill.sensitive`, finite instance
  `mutationKill_guard_removed`). Digest items D1–D7 (unit laws,
  guard conjunction, the mutation-kill contract, a finite host-check
  model, the receipt-binding shape, a planning-pipeline instance, a
  key-uniqueness check) are implemented as finite models/contracts
  with their fences in digest §4. Verification: the delivered file
  and the updated `AxiomAudit.lean` were built in an assembled
  closure of the exact import closure (Moscow Operads from main;
  `Ana054Operads.*` in the module layout PR #2014 establishes) with
  Lean 4.35.0 — `lake build Ana054Operads.WorkflowSkeleton
  Ana054Operads.AxiomAudit`, exit 0; `#print axioms` for all 35 new
  theorems is `[propext]` or no axioms, zero `sorryAx`. An exhaustive
  Python truth-table check (`docs/workflow_outcome_truth_table_check.py`,
  exit 0) includes a negative control: the v1 operation fails the
  `obl` contract with exactly the two unknown-promotion failures.

**Does not establish:** observed logs do not show general operad
soundness or correctness of any workflow system beyond the recorded
runs; a recorded mutation kill shows one named test went red under
one named mutation on the recorded bytes, not that a guard is
correct or complete; the finite D4/D5 models do not establish the
real host checkers' correctness or SHA-256 custody; the
assembled-closure build is not a build of the repo's registered
`fm/lean` environment — that run belongs after the PR #2014 rebase
(digest §6). These are ledger claims `ANA005-WF01`–`ANA005-WF06`
(renumbered from v1's `ANA054-C37`–`C40`: PR #2014's ledger already
allocates `ANA005-C37`–`C49`).

## 11. Open obligations and gaps (not claims)

From owners census Gaps 1–12 and Trees 5–6, carried as obligations, none
discharged by this paper: abstract Lean operad definition (G1); symmetric
operads in Lean (G2); ∘ᵢ as a first-class operation with its laws (G3); free
operads / tree characterization (G4); algebras over an operad in Lean (G5);
named classical examples in Lean (G6); cooperads/Koszul/bar–cobar in Lean
(G7); Rust canonical-owner ruling (G8 — Jeremy's); Lean↔Rust parity/receipt
binding (G9); ∞-operad fence (G11); declaration-count hygiene (G12 — the 332
convention is used throughout); and the 24 `needed` Lean obligations of
Trees 5–6 (CON-L0…L3, GEN-L0…L5, META-L0…L13). Added by the
`operads_workflows` review (§10.1), as repaired: re-running the
`WorkflowSkeleton` build in the repo's registered `fm/lean`
environment after the PR #2014 rebase (the assembled-closure check in
§10.1 does not discharge this), a census of the assembled
`docs/operads_workflows/` folder on Jeremy's box against its stated
465-file total, and correctness of the real Track A host checkers /
Track B suites, which have no Lean owners (the D4/D5 finite models do
not discharge this).

## 12. Provenance and credit, in the sources' own terms

- Lean Moscow Operads and the Rust operad crates: as recorded in the owners
  census; `operad_theory`'s standalone LICENSE carries "Copyright 2026
  Jeremy H. Carroll" and the PolyForm Noncommercial 1.0.0 Required Notice.
- Tree 1: its honest artefacts are credited where cited (§§6.1–6.2);
  OWNERSHIP.md's admissions are quoted, not paraphrased away.
- Trees 5–6: doctrine-string provenance only; no personal names or licenses
  exist in these trees to record (§9.1).
- Tree 7: council-owner strings `L3_logos_techne` / `L3_nous_glossa`; the
  generated-twin docstring of §9.2; no personal names.
- Custody: no credit, attribution, or license file in any deletion-scoped
  tree is deleted by this package's ledgers; any such file found is HELD for
  Jeremy's explicit word (DELETION_LEDGER.md §C).
