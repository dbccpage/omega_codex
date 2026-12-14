# wdp consolidation — Slice 2 duplicate census

`AuthorityEffect: None`. Census only; no edits to the mirror, nothing pushed.

## Provenance / method / fences

- Mirror `~/workspace/wdp_consolidation/src/code/rust/wdp/` (422 files, crate
  `engine_wdp`, PolyForm-Noncommercial-1.0.0), pinned per `INVENTORY.md` at
  `5e0eb8dc0bb26700af80554e3945a2ec8710c1ee`. Read `INVENTORY.md` first; this
  slice re-derived its reachability split independently by static `mod`-closure
  and reproduced it exactly: **316 `.rs` reachable from `lib.rs`**, **73 `.rs`
  in the orphan `mod.rs` tree** (zero overlap), 26 remaining `.rs` are Cargo
  target roots (`bin/` ×9, `examples/` ×12, `tests/` roots ×4, `build.rs`).
- Definition census: regex extraction of `pub`/`pub(crate)`
  `struct|enum|trait|type|fn` over comment/string-blanked source, split into
  **top-level** (column 0) vs indented (impl/trait methods, `mod tests`
  items). Method names (`new` ×159 defs/81 files, `try_new`, `as_str`,
  `verify`, `certify`, …) are idiom, not duplication, and are excluded from
  the ranked clusters except where body hashing catches them.
  Counts: lib 3,704 pub defs (1,982 top-level; 864 struct / 307 enum /
  6 trait / 34 type / 2,493 fn incl. methods), orphan 425 (369 top-level;
  84/12/0/12/317), targets 6 top-level.
- Body census: 5,692 fn bodies extracted by brace matching; 1,099 bodies
  >20 lines (931 lib / 93 orphan / 75 target). Two normalized-token hashes:
  exact tokens, and abstracted (identifiers→`ID`, numbers→`NUM`, keywords
  kept). Plus 8-token-shingle Jaccard near-duplicate scan (fn level ≥0.55,
  file level ≥0.35, files >100 lines).
- **Hash fence:** comments and string/char literals are blanked before
  hashing, so "exact" means exact modulo comments and literal contents.
  Every exact group below was spot-checked against the literal-bearing
  source; where literals carry the difference (control ids, fixture labels)
  that is stated. A name match is treated as a lead only: each cluster was
  classified by comparing fields/variants/signatures as **identical**
  (same members/body modulo literals), **divergent** (same concept,
  overlapping but different members/accept-sets/semantics), or
  **namesake-only** (no shared members; merging would be wrong).
- Consumers are `grep` counts of `use crate::…`/`engine_wdp::…` paths inside
  the mirror only. External crates' use of `engine_wdp`'s public surface is
  **not** visible from this mirror (fence); `lib.rs` re-exports are noted
  where they make a name part of that surface. No build was run.

## Ranked clusters (consolidation value)

| # | cluster | scale | class | canonical owner (recommendation) |
|---|---|---|---|---|
| 1 | Orphan legacy tree vs live owners (`cochains`/`obstruction`/`core_types`/`digest`/`linalg`/`witness`) | 73 files / 10,159 lines, 0 compiled | divergent (competing owners) | live `engine_cochains.rs` / `engine_obstruction.rs` / `types.rs`+`error.rs`; orphan tree needs one keep-as-reference-or-delete decision |
| 2 | `tests/derivation_controls` scaffold (`ControlReceipt`, `evaluate_*` template, `Witness`/`witness()`, bounded rationals, `gcd`) | 47 identical receipts; 29-copy template; 52 `Witness`; ~5,682 lines in receipt files alone | identical scaffold, divergent payloads | one shared `paper_derivation_controls` scaffold module — *if* control independence is not load-bearing (see fence) |
| 3 | DDC alphabet mirrors inside the canonical home | 4 letter lists / accept sets, 3 dialects | divergent | `ddc/ddc_alphabet.rs::DdcOp` (mirroring external `omega_types::ddc_op::DdcOp`); parser/tape_rules/agent_contract become consumers |
| 4 | Canonical-JSON / digest canonicalizers | ≥5 in lib + 2 orphan | divergent (escaping, sorting, envelope) | one `types.rs`-adjacent canonical-bytes owner with per-schema byte-preservation tests |
| 5 | `Cochain0`/`Cochain1` coefficient-ring namesakes; `FiniteComplex` cross-tree | 2+2 lib, 1 cross | divergent | `engine_obstruction.rs` (ℚ) vs `ddc/mod.rs` (ℤ) — rename one; do not merge blindly |
| 6 | Exact-rational text/constructors (`rational_text` ×2 + `format_fraction`; `rat`/`rint` cross-tree) | 3 + 2 copies, small | identical/near-identical | `types.rs` |
| 7 | Refusal/error/status vocabulary fragmentation | ~14 namesake clusters | mostly namesake-only | no merge; rename-on-touch only |
| 8 | Small exact fn duplicates (canonical triple, coda/q test fixtures, triangle fixture) | 5 groups, 8–13 lines | identical modulo literals | nearest shared module / `#[cfg(test)]` fixture home |

Headline negative results, so later slices don't re-hunt them:

- **No exact or abstracted fn-body duplicate >20 lines exists outside
  `tests/derivation_controls`** (6 exact groups / 492 duplicate lines and
  7 abstracted groups / 1,360 duplicate lines, all derivation-controls).
  Near-duplicate fn pairs ≥0.55 Jaccard: only 4, three of them
  derivation-controls; the fourth is `bin/cosmos_assembly.rs:157
  work_packet` ~ `ddc/agent_contract.rs:1021 work` (J=0.60, 33 lines each —
  a bin-side copy of agent-contract work-packet logic worth one look, not a
  merge candidate on this evidence).
- **The orphan tree is internally almost duplicate-free**: exactly one
  top-level type name defined in >1 orphan file (`InstrumentReport`,
  namesake-only) and one top-level pub fn (`rational_rank`, divergent
  signatures). Its duplication problem is entirely *against* the lib tree
  (16 cross-tree top-level clusters, §9).
- Example/target namesakes (`examples/genesis_bell.rs` etc.) define no pub
  items and duplicate nothing; they are consumers.
- No two files are byte-identical (Slice 1), and file-level shingle
  similarity ≥0.35 occurs only among derivation-controls files
  (max J=0.77, `plan_qp_1.rs` ~ `plan_qp_c1.rs`).

---

## 1. Orphan legacy tree vs live owners — the decision gate

The 73-file orphan tree (root `mod.rs` closure; 10,159 lines, 2 tests) is
the 2026-11-12 Python port. Nothing in the crate compiles it. Its
duplication is not internal (§9) but *competing ownership* of concepts the
live crate has since re-homed, in several cases under the same module name
via `#[path]` shadowing in `lib.rs`. Until Jeremy decides whether this tree
is a reference port or dead weight, every other consolidation touching
these concepts has two candidate owners. That decision is worth more than
any merge below it.

Competing-owner pairs, compared item by item (top-level pub items):

### 1a. `cochains`: `engine_cochains.rs` (lib, 512 lines) vs `cochains.rs` (orphan)

- Common names (4): `Vertex`, `Edge`, `Face`, `FiniteComplex` — all
  **divergent**. Lib: `Vertex = String`, `Edge = (String, String)`,
  `Face = (String, String, String)`, `FiniteComplex { vertices:
  BTreeSet<Vertex>, edges, faces }` with validation (duplicate/self-loop/
  outside-carrier edges refused via `WdpError`), coboundary matrices
  delegated to `engine_homology::graph_carrier`. Orphan: `Vertex = i64`,
  `FiniteComplex { vertices: Vec<Vertex>, edges, faces, tetrahedra }`
  ("listed, not validated, on construction"), plus `Tetrahedron` and the
  d0/d1/d2 matrix constructors the lib deliberately does not own
  (`d0_matrix`, `d1_matrix`, `d2_matrix`, `d0_adjoint`,
  `check_nilpotence_d1_d0/d2_d1`, `complete_graph_edges/cycle_rank`,
  `d1_operator_norm_1to1`).
- Lib-only: `coboundary_rows`, `named_graph_carrier`, `solve_potential`.
- Consumers: `crate::cochains` referenced in 7 files / 12 refs;
  `lib.rs:134` re-exports `cochains::{solve_potential, FiniteComplex}` —
  the lib `FiniteComplex` is public surface. Orphan consumers: only inside
  the orphan tree (`mod.rs` re-exports).
- Recommendation: lib `engine_cochains.rs` is the owner (it is the
  compiled, re-exported, engine-delegating one). If the orphan tree is
  kept as reference, its `FiniteComplex` is a *different* (i64, 3-complex,
  unvalidated) carrier and should be renamed in any future re-wiring;
  porting its d2/tetrahedra layer would be new lib functionality, not a
  dedupe.

### 1b. `obstruction`: `engine_obstruction.rs` (lib, 469 lines) vs `obstruction.rs` (orphan, 635 lines)

- Common top-level names: **zero**. This is not a copy; it is two different
  obstruction APIs sharing a module name. Lib: `Cochain0`, `Cochain1`,
  `DualWitnessCertificate` (Φ₁ value, potential, residual, dual witness),
  `solve_exact_potential{,_weighted}`, `CertificateVerificationError` —
  exact ℚ quotient via `engine_solvers`. Orphan: `ObstructionSignature`,
  `DiagnosticClass`, `LinearProgramSolution`, `QuotientCertificate`,
  `compute_obstruction_signature`, `classify_signature`,
  `exact_quotient_l1`, `solve_standard_lp`, `verify_standard_lp`,
  `verify_quotient_certificate` — a self-contained LP/signature stack.
- Consumers: `crate::obstruction` 1 file / 3 refs inside the mirror, but
  `lib.rs:166` re-exports from it, so external surface exists (fence:
  external consumers not visible). Orphan `mod.rs` re-exports its ten
  items within the orphan tree only.
- Recommendation: same as 1a. Note the orphan LP solver duplicates
  *capability* that lib delegates to `engine_solvers`
  (`solver_lp_phi1_quotient`, `solver_lp_exact_simplex`); re-wiring the
  orphan would reintroduce an in-crate LP owner the lib architecture
  explicitly moved out (see `engine_cochains.rs` header: "Engine
  mathematics is not re-implemented here").

### 1c. `core_types.rs` (orphan) vs `types.rs` + `error.rs` (lib)

- Common names (3): `AuthorityEffect` (**identical** variant set `{None}`;
  lib copy adds `Serialize/Deserialize/Default` derives and `Display`,
  orphan adds `as_str()` + `ACCEPTED_AUTHORITY_EFFECT` const), `rat` and
  `rint` (**identical bodies**, `BigRational::new(BigInt::from(n),
  BigInt::from(d))`; orphan return type is its alias `Rat = BigRational`).
- Orphan-only: `Rat`, `Matrix = Vec<Vec<Rat>>`, `GMatrix`,
  `GaussianRational`, `Value` (JSON-like), `RefusalCode` (7 codes),
  `Refused`, `Outcome<T> = Result<T, Refused>`, `refuse/invalid/mismatch`,
  `require_rectangular/square`. Lib equivalents are split: `types.rs`
  (245 lines: `AuthorityEffect`, `rat`, `rint`, `CheckedInvariantExt`,
  `sha256_digest`, `blake3_digest`, digest-shape witness) and `error.rs`
  (148 lines: `WdpError`, the lib refusal railway — 133 refs in 22 files).
- Consumers: `crate::types` 65 files / 98 refs; `lib.rs:196` re-exports
  `types::{blake3_digest, sha256_digest, AuthorityEffect}`. `core_types::`
  47 refs, all inside the orphan tree.
- Recommendation: `types.rs` + `error.rs` are the owners. The orphan
  `Outcome`/`Refused` railway and `Value` type are the orphan tree's
  internal substrate (every orphan module depends on them); they have no
  lib counterpart to merge into and live or die with the tree decision.
  `GaussianRational` (orphan ℚ(i)) vs lib's use of external exact
  instrument types is capability duplication, not a name duplicate.

### 1d. `digest.rs` (orphan) vs lib digest owners

- Orphan `digest.rs` hand-implements SHA-256 (FIPS 180-4, K-table at
  `digest.rs:20`) "because the crate has no hashing dependency", plus
  `canonical_json` (Python `json.dumps(sort_keys=True,
  separators=(",",":"), ensure_ascii=True)` reproduction) and
  `payload_digest`. The lib crate *does* depend on `sha2`/`blake3`/`hex`;
  `types.rs:64 sha256_digest` / `:72 blake3_digest` are the lib owners.
- Class: **divergent capability duplicate** — same function, different
  implementation basis, and the orphan canonical-JSON escaping
  (ASCII-escaped) differs from every lib canonicalizer (§4).
- Recommendation: if any orphan code is ever re-wired, its hashing must be
  replaced by `types.rs` digests and its canonical JSON re-based; do not
  revive the hand-rolled SHA-256.

### 1e. `linalg.rs`, `witness.rs`, `standalone_calculi/witnessed_reasoning.rs` (orphan)

- `linalg.rs` (`matmul`, `nullspace`, `rank`, `rref` over `Rat`) duplicates
  capability lib delegates to the external `linear_algebra` crate
  (exact rank, `solve_in_image`). No name overlap with lib owners.
- `witness.rs` (`make_witness`, `verify_witness`, `WitnessReceipt`,
  `ReaccessReceipt`, `Registration`) and
  `standalone_calculi/witnessed_reasoning.rs` (46 top-level pub items:
  `HornTheory`, `FiniteTheory`, `check_proof_certificate`, `betti_number`,
  `rational_rank`, …) vs lib `witnessed_reasoning.rs` (114 lines: `Rule`,
  `Theory`, `Proof`, `Countermodel`, `check_proof`, `check_countermodel`)
  and `witnessed_reasoning_replay.rs`: **zero common top-level names** —
  namesake modules, divergent content. The orphan standalone file is
  ~7× the lib module and is a second, richer proof-checking owner.
- Recommendation: covered by the tree decision; flag only that
  "witnessed reasoning" has two owners with disjoint APIs, so a future
  re-wire cannot be a file move.

**Cluster 1 verdict:** one decision (reference-port vs delete) gates
10,159 lines and at least five competing-owner pairs. No merge work inside
the orphan tree is worth doing before it. If kept as reference, the
cheapest hardening is a header in root `mod.rs` stating it is uncompiled
reference and naming the live owners — but that is an edit for a later
slice, not this census.

## 2. `tests/derivation_controls` scaffold — largest reachable duplication

155 files / 23,964 lines of lib-reachable code (via
`paper_derivation_controls`), of which the 154 control files are private
modules with **zero `use crate::` references** — each is fully
self-contained. `mod.rs` states the intent: "Each private module retains
its declared carrier and refusal tests. These are test fixtures, not
production APIs." **Fence:** that self-containment may be deliberate
evidence hygiene (a control that imports shared scaffold can be silently
changed by scaffold edits). The census quantifies the duplication; whether
extracting it weakens the controls is Jeremy's call, and the
recommendation below is conditional on it not being load-bearing.

Evidence:

- **`ControlReceipt`: 47 definitions, all 47 bodies identical**
  (`control_id/domain/status/invariant_tuple/reason`, all `&'static str`
  + `(i64,i64,i64)`). The 47 files total 5,682 lines.
- **`evaluate_<control>` template: 60 `pub fn evaluate_*` in the tree.**
  Abstracted-body hash groups: 29 copies of the 28-line template
  (`candidate: (i64,i64,i64), allow_unrestricted_promotion: bool ->
  ControlReceipt`; copies differ only in string literals and the expected
  tuple — verified against source, e.g. `ch19_o04.rs:10`), 6 copies of a
  39-line variant, 5 of a 36-line variant, 4 of another 39-line variant.
  Exact-token groups: 6+5+4+2+2+2 copies. Total duplicate lines >20-line
  bodies: 492 exact / 1,360 abstracted, all in this tree.
- **`Witness`: 52 definitions**, 26 distinct member-sets; largest identical
  body group 23 (fields `carrier_val`, `coboundary_cycle_zero`,
  `secondary_pair` in 23–28 files). **`pub fn witness`: 55 definitions**
  (the single most-duplicated top-level pub fn in the crate), signatures
  per-control. These are divergent payloads on a shared shape — a generic
  scaffold would need the payload as a parameter, unlike `ControlReceipt`.
- **Bounded rationals: `Frac` ×6, `Rat` ×2, `Rational` ×3**, all
  `{num: i64, den: i64}`; 5 of 6 `Frac` bodies identical, both `Rat`
  identical, all 3 `Rational` identical. **Divergent overflow discipline**
  is the real finding: `Frac` (e.g. `wdp_21_16_wdp.rs:15`) does unchecked
  i64 arithmetic in `add`/`mul` (`self.num * other.den + …`), while `Rat`
  (`wdp_appw_gaussian_limits.rs:13`) and `Rational`
  (`plan_wdp_math_premises.rs:6`) widen to i128 intermediates and
  range-check on narrowing. Same name-shape, different failure behaviour
  at the boundary — exactly the drift class consolidation exists to kill,
  and a correctness-relevant one for exact-arithmetic controls.
- **`gcd`: 32 definitions** in the tree (i64/i128/u64/u128/`Nat` variants,
  several `const fn`), plus `CensusError` referenced in 18 files with no
  shared definition, `CycleEnergyError` ×3 (member Jaccard 0.67–0.86 —
  divergent: 6 vs 7 vs 8 variants), `CocycleError`/`EdgeCocycle` ×2
  identical (`plan_qp_1.rs`/`plan_qp_c1.rs`, file Jaccard 0.77),
  `ScopeAccount` ×2 identical, `cycle_energy` ×3, `try_edge_cocycle` /
  `try_closed_coboundary` ×2.
- Consumers: none outside each file (private modules; `use super::*` in
  their own `mod tests`). No external surface. This makes extraction
  mechanically safe *iff* the independence fence above is waived.

Recommendation (conditional): one `paper_derivation_controls::scaffold`
module owning `ControlReceipt`, the `evaluate` template as a function of
`(control_id, domain, expected)`, one bounded rational with the i128
discipline, and `gcd`; per-control files keep only their carrier,
expected tuple, and tests. Expected removal is on the order of
1,500–2,500 lines (template + receipt + rational/gcd copies), and it
eliminates the `Frac` overflow divergence. If independence is
load-bearing, the fallback is a *census test* (like the DDC single-alphabet
test) asserting all `ControlReceipt`/`Frac` copies stay identical, which
keeps self-containment and still prevents drift.

## 3. DDC alphabet mirrors inside the canonical home

Settled context (Slice 1 + `ddc/DDC_HOME.md`): `code/rust/wdp/ddc/` is the
canonical DDC home; the alphabet *definition* is external
(`omega_types::ddc_op::DdcOp`, not in this mirror — fence: its current
contents were not re-verified here), and `ddc/ddc_alphabet.rs` is its
in-crate mirror that "must stay byte-equivalent … Do not add a third list."
The census finds the letter list/accept-set re-declared **four times
inside the canonical home itself**, in three dialects:

| copy | location | accept set for Λ | notes |
|---|---|---|---|
| `DdcOp::from_letter` / `letter()` / `alphabet()` | `ddc/ddc_alphabet.rs:37,64,78,93` | `Λ`, `\Lambda`, `Lambda`, `Meta` | the mirror of the external definition; `DdaOp`/`DdaStep`/`DdaTrace` aliases alongside |
| `DDC_CANONICAL_LETTERS` + `normalize_rune_letter` | `ddc/parser.rs:15,240` | `L`, `Lambda`, `\Lambda`, `Meta` → `Λ` | **divergent**: accepts `L`, which `from_letter` refuses. `DDC_HOME.md` already records this drift as needing a separate decision. Parser does not use `DdcOp` at all; letters stay `String` |
| `CANONICAL_LETTERS` + `canonical_letter{,_strict}` + `validate_tape` | `ddc/tape_rules.rs:21,25,40,68` | `Λ`, `\Lambda`, `Lambda`, `Meta` (strict: `Λ` only) | accept set matches `from_letter`; **zero consumers** — nothing outside the file references `tape_rules` except the `pub mod` declaration (`ddc/mod.rs:18`). Std-only/self-testing by design (`rustc --test tape_rules.rs`) |
| `op_from_code` / `operation_code` | `ddc/agent_contract.rs:372,386` | `Lambda` only (not `Λ`/`\Lambda`/`Meta`); emits `Lambda`, not `Λ` | **divergent dialect**, presumably wire format; private fns, used at `:405,409,514,515`. The same file elsewhere uses `DdcOp::from_letter` (`:957`, in tests) |

Adjacent, not duplicates: `prime_algos/prime_algorithm_0_conformance.rs:22,27`
`REQUIRED_LETTERS = ['C','R','T']`, `AGENT_ACTIVE_LETTERS = ['E','R','I','M','T']`
(declared subsets, consumer-side); `prime_algos/rosetta.rs:107
alphabet_letters()` derives its set from `letter()` — a consumer, correct
pattern. `bin/ddc_parse.rs` consumes `DdcTapeParser` — correct pattern.
No DDC alphabet copy exists in the orphan tree.

Tape rules proper (`validate_tape`: `P` refused, `T` absorbing, after `M`
only `C/Λ/T`, empty refused) exist **only** in `tape_rules.rs`, and since
nothing calls it, the rules are currently checked nowhere in the compiled
crate — `parser.rs` enforces its own runtime laws over the `L`-accepting
dialect instead. That is the consolidation-relevant fact: the canonical
home contains the canonical rules, unexercised, beside a parser speaking a
recorded-but-unresolved dialect.

Recommendation: `ddc_alphabet.rs::DdcOp` stays the single in-crate owner.
`parser.rs` should validate via `DdcOp::from_letter` (deleting
`DDC_CANONICAL_LETTERS`) once the `L`-tape decision is made;
`tape_rules.rs` either gains a consumer (parser or `agent_contract`) or is
explicitly reclassified as a standalone reference check — its std-only
isolation is a stated design goal, so deleting its copy of the list would
break that goal; a census test pinning its list to `DdcOp::alphabet()`
preserves both. `agent_contract`'s `Lambda` dialect should be named as a
wire dialect in one place (it currently looks like an accidental fourth
copy). Small code, high drift risk: this is the cluster most likely to
produce a silent semantic bug per line.

## 4. Canonical-JSON / digest canonicalizers

At least five lib implementations of "canonical bytes for hashing", all
**divergent** in at least one of sorting, escaping, number handling, or
envelope — so digests are not interchangeable between them:

- `genesis_guarded_history.rs:71,115` — own `Json` enum
  (`Null/Bool/Int/Str/Arr/Obj`, no floats), `to_canonical()` hand-written
  writer: compact, key-sorted, **ASCII-only** escaping.
- `coda/q/finite_qm_types.rs:302,312` — `canonical_json_bytes()`
  (`omega.canonical_json.v1` subset): serde value → `normalize_value`
  (refuses floats) → `serde_json::to_string`; hashes via
  `crate::types::sha256_digest` (correct consumer pattern for the hash,
  own canonicalizer for the bytes).
- `ddc/transition_effects.rs:168` — `canonical_id(domain, payload)`:
  `sort_json_value` + `{domain, payload}` envelope → `serde_json::to_vec`
  → own `Sha256` hasher inline (not `types::sha256_digest`), `sha256:`
  prefixed hex.
- `policy_observer_adapter.rs:205` — private `digest(value)`:
  `serde_json::to_vec` with **no explicit sort** (canonicality rests on
  serde_json map ordering), own `Sha256::digest` call.
- `authority_gap.rs:41,49` — `canonical_encode_string/sequence`:
  length-delimited byte encoding, not JSON at all (a different canonical
  form, legitimately distinct — listed so it isn't "unified" by mistake).
- Orphan: `digest.rs:163 canonical_json` (Python `ensure_ascii` semantics,
  §1d) and `standalone_calculi/pyjson.rs:26 Json` enum
  (`Null/Bool/Int/Float/Str/Array/Object` — **has a `Float` variant**,
  divergent from the lib `Json` and from the crate's no-float discipline;
  orphan-only, dies with the tree decision).

Hashing itself is similarly re-done at call sites despite the
`types.rs` owner: `ddc/agent_contract.rs:185 sha256_bytes` (pub),
`coda/q/product_vertical_slice.rs:649 hash_hex`,
`prime_algos/prime_scope.rs:43 digest(domain, parts) -> Hash256`
(domain-separated, arguably its own owner), plus the inline hashers above.
Consumers of `crate::types` (65 files) show the owner is established; the
copies are local convenience, not competing architecture.

Recommendation: one canonical-bytes owner next to `types.rs` digests,
with the existing schemes preserved as named, byte-pinned variants
(`ascii_sorted`, `serde_sorted`, `domain_envelope`) and golden-byte tests
per scheme before any call-site migration — merging canonicalizers
without byte-preservation tests silently invalidates every stored digest.
Value is drift prevention, not line count (~200 lines total).

## 5. `Cochain0` / `Cochain1` and other coefficient-ring namesakes

- `Cochain0`: `engine_obstruction.rs:22` `{ values: BTreeMap<String,
  BigRational> }` (ℚ potentials on named vertices, serde) vs
  `ddc/mod.rs:379` `Cochain0<V: Ord> { values: BTreeMap<V, i64> }`
  (ℤ coefficients, generic carrier). Same field name, different ring,
  different key type, different visibility. **Divergent namesake.**
- `Cochain1`: `engine_obstruction.rs:39` struct
  `{ values: BTreeMap<(String,String), BigRational> }` vs `ddc/mod.rs:160`
  `pub type Cochain1<V> = Boundary1<V>` (ℤ, oriented-edge storage shared
  with the boundary shadow). Kind differs (struct vs alias), so name-only
  censuses miss it; included here because `use` sites read identically.
- `FiniteComplex` cross-tree is §1a. Within lib, `ddc/mod.rs` also owns
  `Boundary1`, `OrientedEdge/Triangle`, `FiniteDiagnostic` — a parallel
  finite-complex vocabulary to `engine_cochains` + `engine_obstruction`,
  with zero common top-level names against `engine_cochains` and exactly
  the two cochain names against `engine_obstruction`.

Recommendation: do not merge ℤ and ℚ cochains. Rename the `ddc` pair
(e.g. `IntCochain0/1` or `LambdaCochain*`, matching `ddc/mod.rs`'s
`LambdaAlgebraError`/`FaceLambda` vocabulary) or genericize over the
coefficient ring if a real shared consumer appears. Until then this is a
readability hazard at `use` sites, priced as such.

## 6. Exact-rational text and constructors (small, identical)

- `rational_text(&BigRational) -> String`: `observation_cost.rs:291`
  (reduces first, `denom == 1` check; doc: "matching Python
  `str(Fraction)`") and `genesis_guarded_history.rs:2060` (`is_integer()`
  check). `BigRational` is always reduced, so the two are **semantically
  identical**; third copy `ddc/parser.rs:232 format_fraction` (same
  `denom == 1` logic). Also `ddc/mub_cochain.rs:1292 rational_string`
  (private; not compared line-by-line — lead only).
- `rat`/`rint`: identical cross-tree (§1c); lib owner `types.rs:28,33`.
  Local re-derivations: `amplitude_bridge.rs:56 ratio`,
  `prime_algos/prime_algorithm_2.rs:2037 rational(n)`,
  `solver_of_solvers.rs:340` / `phi1_coda_adapter.rs:113 rational(i128)`,
  `bin/cosmos_assembly.rs:30 rat` — namesake helpers, each trivial.
- Rational *parsing* is divergent by design and should stay separate
  until compared: `observation_cost.rs:397 parse_canonical_rational`,
  `ddc/parser.rs:166 parse_fraction_str` (refuses non-integral JSON
  numbers), `bin/genesis_extension.rs:96 rational(text)`.

Recommendation: move `rational_text` to `types.rs`, delete two copies,
keep parsers separate pending an accept-set comparison like §3's.

## 7. Refusal / error / status vocabulary — namesake-only, rename-on-touch

Lib top-level type-name clusters with **zero shared members** (Jaccard
0.00) — these are not duplicates and must not be merged; the only cost is
`use`-site ambiguity, already mitigated where `ddc/mod.rs` re-exports
`transition_effects::Refusal as TransitionRefusal`:

- `Refusal` enum ×3 (`coda/diagnostic_routing.rs:136` 5 variants,
  `institution.rs:65` 16, `question_preserving_encoding.rs:67` 9) +
  `Refusal` struct ×2 (`ddc/transition_effects.rs:75 {code, message}`,
  `genesis_report_runtime.rs:187 {code, detail}` — Jaccard 0.33, the only
  near-miss pair in this group) + orphan `Refused`/`RefusalCode` (§1c).
- `AdapterError` ×2, `BridgeError` ×2, `EventKind` ×2, `GateVerdict` ×2,
  `TerminalStatus` ×2 (`authority_gap.rs:20` vs `ddc/mod.rs:1003`),
  `Carrier` ×3 (`ddc/agent_contract.rs:26 {id, coefficient_ring}`,
  `difference.rs:15 {states}` — re-exported at `lib.rs:140`,
  `institution.rs:170 Carrier(Vec<u64>)`; note `engine_cochains.rs` also
  imports external `engine_homology::carrier::Carrier`, a fourth
  `Carrier` in scope in that file), `Certificate` ×3, `Institution` ×2
  (`authority_gap.rs:231` legal-entity vs `institution.rs:244` carrier
  institution), `Presentation` ×2, `Proposal` ×2 lib (+1 orphan),
  `Request` ×2, `Rule` ×2, `TerminalPolicy` ×2, `ContinuumDebt` ×2
  (both in `coda/q/`: `continuum.rs:8` 5 fields vs
  `finite_qm_types.rs:80 {scalars, notes}` — same subsystem, most
  confusing of the group), `DualWitness` ×2 (both `coda/`:
  `q/coda_stack.rs:34` vs `types.rs:74`), `ClaimStatus` ×3.
- Partial-overlap (divergent, small): `Channel` ×2 (J=0.22,
  `calibrated_reports.rs:77` vs `joint_support_recovery.rs:69` — shared
  `name/price`, gain/offset spelled differently; plausible shared origin,
  worth one look), `Instrument` ×2 (J=0.67, `action_observation.rs:37
  {cost, outcomes}` vs `observation_cost.rs:54 {name, outcomes, cost}` —
  same concept, one adds `name`; the pair also shares the `solve` fn name
  and the `rational_text` copy, suggesting `observation_cost` grew from
  `action_observation` or a common ancestor), `LossLedger` ×2 lib
  (J=0.33) +1 orphan, `Violation` ×2 (J=0.25), `CheckReceipt` ×2 /
  `TypedRefusal` ×2 / `AbstentionLabel` ×2 / `TerminationLabel` ×2
  (derivation-controls, §2).

Recommendation: no consolidation action; qualify or rename when a file is
already being touched. `ContinuumDebt` and `DualWitness` (same-subsystem
namesakes) are the two worth renaming proactively.

## 8. Small exact fn duplicates (8–20 lines)

Exact-token groups outside derivation-controls (all verified against
literal-bearing source):

- `canonical_triple` (`genesis_source_execution.rs:83`, `pub(crate)`) =
  `canonical_marked_triple` (`genesis_ongoing_adapter.rs:263`, private
  method) — identical 9-line cyclic-rotation canonicalizer for
  `MarkedTriple`. One should call the other; owner
  `genesis_source_execution` (already `pub(crate)`).
- coda/q test fixtures: `valid_packet` 13 lines in `coda/q/mod.rs:96`
  (tests) and `coda/q/admission.rs:229` (tests), differing only in the
  packet id literal (`"q:test"` vs `"q:admission:test"`);
  `valid_qheld_request`/`complete_qheld_request` 8 lines, same pattern.
  A shared `#[cfg(test)]` fixture in `coda/q/mod.rs` removes both.
- Triangle fixture: `engine_cochains.rs:333 triangle()` vs
  `engine_obstruction.rs:350 triangle_complex()` — hash-identical only
  because literals are blanked; the complexes actually differ (vertex
  names and third edge direction). **Not a duplicate**; recorded to show
  the hash fence biting.
- Target-side: `bin/cosmos_assembly.rs` shares `history_y` (11 lines,
  exact) and `anchored_problem`/`anchored_coda_problem` (16 lines,
  abstracted) with `tests/wdp_discriminating_e2e.rs` — bin/test fixture
  copy, low value.

Abstracted-only small groups (20) are idiom (`as_str` match tables,
`new` constructors, `slot_name`/`receipt_kind`/`name` label tables in
`coda/q/`) — no action.

## 9. Census tables

### 9a. Lib tree (316 files): top-level pub type names in >1 file — 36 clusters

Identical: `ControlReceipt` ×47, `Frac` ×6 (5 identical + 1),
`Rational` ×3, `Rat` ×2, `CocycleError` ×2, `EdgeCocycle` ×2,
`ScopeAccount` ×2 (all derivation-controls, §2).
Divergent: `Witness` ×52 (26 member-sets), `CycleEnergyError` ×3,
`Cochain0` ×2 (§5), `Channel`/`Instrument`/`LossLedger`/`Refusal`(struct)/
`Violation`/`CheckReceipt`/`TypedRefusal`/`AbstentionLabel`/
`TerminationLabel` ×2 (§7).
Namesake-only: `ClaimStatus` ×3, `Refusal`(enum) ×3, `Carrier` ×3,
`Certificate` ×3, `AdapterError`/`BridgeError`/`ContinuumDebt`/
`DualWitness`/`EventKind`/`GateVerdict`/`Institution`/`Presentation`/
`Proposal`/`Request`/`Rule`/`TerminalPolicy`/`TerminalStatus` ×2 (§7).
No trait name is defined in >1 lib file (6 traits total); no type-alias
name repeats within lib.

Lib top-level pub fn names in >1 file — 12 clusters: `witness` ×55
(§2), `solve` ×3 (`action_observation`, `observation_cost`,
`solver_of_solvers` — namesake), `cycle_energy` ×3 (§2), and ×2 each:
`digest`, `verify`, `evaluate`, `terminalize` (namesake),
`rational_text` (identical, §6), `try_scope_account`, `try_edge_cocycle`,
`try_closed_coboundary`, `try_reduce` (§2).

### 9b. Orphan tree (73 files): internal duplicates — 2 clusters total

- `InstrumentReport` struct ×2, namesake-only:
  `chapters/ch18_quantum_audit.rs:143 {dimension}` vs
  `standalone_calculi/witnessed_reasoning.rs:780 {both_complete,
  same_effects, post_vectors_differ, post_luders_true, post_prepare_true}`.
- `rational_rank` pub fn ×2, divergent: `genesis_bridges/
  observer_future_compression.rs:30 (&[Vec<BigRational>]) -> usize` vs
  `standalone_calculi/witnessed_reasoning.rs:309 (&[Vec<BigInt>]) ->
  usize` — same concept over different rings, cf. §5.

Everything else in the orphan tree is defined exactly once. Its problem
is ownership against lib (§1), not internal duplication.

### 9c. Cross-tree top-level clusters (lib + orphan) — 16

Identical: `AuthorityEffect`, `rat`, `rint` (§1c).
Identical alias: `Matrix` (`stochastic_package.rs:55
Vec<Vec<BigRational>>` = `core_types.rs:29 Vec<Vec<Rat>>`, since
`Rat = BigRational`).
Divergent: `FiniteComplex`, `Vertex`, `Edge`, `Face` (§1a), `Json`
(lib no-float vs orphan `Float` variant, §4), `Pair`
(`genesis_passage.rs:11 (usize, usize)` vs
`standalone_calculi/witnessed_reasoning.rs:451 (BigInt, BigInt)`).
Namesake-only: `DualWitnessCertificate` (`engine_obstruction.rs:54`
Φ₁ certificate vs `standalone_calculi/dual_witness_lps.rs:25` LP
primal/dual costs — same theorem family, disjoint fields),
`LossLedger` (3rd copy), `Proposal` (3rd copy), `RetentionPacket`
(`retention.rs:21` vs `genesis_bridges/difference_boundaries.rs:23`,
zero shared fields), `refuse`, `report` (fn namesakes).

### 9d. Fn-body hash summary (>20 lines, >1 file)

| hash | groups | duplicate lines | where |
|---|---:|---:|---|
| exact tokens | 6 | 492 | all `tests/derivation_controls` |
| abstracted (idents/nums erased) | 7 | 1,360 | all `tests/derivation_controls` |
| shingle near-dup J≥0.55 | 4 pairs | — | 3 derivation-controls + `bin/cosmos_assembly` ~ `ddc/agent_contract` (J=0.60) |
| file near-dup J≥0.35 | 25 pairs | — | all derivation-controls; max J=0.77 `plan_qp_1` ~ `plan_qp_c1` |

Orphan tree: 93 fn bodies >20 lines, **zero** exact/abstracted duplicates
against lib or within orphan at that size. The orphan port and the lib
crate share concepts and names, but no copied bodies — consistent with
independent reimplementation, not copy-paste drift.

## What this slice does not establish

- External consumers of `engine_wdp`'s public surface (other workspace
  crates) — consumer counts are mirror-internal; `lib.rs` re-exports mark
  known surface but not usage.
- The external alphabet definition `omega_types::ddc_op::DdcOp` — taken
  from `ddc/DDC_HOME.md` as the definition `ddc_alphabet.rs` mirrors; not
  re-fetched or compared byte-for-byte in this slice.
- Semantic equivalence beyond members/signatures/literal spot-checks:
  "identical" means identical definition text modulo comments/literals,
  not proven behavioural equivalence of surrounding impls (impl blocks
  were compared only where the cluster demanded it, e.g. `Frac` overflow
  discipline, `rational_text`).
- Whether derivation-controls self-containment (§2) and `tape_rules`
  std-only isolation (§3) are load-bearing design constraints — both
  recommendations are conditional on Jeremy's answer.
- Float usage, `unsafe`, or build health — out of scope; no build run.
