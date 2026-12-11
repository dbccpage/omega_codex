# Quantum information view (`src/quantum.rs`)

AuthorityEffect: None. Pure functions: no HTTP, no clock, no environment, no provider.
No floating-point token or literal in the file (the f64 contract gate stays clean).

## What it computes

The carrier is the one in `omega_engines::quantum::prompt_density` (profile
`ordered-sha256-density-v1`): a real symmetric 128 x 128 matrix rho of trace 1 and rank at most 16,
built from up to 16 consecutive slices of the text's whitespace-delimited words; each slice is an
integer count vector over 128 SHA-256 buckets (features: field, word, word position, adjacent word
pair), normalised to unit length; rho is their mixture weighted by token share. Everything is about
this representation, not about meaning.

| id | reading | numbers | source |
|---|---|---|---|
| R1 | byte-feature density of the seed: spectrum, purity, entropy (bits, at most 4), effective rank | floating-point diagnostic | sealed `observe`, passed through |
| R2 | QJSD (bits) between the seed and the operation-applied copy | floating-point diagnostic | sealed `compare` |
| R4 | section separation: system vs user prompt as two equally weighted sections; Holevo chi = QJSD | floating-point diagnostic | two `observe`, one `compare` |
| R5a | exact purity `Tr rho^2` per text, with a certified interval for Renyi-2 `-log2 Tr rho^2` | exact rationals | integer twin `observe_counts` |
| R5b | exact Hilbert-Schmidt overlap `Tr(rho sigma)`, exact squared distance (0 iff the operators are equal), exact fidelity when both states are pure, else the overlap as a lower bound | exact rationals | `observe_counts` |

Not computed: R3 (a floating-point fidelity; it needs a larger float seal). Not offered: partial
trace, entanglement, MUB, POVM, Bloch readings (the 128 coordinates are hash buckets, so there is no
tensor split and no measurement basis). `QuantumReading.not_offered` and `.not_computed` carry that
text for the page.

## API

```rust
use omega_prompt_workbench::quantum;

let q: quantum::QuantumReading =
    quantum::read(seed, edited_seed /* Option<&str> */, system_prompt, user_prompt);
let json = serde_json::to_value(&q)?;
```

`read` never fails and never panics on caller text. Parts: `seed_density` (R1),
`edit_displacement` (R2), `section_separation` (R4), `exact_purity` (R5a), `exact_overlap` (R5b).
Exact tier helpers: `quantum::exact::{ExactState, log2_enclosure, rational_text, decimal_text,
significant_text, value}`. Integer handling of sealed floats: `bits_below_pow10`, `rational_of_bits`,
`float_text`.

### Shape (`omega.pfp.workbench-quantum.v1`)

```text
QuantumReading {
  schema, authority_effect: "None", carrier,
  seed_density: Reading,        // R1
  edit_displacement: Reading,   // R2 (status NOT_APPLICABLE without an edit)
  section_separation: Reading,  // R4
  exact_purity: Reading,        // R5a
  exact_overlap: Reading,       // R5b
  not_offered: string, not_computed: [string]
}
Reading {
  id, title,
  numeric_kind,   // "floating-point diagnostic (f64), not a certified value" | "exact rational arithmetic"
  status,         // OBSERVED | NOT_APPLICABLE | UNAVAILABLE
  reason,         // null unless the status is not OBSERVED
  carrier, label, what_this_is_not, tolerance_note,   // the texts the page shows as they are
  data            // the values (below)
}
```

`data` by reading:

* **R1**: the sealed report without `factors` (`spectrum`, `purity`, `entropy_bits`,
  `effective_rank`, `numerical_rank`, `spectrum_tolerance`, `spans`, `source_sha256`, ...), plus
  display texts `spectrum_text[]`, `purity_text`, `entropy_bits_text`, `effective_rank_text`
  (4 significant digits; an eigenvalue below 1e-10 reads `0 within tolerance (< 1e-10)`).
  Draw bars from `spectrum[i]` only (height `spectrum[i] / spectrum[0]`, no floor).
* **R2**: `comparison` (the sealed comparison: `status` = `COMPARED` | `INCOMPATIBLE` | ...,
  `quantum_jensen_shannon_bits`, plus `zero_within_tolerance` and `qjsd_bits_text`; a value below
  1e-8 reads `0 within tolerance (< 1e-8 bits)`), `seed_sha256`, `edited_sha256`, `same_bytes`.
* **R4**: `holevo_chi_bits` (= the comparison's QJSD), `holevo_chi_bits_text`, `section_weights`
  `["1/2","1/2"]`, `comparison`, `sections[{name, reading}]`.
* **R5a**: `texts[{name, status, source_sha256, purity:{exact,decimal}, is_pure,
  renyi2_bits_interval:{lower,upper,certified,fraction_bits}, f64_check:{f64_purity_decimal,
  difference_abs, agrees_within_1e-12}}]` for `seed`, `edited_seed` (if any), `system`, `user`.
* **R5b**: `pairs[{pair:["seed","edited_seed"]|["system","user"], status, hs_overlap,
  hs_distance_squared, equal_operators, same_bytes, fidelity (null when a state is mixed),
  fidelity_lower_bound, fidelity_note, f64_qjsd_zero_within_tolerance}]`.

Exact values are `{ "exact": "13/24", "decimal": "0.541666666666…" }`: reduced rational string and a
decimal made by integer long division, truncated (a trailing `…` means more digits), never rounded.

## The purity trajectory and its gate vector (`src/trajectory.rs`, schema `omega.pfp.workbench-trajectory.v1`)

`trajectory::of_run(&Run) -> Value` is computed from the run record (nothing is stored, so it always
agrees with the record). It is in `Run::to_wire_value()["trajectory"]` (full) and in
`receipt(&Run)["trajectory"]` (compact: per point the gate statuses, the verdict and the two exact
purities, together). Points, in order: `seed` (your prompt), `repair` (the seed repaired by the
applied healthy operations, only when the run applied some), `template` (the PFP user prompt built
around the seed that was used; the last, `final: true`). Child runs carry their own trajectory; the
engine links them through `parent_run`.

Each point is `{id: "P0".., kind, label, final, previous, sha256, bytes, tokens, gates[6], verdict,
residual, quantum_picture, clauses}`.

**Gate vector G1 to G6** (`gates[]`, each `{id, name, status, measure, detail}`, status `PASS`, `FAIL`,
`NOT_MEASURED` or, on the first point, `BASELINE`). The gates decide "healthier":

| Gate | Rule |
|---|---|
| G1 residual | L1 residual weight non-increasing and no `introduced` witness (`apply::residual_delta`, called in place on the two mined operads values); a repair is marked healthier only if it strictly fell. `NOT_MEASURED` when the engine did not mine the text. |
| G2 coverage | every required slot (the texts of `family.facts`) present as whole words, and no fewer than before |
| G3 protected spans | the previous point's bytes kept: for a repair, removing the inserted spans gives the previous text exactly; for the template, the previous text appears unbroken; otherwise every byte appears in order |
| G4 duplication | the number of duplicate-clause pairs (S2, restart carrier) does not rise |
| G5 host checks | after a checked reply: accepted checks not fewer than the previous point's and `requested_authority_none`, `no_self_authority`, `status_not_overclaimed` never Rejected. `NOT_MEASURED` until a reply is checked (it never blocks "healthier"; it is shown as not measured) |
| G6 size | token count (whitespace words) shown; more than 2 times the previous point fires |

`verdict` is `{status, healthier, blocked_by[], reason}`: `start` (P0), `not_a_repair` (the template
step is composed, never judged), `healthier` (kind `repair`, G1 strictly fell, no gate failed) or
`not_healthier` (with the gates that held it back).

**`quantum_picture`** (heading "quantum picture (how far this step moved the prompt)") always sits in
the same point object as `gates`, never alone and with no verdict of its own: `purity_current` (exact
`Tr rho^2` of `exact_state`), `purity_restart`, `distinct_content` (= 1 / restart purity),
`overlap_previous`, `hs_distance_squared_previous` (current carrier, exact), `qjsd_previous`
(`{label: "float", numeric_kind, bits, text, zero_within_tolerance}` from the sealed comparison, the
only float; it decides nothing). A cell with nothing to read is `{status, display}`, e.g.
`{"status":"NO_CLAUSES","display":"no clauses"}`, never 0.

Why repetition and flooding do not pass: repeating the seed 16 times raises current purity to
0.785735 but also raises G4 (600 duplicate-clause pairs, 5 x C(16,2), against 0) and G6 (768 tokens
against 48). Flooding one word fails G2 and G6; deleting content fails G2 and G3. A real repair
(adding a refusal path) lowers purity (22441/215040 to 3959801879/39207112750 on the seed plus the
refusal sentence) and is marked healthier when the residual falls and no gate fails.

## The clause-restart carrier (`src/restart.rs`, slice S2)

`restart::read(text, operads) -> Restart` (JSON in `Restart.value`, and as `point.clauses`):

1. clauses = `operads.tree.leaves` when every leaf matches the text byte for byte, they are in order
   and only whitespace lies between them (else the non-blank lines, with `fallback_reason` saying why);
2. `observe_counts(clause, DEFAULT_DIM, FIELD)` per clause, so word positions restart at 0 in each;
3. every `(v, t)` gets weight `t / T`; 4. `ExactState::from_weighted(parts)`.

Both are called in place; nothing is copied. The state is a mixture over clauses, so it is
**repetition-invariant** (seed x 16 gives exactly the seed's 18803/165888) and
**clause-order-invariant** (reordering clauses leaves it bit-identical while the current-carrier
purity changes). `status` is `NO_CLAUSES` (display "no clauses", no purity key) when there is nothing
to weigh (`from_weighted` of an empty list is `None`). Also: `distinct_content` (`1 / purity`, e.g.
165888/18803 about 8.82 for the seed), `renyi2_bits_interval` (`log2_enclosure`, certified),
`duplicates {pairs, groups[], witness}` (unordered clause pairs with equal density operators,
Hilbert-Schmidt distance exactly 0), and `table` (per-clause purity and the exact overlap and HS
squared of every clause pair; `WITHHELD` above 16 clauses).

## The clause-slot topology (`src/topology.rs`, slice S3, schema `omega.pfp.workbench-clause-topology.v1`)

`topology::read(clauses, required)` is on every trajectory point as `point.topology` (full) and in
the receipt (`topology::compact`). It calls `omega_homology` in place and has no float.

* **Vertices** are the clauses (the S2 split, `restart::clauses_of`). A clause **mentions** a
  required slot (a family fact, `required_slots`) when the slot text occurs in it as whole words, the
  same rule as gate G2. Two clauses that mention a common slot are joined by one edge. Three clauses
  that all mention **one** slot are joined by a filled triangle; three clauses that pairwise share
  three **different** slots are not filled, so that loop stays a loop.
* **beta0, beta1, beta2** come from `exact_betti` (integers; `b2_terminal` is the cokernel of the
  triangle map in this 2-truncated complex, not a Betti number of anything larger). The component
  list (which clauses) is an integer union-find, checked against beta0 (`components_agree_with_b0`).
  beta0 > 1 means groups of clauses that never mention a common slot (possibly unrelated asks);
  beta1 counts independent loops of cross-reference (redundancy to review).
* **Signed class.** An edge is `+` when the two clauses treat every shared slot alike and `-` when
  they treat at least one shared slot oppositely (one negates it, the other does not). The signs are
  a GF(2) 1-cochain on `F2ChainComplex`. The prompt is consistent exactly when the cochain is a
  coboundary (`is_coboundary`); otherwise the class is non-zero and a loop of clauses with an odd
  number of `-` edges is shown (`signed.loop`). `is_cocycle` and `cohomology_dimension(1)` are
  reported beside it (`is_cocycle` is trivially true when no triangle is filled).
* **Vertex flips are gauge.** Negating every edge at one clause adds a coboundary and cannot change
  the class (acceptance test S3 (d)), which refutes the v0 strategy that tried to heal frustration
  by flipping a vertex. Only an edge change can move the class.
* **Status.** Which clause negates a slot is a word heuristic (`negated_near`: a negation cue such
  as not, never, no, without, avoid or a contraction within four words before the slot, inside the
  same comma/period piece): `evidence_status: "prompt_only"`. The arithmetic on the resulting signs
  is exact: `arithmetic_status: "host_checked"`.
* **Limits that are not hidden.** Slot matching is by whole words, so a one-letter slot such as `A`
  also matches the article "A" at the start of a sentence, and a number matches inside a longer
  figure with punctuation (`100` in `$100,000`). Above 40 clauses or 600 triangles the reading is
  `WITHHELD`, not 0. The topology never enters the gate vector and never changes "healthier".
* **On the recorded seed:** five clauses, no clause mentions a slot another clause mentions, so
  beta0 = 5, beta1 = 0, `b2_terminal` = 0, five singleton components, sign class zero. The template
  point (one line per sentence, 27 lines): beta0 = 21, beta1 = 0, `b2_terminal` = 1, 4 triangles
  (the four lines that mention the word `A` form a filled tetrahedron boundary).

## What the readings mean, and do not

* QJSD(rho, sigma) = S((rho+sigma)/2) - S(rho)/2 - S(sigma)/2 is 0 **only when the two density
  matrices are equal** and 1 bit when their supports are orthogonal. Equal eigenvalues do not make it
  0 (isospectral texts such as `alpha`/`beta` and `alpha beta`/`beta alpha` give a positive value).
  Different texts can collide to the same matrix, so equal matrices do not prove equal texts.
* It measures change in token structure and position, not change of meaning. Position features use
  absolute word indices, so inserting a word near the start moves it more than the same word at the end.
* Byte entropy is not semantic uncertainty. A pure state does not mean a prompt has one meaning.
* The exact squared Hilbert-Schmidt distance is the decisive test of "equal operators"; the floating
  value is a diagnostic beside it and is compared with it (`f64_qjsd_zero_within_tolerance`).
* A reading is never a check of the model's answer and grants nothing.

## Tests

`cargo test --lib quantum` in this crate (with `CARGO_TARGET_DIR` set to the shared target). Each
reading has a falsifier. The exact-tier fixtures of Gate A section 3 (`diag(1/2,1/2,0)` vs
`diag(1/2,0,1/2)`: purities 1/2, overlap 1/4, QJSD (1/2) ln 2; `|0><0|` vs `|+><+|`: fidelity 1/2,
irrational mixture spectrum so the exact entropy refuses and the enclosure contains 0.6008760367 bits)
are checked against `omega_quantum_physics`. The sealed floating-point QJSD of `alpha`/`beta` and of
`alpha beta`/`beta alpha` is checked to lie inside the certified exact-tier interval; the exact QJSD
of `alpha`/`beta` is `log2 3 - 2/3` as a `LogForm`. The integer twin `observe_counts` is tested in
`omega_engines` (`cargo test -p omega_engines --lib observe_counts`).

## Dependencies this file needs in `Cargo.toml`

```toml
[dependencies]
omega_homology = { path = "../../omega_engine/crates_rs/omega_homology" }
omega_engines = { path = "../../omega_engine/crates_rs/omega_engines" }
omega_number_theory = { path = "../../omega_engine/crates_rs/omega_number_theory" }
num-bigint = "0.4"
num-traits = "0.2"
[dev-dependencies]
omega_quantum_physics = { path = "../../omega_engine/crates_rs/omega_quantum_physics" }
omega_finite_probability = { path = "../../omega_engine/crates_rs/omega_finite_probability" }
```
