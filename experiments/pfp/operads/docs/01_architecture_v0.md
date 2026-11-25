# PFP Operads v0.0: Unified Architecture & Shared Schema Contract

**AuthorityEffect:** None.  
**Status:** v0.0 Canonical Specification for `experiments/pfp/operads/`.  
**Terms (`holds_on`):** Shared contract implemented independently in core-only Lean 4.33.0 (`../lean4/`), zero-float stdlib Python 3.12 (`../code/pfp_operads/`), and zero-dependency standalone Rust (`../code/rust/`), cross-checked via `../code/tests/parity_vectors.json`.

> Prose carries no enforcement authority (`AuthorityEffect: None`). Every invariant specified here takes effect only where implemented and checked in executable Lean, Python, and Rust code.

---

## 1. Closed Ten-Colour Universe (`C_10`)

The v0.0 operad is a **closed, finite, ten-colour planar multicategory** over the canonical set reconciled in [`00_source_map_and_reconciliation.md`](00_source_map_and_reconciliation.md):

```text
C_10 = { Audit, Code, Contract, Diagram, Ledger, Paper, Post, Proof, Receipt, State }
```

### Canonical Encoding Rules

- **Closed enumeration:** Every language defines `Colour` as an exact 10-variant closed enum/inductive with decidable equality (`DecidableEq` in Lean, `Enum` in Python, `enum Colour` in Rust). Unknown strings or open `custom` variants are rejected fail-closed with `INVALID_COLOUR`.
- **Canonical wire strings:** Exact PascalCase spellings (`"Audit"`, `"Code"`, `"Contract"`, `"Diagram"`, `"Ledger"`, `"Paper"`, `"Post"`, `"Proof"`, `"Receipt"`, `"State"`).
- **Subcolours (v0.0 compatibility note):** The 8 settled subcolours from `omega_operad_canon` (`Audit.hype_hits`, `Audit.lint_diff`, `Audit.sfh_findings`, `Audit.shadow_violations`, `Audit.layout_findings`, `Audit.verdict`, `Code.purged`, `Ledger.source_hashes`) refine base colours `Base.sub` in inventories; the v0.0 core kernel operates over closed `C_10` base colours and validates inventory subcolours against their owning base colour.
- **Excluded families:** `prompt_colour` (7 variants) and `task_value_colour` (`Integer`, `IntegerList`) remain separate namespaces and are not elements of `C_10`.

---

## 2. Typed Multi-Input Operation (`OperadOp`)

Every operation in the v0.0 kernel is a typed, ordered-input, single-output morphism annotated with polarity, residual classification, capability wing, declared terms, and an explicit structural identity flag.

### Field Contract

| Field | Canonical Type | Description & Invariants |
|---|---|---|
| `op_id` | `String` (non-empty) | Unique operation identifier within a registry/operad. |
| `inputs` | `List[Colour]` | Ordered input colour profile `(c_0, ..., c_{k-1})`. **Arity is always derived** as `len(inputs)` (nullary `[]` has arity 0). |
| `output` | `Colour` | Single target colour in `C_10`. |
| `polarity` | `Polarity` (`"PLUS"` \| `"MINUS"`) | `"PLUS"` = constructive (`O^+`, `CONSTRUCTIVE`); `"MINUS"` = interrogative (`O^-`, `INTERROGATIVE`). (`CORRECTIVE` and `GATE` are reserved v1.0RC extensions.) |
| `residual_effect` | `ResidualEffect` | Closed 4-value enum: `"unknown"` \| `"contractive"` \| `"neutral"` \| `"dilative"`. Defaults to `"unknown"`; non-identity ops do not self-certify as `"contractive"`. |
| `capability_slice` | `SwarmWing` | Owning swarm wing: `"TECHNE"` \| `"PANEPISTIMION"` \| `"OOUTWIRE"` \| `"THANATOS"`. |
| `cost` | `Nat` (non-negative int) | Exact integer operation cost (`0` for identity ops; bounded to representable signed 64-bit domain `0..=2^63 - 1`, `MAX_OP_COST`), accumulated with checked arithmetic (`checked_total_cost` / `total_cost()`) during tree evaluation preflight and resolution finalization (`INVALID_RATIONAL` on exceedance or overflow). |
| `terms` | `Terms` (`{"authority_effect": "None", "holds_on": [...]}`) | Explicit `holds_on` terms required for this operation's output to count between parties, always carrying `authority_effect: "None"`. |
| `is_identity` | `Bool` | **Explicit structural tag** (default `false`). Never inferred from an `id_*` string prefix. Valid only when `inputs == [c]`, `output == c`, `polarity == "PLUS"`, `residual_effect == "neutral"`, and `cost == 0`. |

### Explicit Identity Operation (`id_c`)

For each colour `c` in `C_10`, the canonical identity operation wire JSON is:

```json
{
  "capability_slice": "TECHNE",
  "cost": 0,
  "inputs": ["<Colour>"],
  "is_identity": true,
  "op_id": "id_<Colour>",
  "output": "<Colour>",
  "polarity": "PLUS",
  "residual_effect": "neutral",
  "terms": {
    "authority_effect": "None",
    "holds_on": ["identity_pass_through"]
  }
}
```

Identity recognition checks the structural `is_identity == true` flag AND the signature invariant `inputs == [c] && output == c` (plus identity evaluation semantics). A non-identity op named `"id_Code"` with `is_identity == false` is treated as an ordinary unary operation and is never dropped during normalization.

---

## 3. Planar Trees & Partial Composition (`f o_i g`)

v0.0 models workflows as **planar coloured operad trees** (`PlanarTree`):

```text
PlanarTree ::= Leaf(c : Colour)
             | Node(op : OperadOp, children : List[PlanarTree])
```

### Well-Typedness & Derived Quantities

- **`tree_output(Leaf(c)) = c`**, **`tree_output(Node(op, _)) = op.output`**.
- **`leaves(Leaf(c)) = [c]`**, **`leaves(Node(_, children)) = concat(map(leaves, children))`** (ordered left-to-right; repeated colours remain distinct occurrences).
- **`WellTyped(Leaf(c))`** always holds for `c in C_10`.
- **`WellTyped(Node(op, children))`** holds iff:
  1. `len(children) == len(op.inputs)` (arity match),
  2. for every slot `j`, `tree_output(children[j]) == op.inputs[j]` (colour match),
  3. for every slot `j`, `WellTyped(children[j])` holds recursively, and
  4. if `op.is_identity == true`, then `op.inputs == [op.output]` and `op.polarity == Plus`.

### Checked Partial Composition (`compose_at` / `graftAt`)

Given outer well-typed tree `t`, zero-based open-leaf index `i`, and inner well-typed tree `u`:

1. **Bounds check:** Require `0 <= i < len(leaves(t))`; otherwise fail closed with `SLOT_OUT_OF_RANGE` (Lean: `outOfBoundsSlot`).
2. **Colour check:** Require `tree_output(u) == leaves(t)[i]`; otherwise fail closed with `COLOUR_MISMATCH`.
3. **Substitution:** Replace the `i`-th left-to-right `Leaf` of `t` with `u`, preserving all other leaves and subtrees in exact planar order.

Resulting boundary invariants:
- `tree_output(t o_i u) == tree_output(t)`.
- `leaves(t o_i u) == leaves(t)[0..i] ++ leaves(u) ++ leaves(t)[i+1..]`.
- `WellTyped(t o_i u)` holds whenever `WellTyped(t)` and `WellTyped(u)` hold and the bounds/colour guards pass.

### Structural Normalization & Genuine Operad Laws

Define `normalise(t)` recursively by collapsing every structurally tagged identity node `Node(id_c, [child])` (where `id_c.is_identity == true` and `tree_output(child) == c`) to `normalise(child)`.

Under `compose_at` and `normalise`, v0.0 establishes the four genuine planar operad laws (proved structurally in Lean 4.33.0 and tested on multi-arity value evaluators in Python and Rust):

1. **Left Unit Law:**
   - Leaf form: `Leaf(tree_output(t)) o_0 t = t`.
   - Explicit identity-op form: `normalise(Node(id_{out(t)}, [Leaf(out(t))]) o_0 t) = normalise(t)`.
2. **Right Unit Law:**
   - Leaf form: for `0 <= i < |leaves(t)|`, `t o_i Leaf(leaves(t)[i]) = t`.
   - Explicit identity-op form: `normalise(t o_i Node(id_{c_i}, [Leaf(c_i)])) = normalise(t)`.
3. **Sequential Associativity:**
   For `0 <= i < |leaves(f)|` and `0 <= j < |leaves(g)|` with matching colours:
   $$(f \circ_i g) \circ_{i + j} h = f \circ_i (g \circ_j h)$$
4. **Parallel Associativity (Independent-Slot Interchange):**
   For `0 <= i < k < |leaves(f)|` with matching colours:
   $$(f \circ_k h) \circ_i g = (f \circ_i g) \circ_{k + |leaves(g)| - 1} h$$
   *(Safe for nullary `g` with `|leaves(g)| = 0` because `k >= i + 1 >= 1`, so `k - 1 >= 0`.)*

### Value Evaluation Discipline

- Concrete evaluation consumes an **ordered sequence** of leaf values matching `leaves(t)` one-to-one (never collapsing duplicate colours into a `dict[Colour, Value]`).
- Each slot payload is atomic (1-tuples are never unpacked).
- Per-node residuals/costs are accumulated **exactly once** during post-order traversal.
- **Explicit `NONCLAIM`:** v0.0 is strictly planar (non-symmetric). No permutation group action or equivariance law is claimed.

---

## 4. Polarized Operad `(O^+, O^-)` & Fail-Closed Refusal Codes

The operation set partitions by polarity into constructive operations `O^+` (`Polarity.Plus`) and interrogative anti-operations / epistemic antibodies `O^-` (`Polarity.Minus`).

### Anti-Op / Antibody Contract

An anti-op does **not** act as an algebraic inverse `f^{-1}`. It inspects a target without mutating it and emits either `Cleared` or a typed `Refusal`:

- **Three graft sites** (inherited from `008_oeop/atlas/13`):
  - `VERTEX`: guards a single operation `op_id` at a validated `slot` index (`0 <= slot < len(op.inputs)`).
  - `EDGE`: guards a composition seam `f o_i g` at `seam_index = i`.
  - `TREE`: guards a complete composed `PlanarTree` (boundary, slice, and cycle checks).
- **Fail-closed screening rule:** When evaluating a constructive tree guarded by a set of active `O^-` detectors:
  - Every named guard's target op existence and slot/colour binding are checked **both at registration and at screening preflight against every matching node in the tree** (`GUARD_SLOT_INVALID` with zero detector calls on unknown named targets, out-of-bounds slots, or mismatched colours; explicit global guards in Rust keep `target_op_id = None, slot = None`).
  - An unavailable or crashing detector returns a typed refusal (`DETECTOR_UNAVAILABLE` / `DETECTOR_FAILED`) and **never** counts as cleared.
  - If **any** active `BLOCKING_GATE` anti-op fires, evaluation halts immediately with a typed refusal (`POLARITY_BLOCKED` or the detector's declared refusal code) and performs zero downstream constructive effects.
  - **Refusal monotonicity boundary:** Operation-local screening (`screen_tree_ops` in Python, `gate_tree_ops` in Rust, and `NodeAntiOp.checkOp` in Lean) inspects each individual `OperadOp` and preserves refusals monotonically under grafting. Whole-tree / arbitrary-`subject` screening (`screen_tree` / `gate_tree`) preserves refusal under grafting only when the detector/subject is invariant or monotone under grafting (a root-only tree predicate can clear `g(f(x))` even when `f(x)` fired).
  - **Subject preservation:** Anti-ops inspect read-only views and return findings/refusals only; they never mutate subjects or confer authority.
- **Exact rational somatic decay:** Antibody weights `w` evolve solely in exact rationals (`Fraction` in Python, `Ratio { num: i64, den: u64 }` in Rust, cleared integers in Lean) using rational decay steps `w' = w * decay_num / decay_den` (`0 < decay_num <= decay_den`). Floating-point decay weights are forbidden.

### Canonical v0.0 Refusal Codes

| Refusal Code (Python / Rust Wire Name) | Trigger Condition |
|---|---|
| `INVALID_COLOUR` | Colour name outside closed `C_10` (or non-string colour input). |
| `ARITY_MISMATCH` | `len(children) != len(op.inputs)` or leaf value count mismatch. |
| `COLOUR_MISMATCH` | Child output colour does not equal parent slot colour. |
| `SLOT_OUT_OF_RANGE` | Graft index `i < 0` or `i >= len(leaves(t))` (Lean: `outOfBoundsSlot`). |
| `INVALID_IDENTITY` | `is_identity == true` with `inputs != [output]`, `polarity != "PLUS"`, `residual_effect != "neutral"`, or `cost != 0`. |
| `EMPTY_OP_ID` | Empty `op_id` rejected in Rust `colours.rs` (Python rejects empty `op_id` with `INVENTORY_DRIFT` / `RECEIPT_TAMPERED`). |
| `DUPLICATE_OPERATION` | Duplicate `op_id` (or `anti_op_id` collision) rejected in `PolarizedOperad`, `OpResolver::new`, and inventories. |
| `COMPOSITION_LIMIT` | Input count exceeds bound (`> 128`) or `max_ops` exceeds declared bound. |
| `NO_ADMISSIBLE_PATH` | Resolver found no well-typed planar tree within budget from `inputs` to `goal`. |
| `POLARITY_BLOCKED` | An active `BLOCKING_GATE` `O^-` anti-op fired on the subject, seam, or tree (or invalid polarity string). |
| `GUARD_SLOT_INVALID` | Anti-op targets unknown named op, invalid slot index, invalid `(None, Some(slot))` global binding, or mismatched slot colour. |
| `DETECTOR_FAILED` / `DETECTOR_UNAVAILABLE` | Detector raised an error (`DETECTOR_FAILED` in Python & Rust) or was unavailable at preflight (`DETECTOR_UNAVAILABLE` in Rust `colours.rs`). |
| `EXECUTOR_FAILED` | Executor raised an error or op lacks a registered executor. |
| `SLICE_VIOLATION` | Tree contains an op, input colour, or output colour outside the caller's `AgentSlice`. |
| `NON_CONTRACTIVE` | Observed `DeltaPhi > 0` (`dilative`) where contractivity (`DeltaPhi <= 0`) is required (Rust `RefusalCode::NonContractive`; Python `ResidualStatus.NON_CONTRACTIVE`). |
| `PROTECTED_GATE` | Treg downgrade attempted on a mandatory (`protected == true`) gate. |
| `INVALID_FALSE_POSITIVE` | Treg false-positive report fails independent-checker (`checker_id == target_operation`; Lean defines `independentCheckerRequired`), 64-lowercase-hex SHA-256 evidence validation at construction or intake, or attempts to change an existing operation's `learned_detector` status. |
| `AUTHORITY_VIOLATION` | Attempt to construct a receipt or term object with `authority_effect != "None"`. |
| `INVALID_RATIONAL` | Zero denominator, negative denominator, boolean passed as integer, float input, or integer cost outside `0..=MAX_OP_COST` (`2^63 - 1`) / overflow. |
| `INVENTORY_DRIFT` | Inventory schema/enum violation or undeclared `PROPOSED`/unknown residual or port drift. |
| `RECEIPT_TAMPERED` | Receipt payload fails schema invariants (`receipt_id`, `outcome`/`refusal_code`, non-empty `op_ids`) or independent canonical JSON / `digest_sha256` replay. |

---

## 5. Deterministic Planar `OpResolver`

The v0.0 `OpResolver` searches for a shortest well-typed planar tree from an ordered input colour list `inputs` to a single `goal` colour under a bounded operation budget `max_ops`.

### Inputs & Bounds

- `inputs: List[Colour]` (ordered; length `<= 128`).
- `goal: Colour` (member of `C_10`).
- `max_ops: Nat` (non-negative integer; default bound `<= 4` unless explicitly widened within configured limit).
- `ops: List[OperadOp]` (constructive `O^+` operations available for composition; `O^-` anti-ops do not synthesize forward trees, and if an active blocking anti-op blocks the candidate, the resolver returns `POLARITY_BLOCKED`).

### Resolution Algorithm & Tie-Breaking

1. **Preflight:** Validate `goal` and every element of `inputs` belong to `C_10` (`INVALID_COLOUR`), validate bounds (`COMPOSITION_LIMIT`), and reject duplicate `op_id`s (`DUPLICATE_OPERATION`).
2. **Identity handling (fixing the legacy `Audit -> Audit` bug):**
   - If `goal` is present in `inputs`, the resolver **returns** the zero-cost identity resolution `Node(identity_op(goal), [Leaf(goal)])` (`"is_identity": true`, `"op_id": "id_<Colour>"`) matching `parity_vectors.json` rather than refusing with `NO_ADMISSIBLE_PATH`.
3. **Bounded planar search:**
   - Enumerate well-typed trees up to `max_ops` constructive operations whose leaf sequence `leaves(t)` forms an **ordered subsequence** of `inputs` (preserving planar left-to-right order and respecting multiplicity of repeated colours).
   - Cycles are bounded structurally by `max_ops` (every recursive node decrements remaining op budget by 1).
4. **Deterministic selection:**
   - Rank all valid candidate trees by `(non_identity_op_count, canonical_sorted_json(tree))` in ascending lexicographic order.
   - Return the unique minimum candidate, or fail closed with `NO_ADMISSIBLE_PATH` if the candidate set is empty.
5. **Polarized gate check:**
   - If active `O^-` guards are supplied to the resolver/runner, screen the selected tree before returning/executing; any active `BLOCKING_GATE` hit returns `POLARITY_BLOCKED`.

---

## 6. `AgentSlice` Capability Confinement & Four Swarm Wings

Multi-agent least privilege partitions operations across four orthogonal **Swarm Wings**:

| Swarm Wing | Primary Colour Focus (Reference) | Role Boundary |
|---|---|---|
| `Techne` | `Code`, `State`, `Contract` -> `Code`, `Audit` | Software architecture, compilers, deterministic code & tests |
| `Panepistimion` | `Paper`, `Proof`, `Ledger` -> `Paper`, `Proof`, `Audit` | Mathematical rigor, Lean 4 proofs, classical prose & ledgers |
| `Ooutwire` | `Audit`, `State`, `Ledger` -> `Diagram`, `Audit` | Dialectical critique, gauge breaks, assumption checks |
| `Thanatos` | `Paper`, `Proof`, `Code`, `Contract` -> `Audit`, `Receipt` | Truth firewall, claim hygiene, promotion firewall, receipts |

### `AgentSlice` Contract

```text
AgentSlice {
  agent_id: String,
  wing: SwarmWing,
  licensed_operations: Set[String],
  allowed_inputs: Set[Colour],
  allowed_outputs: Set[Colour]
}
```

### Confinement Rule & Composition Closure

An operation `op` is permitted under `slice` iff:
1. If `op.is_identity == true` (with valid `inputs == [c]`, `output == c`), it is permitted whenever `c in slice.allowed_inputs` and `c in slice.allowed_outputs` (or unconditionally if the slice leaves colour sets unrestricted — in v0.0, **explicit colour sets are enforced** so an agent restricted to `{Code, Audit}` cannot route `Proof` even through `id_Proof`).
2. Otherwise:
   - `op.op_id in slice.licensed_operations`,
   - `op.capability_slice == slice.wing` (when wing confinement is enabled),
   - every `c in op.inputs` satisfies `c in slice.allowed_inputs`, and
   - `op.output in slice.allowed_outputs`.

A `PlanarTree` `t` is confined to `slice` iff every `Leaf(c)` satisfies `c in slice.allowed_inputs` (or `c in slice.allowed_outputs` for root leaf) and every `Node(op, children)` has `op` permitted under `slice` and every child recursively confined to `slice`.

**Closure theorem (proved in Lean 4.33.0, tested in Python & Rust):** If `t` and `u` are confined to `slice` and `t o_i u` succeeds, then `t o_i u` is confined to `slice`.

---

## 7. Exact Rational Residual Contractivity & Treg Supervision

**Zero-float invariant:** Every numeric quantity in residual tracking, somatic decay, and Treg supervision uses exact integer / rational arithmetic (`Nat`/`Int` cleared denominators in Lean, `fractions.Fraction` in Python with `bool` rejected, `Ratio { num: i64, den: u64 }` normalized by `gcd` with checked arithmetic in Rust). Floating-point types and literals are banned.

### 7.1 Residual Contractivity (`DeltaPhi <= 0`)

Given exact rational defect potentials `phi_before` and `phi_after` (with `phi_before >= 0`, `phi_after >= 0`):

$$\Delta \Phi = \Phi_{\mathrm{after}} - \Phi_{\mathrm{before}}$$

- **Single-step classification:**
  - `DeltaPhi < 0` -> contractive step (`contractive`),
  - `DeltaPhi == 0` -> neutral step (`neutral`),
  - `DeltaPhi > 0` -> expansive step (`dilative`; classified `NON_CONTRACTIVE` / refused with `NON_CONTRACTIVE` where contractivity is required).
- **Additive tree composition:** Composing operations whose individual residual changes satisfy `DeltaPhi_k <= 0` yields total residual change `sum(DeltaPhi_k) <= 0` (proved in Lean 4.33.0).
- **3-Run Empirical Audit Window (`ResidualTracker`):**
  - `PROVISIONAL`: `< 3` recorded observations, all with `DeltaPhi <= 0`.
  - `CONTRACTIVE_OBSERVED`: `>= 3` consecutive recorded observations with `DeltaPhi <= 0` (and at least one or all non-expansive per declared profile; zero `DeltaPhi > 0` regressions).
  - `NON_CONTRACTIVE`: any observation with `DeltaPhi > 0`.
  - **Claim boundary:** `CONTRACTIVE_OBSERVED` records finite fixture history only; it does not establish contractivity on unseen inputs.

### 7.2 Regulatory Treg Supervision (`TregSupervisor`)

Prevents autoimmune paralysis by monitoring over-aggressive learned `O^-` anti-ops without weakening mandatory safety gates.

- **Fixed canonical parameters (defaults):**
  - Tolerance threshold: $\tau = \frac{2}{5}$ (`40%`), exact rational.
  - Sample floor: $N_{\min} = 3$.
- **Observation rules:**
  - `protected == true` gates refuse Treg downgrade (`PROTECTED_GATE`).
  - False-positive reports carry `CheckedFalsePositive(target_operation, subject_sha256, checker_id, evidence_sha256)`:
    - Enforced **both** on construction (`CheckedFalsePositive.create` / `__post_init__` / `CheckedFalsePositive::new`) and at supervisor intake (`TregSupervisor.record_step` / `record_event`) before updating deduplication or counters.
    - Must satisfy `checker_id != target_operation` (`INVALID_FALSE_POSITIVE`).
    - Both hashes must be exact 64-character lowercase hex strings (`INVALID_FALSE_POSITIVE`; trailing newlines and whitespace are rejected).
    - Deduplicated per `(target_operation, subject_sha256)` so repeated reports on one subject cannot inflate toxicity.
  - Per-operation `learned_detector` status is pinned on the first non-protected observation for `target_operation`; conflicting transitions refuse with `INVALID_FALSE_POSITIVE` without mutating state.
  - Non-suppressed or uncorroborated steps do not dilute or inflate `total_suppressed`.
- **Exact downgrade criterion (strict inequality):**
  Let $N = N_{\mathrm{suppressed}}$ and $U = N_{\mathrm{false\_positive}} = N - N_{\mathrm{danger\_confirmed}}$ (with $0 \le U \le N$).
  Toxicity is $T = \frac{U}{N}$.
  Downgrade from `BLOCKING_GATE` to `DIAGNOSTIC_ONLY` triggers **iff**:
  $$N \ge 3 \quad \land \quad \frac{U}{N} > \frac{2}{5} \iff N \ge 3 \quad \land \quad 5 \cdot U > 2 \cdot N$$
  - Boundary check: $N = 2, U = 2$ ($T = 1$) does **not** downgrade (below sample floor).
  - Boundary check: $N = 3, U = 1$ ($T = 1/3$, $5 < 6$) stays `BLOCKING_GATE`.
  - Boundary check: $N = 5, U = 2$ ($T = 2/5$, $10 \not> 10$) stays `BLOCKING_GATE` (strict `>`).
  - Boundary check: $N = 5, U = 3$ ($T = 3/5$, $15 > 10$) and $N = 3, U = 2$ ($T = 2/3$, $10 > 6$) **downgrade** to `DIAGNOSTIC_ONLY` and emit a non-authority `TregReceipt`.

---

## 8. Sovereign Non-Authority Deliberation Receipts

Every operad execution, composition audit, and Treg downgrade emits an immutable, content-addressed receipt obeying the sovereign non-authority invariant:

$$\forall R,\quad R.\text{authority\_effect} = \text{"None"}$$

Constructing a receipt with any other `authority_effect` fails closed (`AUTHORITY_VIOLATION` in Python/Rust; unrepresentable via single-constructor `AuthorityEffect.none` in Lean).

### Canonical JSON & SHA-256 Digest Profile

To ensure byte-identical digests across Python and standalone Rust without external libraries:

1. **Key ordering:** Object keys sorted lexicographically by Unicode code point (ASCII keys in v0.0).
2. **Separators:** Compact `","` between items and `":"` between key and value (no insignificant whitespace).
3. **Encoding:** UTF-8 without BOM; standard JSON string escaping where ASCII control chars `< 0x20`, `U+007F` (`\u007f`), and code points `> 0x7f` are escaped to match Python `ensure_ascii=True`.
4. **Numbers & rationals:** Integers serialized as JSON integers; exact rationals serialized as canonical reduced strings `"<num>/<den>"` (e.g., `"2/5"`, `"1/1"`, `"3/32"`, matching `parity_vectors.json`). Zero floats.
5. **Digest:** Lowercase 64-hex SHA-256 (`digest_sha256`) computed over the UTF-8 bytes of the canonical JSON payload **excluding** the `digest_sha256` field itself.

*Honesty note:* This is the named v0.0 sorted-compact-JSON SHA-256 profile (consistent with `008_oeop/atlas/27`), not a claim of full RFC 8785 IEEE-754 float serialization (since floats are banned).

### Core `DeliberationReceipt` Wire Fields

```json
{
  "authority_effect": "None",
  "input_colours": ["Code", "State"],
  "input_digest": "<64-hex sha256>",
  "inventory_digest": "<64-hex sha256>",
  "op_ids": ["compile_receipt", "lint_code"],
  "outcome": "OK | REFUSED",
  "output_colour": "Receipt",
  "receipt_id": "rcpt-parity-001",
  "refusal_code": null,
  "terms": ["closed_c10", "non_authority", "planar_order"],
  "tree_digest": "<64-hex sha256>"
}
```

The digest `digest_sha256 = sha256(canonical_json(payload))` is stored alongside the payload in the serialized receipt object (`to_dict()` / `fields`) and verified independently by recomputing `canonical_json(payload)` and checking digest equality plus `authority_effect == "None"` (returning `RECEIPT_TAMPERED` on mismatch or `AUTHORITY_VIOLATION` on non-`"None"` authority).

---

## 9. Cross-Language Parity Contract (`parity_vectors.json`)

Python (`../code/pfp_operads/`) and standalone Rust (`../code/rust/`) validate identical behavior against the shared fixture file `../code/tests/parity_vectors.json`, covering at minimum:

1. **Planar composition & normalization vectors:** Valid multi-arity grafts, left/right unit reductions, sequential & parallel associativity pairs, and hostile refusal cases (`SLOT_OUT_OF_RANGE`, `COLOUR_MISMATCH`, `ARITY_MISMATCH`, `INVALID_IDENTITY`).
2. **Resolver vectors:** Shortest-tree selection, deterministic canonical-JSON tie-breaking, identity resolution (`goal in inputs`), ordered repeated-colour inputs, `NO_ADMISSIBLE_PATH`, and `POLARITY_BLOCKED`.
3. **Capability slice vectors:** Confined composed trees (`OK`) vs. unpermitted op or colour escape (`SLICE_VIOLATION`).
4. **Exact rational Treg & residual vectors:** `N=2` (`100%` FP -> no downgrade), `N=3` (`1/3` -> `BLOCKING_GATE`), `N=5` (`2/5` exact boundary -> `BLOCKING_GATE`), `N=5` (`3/5` -> `DIAGNOSTIC_ONLY`), `N=3` (`2/3` -> `DIAGNOSTIC_ONLY`), `PROTECTED_GATE`, 3-run `PROVISIONAL` -> `CONTRACTIVE_OBSERVED`, and `DeltaPhi > 0` -> `NON_CONTRACTIVE`.
5. **Receipt digest vectors:** Exact byte-identical canonical JSON strings and 64-hex SHA-256 digests verified by both Python `hashlib.sha256` and Rust FIPS 180-4 SHA-256.

---

## 10. Claim Discipline Summary

1. **What this document supports:** The unified v0.0 specification, closed `C_10` vocabulary, operadic law statements, exact rational Treg/residual formulas, refusal taxonomy, and cross-language parity contract shared by Lean, Python, and Rust.
2. **What it does not support:** Claims of symmetric operad equivariance, arbitrary host-function behavioral equivalence, production authority, or DAG promotion.
3. **Narrowest defensible claim:** Defines a single, zero-float, non-authoritative coloured planar polarized operad kernel specification on declared `terms`.
4. **Next check needed:** Independent verification of the Lean 4.33.0 standalone elaboration, Python `unittest`, Rust `cargo test --offline`, and `parity_vectors.json` byte-for-byte agreement.
