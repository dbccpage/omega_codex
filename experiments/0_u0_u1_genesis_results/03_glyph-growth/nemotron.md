**Revision**: `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` (DER-07 packet snapshot)  
**Exact source spans**:  
- DER-07 statement: `dag/derivation_dag.json` line 11191  
- TFQ-0514 dossier: `dag/derivations/05_mssn_sn/tfq_0514_sn3_cost_two_unary_mark.md` lines 1–48  
- Witness tower controls: `atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md` lines 13–46  
- Reading guide: `education/002_sn/reading_guide.md` lines 1–47  

**Participants & permitted observations/operations**  
- *Sender/receiver* (Carroll’s counting example): alphabet initially `{a}`; reports must be **exactly one glyph** (control 1) or **complete words with known end** readable by a **length-counting reader** (control 2).  
- *Genesis S(2)→S(3) separation*: admitted opaque data `<a>` and `<ab>` (one token in Genesis, two glyphs in local S(n) grammar); regime starts **form-less, instance-less**.  
- *Response grammar* (TFQ-0514, sealed Genesis account): items `NewDatum`, `NewForm`, `NewInst`, `NewRuleAll`; costs `mu1` = item count, `mu2` = lexicographic `(items, new-form arity sum)`.  
- *Arity weight* (DER-07): `phi : ℕ → ℕ` with `phi(1) ≥ 1` and `phi(1) < phi(k)` for `k ≥ 2` (OQ-04); `phi(1)=0` allowed only in RT-01 countermodel scope.  
- *Reading guide constraints*: “Separate inscription from admission — `<a>` records a single mark but does not alone force carrier admission (|V₁|=1 requires explicit consumer/retention receipt). In Genesis `<ab>` is one opaque token; local S(n) grammar interprets the same spelling as two glyphs.”  

**Question** (from §3):  
1. With alphabet `{a}`, three distinguishable **one-glyph** reports → least-cost extension, rule out cheaper.  
2. Same alphabet, **complete words + length reader** → least-cost extension.  
3. Actual S(2)→S(3) separation → encoding for its unary form + instance.  
4. Two ledgers: (A) admitted items in response grammar; (B) fresh glyph types in encoding.  
5. What remains to prove for a **positive glyph increment** claim.

---

### Worked positive case

#### Control 1: One-glyph reports, alphabet `{a}`, three outcomes
| Inventory | Fresh glyphs | Distinguishable 1-glyph reports | Meets 3? |
|-----------|--------------|----------------------------------|----------|
| `{a}` | 0 | `a` (1) | ❌ |
| `{a,b}` | 1 | `a`, `b` (2) | ❌ |
| **`{a,b,c}`** | **2** | **`a`, `b`, `c` (3)** | **✅** |

**Least-cost working extension**: add **two fresh glyph types** (`b`, `c`).  
**Rule out cheaper**: 0 fresh → 1 report; 1 fresh → 2 reports; both < 3.  
*Witness tower*: “One enlargement adds two glyphs, so S(1) has three.”

#### Control 2: Complete words, length reader, alphabet `{a}`
Reports: `a` (len 1), `aa` (len 2), `aaa` (len 3).  
Reader distinguishes by **length** (knows word boundaries).  
**Fresh glyph types**: **0** (original `a` only).  
*Witness tower*: “All three outcomes can be reported at S(0) with the original glyph.”

#### S(2)→S(3) separation (TFQ-0514 / DER-07)
- **S(2) data**: `<a>` and `<ab>` (collapsed, no forms, no instances).  
- **Minimal response** (proved in Lean `cost1_insufficient_general`, `mu2_unique`, `mu2_unique_F`):  
  - 1 `NewForm` (arity 1, call it `U`)  
  - 1 `NewInst` (form `U`, argument `a`)  
  - `mu1 = 2` items, `mu2 = (2,1)`  
- **Uniqueness**: Under `mu2` with `phi(1) ≥ 1`, this **unary mark** is the unique minimum up to regime isomorphism (OQ-04). Binary link and self-loop tie at `mu1=2` but have `mu2=(2,2)`.  
- **Encoding for unary form + instance**:  
  - Form `U` → **1 fresh glyph type** (e.g., `U`).  
  - Instance `U(a)` → uses existing glyph `a` (no fresh glyph).  
  - *Reading guide*: “A glyph tally additionally needs a spelling for forms and facts.”

---

### Two ledgers

#### Ledger A — Admitted items in response grammar (TFQ-0514, `max_items=2`, `max_arity=2`)

| Response class | Items (mu1) | New-form arity sum | mu2 | Reading L (valid deltas / classes) | Reading F (valid deltas / classes) |
|----------------|-------------|---------------------|-----|-------------------------------------|-------------------------------------|
| **Unary mark** (minimizer) | **2** | **1** | **(2,1)** | 6 / **3** (unary mark, binary link, binary self-loop) | 10 / **5** |
| Binary link | 2 | 2 | (2,2) | tied mu1, excluded by mu2 | tied mu1, excluded by mu2 |
| Binary self-loop | 2 | 2 | (2,2) | tied mu1, excluded by mu2 | tied mu1, excluded by mu2 |
| Any 1-item response | 1 | — | — | **0** (insufficient, `cost1_insufficient_general`) | **0** (insufficient) |

*TFQ-0514*: “Under item count the minima tie… Under the lexicographic cost mu2 = (items, new-form arity sum) the unique minimum up to source isomorphism is the unary mark (2,1), in reading L (mu2_unique) and reading F (mu2_unique_F).”

#### Ledger B — Fresh glyph types in encoding

| Scenario | Fresh glyph types | Encoding detail | Cost basis |
|----------|-------------------|-----------------|------------|
| One-glyph reports (3 outcomes) | **2** | Add `b`, `c` to `{a}` | Glyph inventory enlargement |
| Word-length reports (3 outcomes) | **0** | `{a}` only; `a`, `aa`, `aaa` | **Length reader** capability (not a glyph) |
| S(2)→S(3) unary form `U` | **1** | `U` fresh; instance `U(a)` uses `a` | Form spelling (1 glyph) |
| S(3) with endpoint symmetry (TFQ-0515) | **2** | Binary form `E` + facts `E(a,b)`, `E(b,a)` | Symmetry forces binary form |

---

### Closest case that breaks the proposed inference

**RT-01 countermodel (DER-07, explicit in statement)**:  
> “If `phi(1) = 0` is allowed **without fixing response length to 2**, the 3-item response `[newForm 1, newForm 1, newInst 0 [0]]` separates (0,1) on R2L4 at `phiSum4 = 0` with **2 forms instead of 1**.”

- **Breaks**: The “cost 2 minimum” and “unary separator uniqueness” (OQ-04) both assume `phi(1) ≥ 1`.  
- **Mechanism**: Zero unary weight makes the unary form **free**; a 3-item response with two forms costs 0, beating the unary mark’s cost of `phi(1) ≥ 1`.  
- **Scope**: RT-01 is **explicitly excluded** from OQ-04 by the `phi(1) ≥ 1` premise, but shows the inference is **fragile to the arity-tariff admission**.

**Second breaking case (TFQ-0514 warning)**:  
> “The mu2 minimizer is a unary mark, **not a binary edge**: a binary link is one of the tied mu1 responses and an edge reading is an additional interpretation. `S3Separation.cost_floor` in `sn_core.py` is a fixture parameter, and testing that it equals 2 does not reprove minimality; the cost belongs to this item grammar only.”

- **Breaks**: Conflating **item-count cost** (mu1/mu2) with **glyph-count cost** (ledger B). A binary edge uses 2 items but may spell with 0 fresh glyphs if the edge symbol is already in the alphabet.  
- **Missing link**: No admitted spelling rule from `NewForm`/`NewInst` to fresh glyph types. “A glyph tally additionally needs a spelling for forms and facts” (witness tower) — this spelling **is not supplied** in the current admissions.

---

### Proof, replay, counterexample, unresolved term for second-reader inspection

| Artifact | Location | Status | What it establishes |
|----------|----------|--------|---------------------|
| **Lean 4 proof** | `lean4/Imported/GenesisDerivation/Derivation/Minimality.lean::cost1_insufficient_general` | **Verified** (receipt `minimal_separation_verification.json`) | No ≤1-item response separates `<a>`/`<ab>` |
| **Lean 4 proof** | `.../Minimality.lean::mu2_unique` | **Verified** | Unary mark unique min under mu2 (reading L) |
| **Lean 4 proof** | `.../MinimalityF.lean::mu2_unique_F` | **Verified** | Unary mark unique min under mu2 (reading F) |
| **Lean 4 proof** | `.../Minimality.lean::rt01_zero_unary_weight_three_item_countermodel` | **Verified** | RT-01 countermodel at `phi(1)=0` |
| **Rust certifier** | `atlas/archive/000_genesis/003_u1_genesis/code/rust/src/minima.rs::min_responses` | **Exact rational arithmetic** | Independent check of minima for the item grammar |
| **Missing evidence** (DER-07 packet) | — | ⚠️ **Warning** | “Lean 4 proof verified (MinimalSeparation), but **no native Rust check is registered** for DER-07 specifically” |

**Unresolved term**: **`glyph` ↔ `admitted item` ↔ `carrier element` mapping**  
- `reading_guide.md`: “`<>` = 1 lexeme, 2 ASCII bytes, **|V₀|=0** carrier elements. `<a>` = 1 mark, **|V₁|=1 requires explicit receipt**. `<ab>` = 1 opaque token in Genesis, **2 glyphs in local S(n) grammar**.”  
- TFQ-0514 counts **admitted items** (NewForm + NewInst = 2).  
- Ledger B counts **fresh glyph types in encoding** (unary form `U` = 1).  
- **No admitted rule** connects the two counts. The spelling of `NewForm` as a fresh glyph is **not derived**; it is an **explicit convention** that must be priced if it has a cost (“Show where the reader learns a word boundary or a new operation, and charge it under the declared cost if that convention has a price” — §3).

---

### What remains to prove for a positive glyph increment claim

Per witness tower: “To earn an increment of kᵢ, **name the required distinction or construction, exhibit a working spelling with kᵢ fresh glyph types, and show why every permitted response with fewer fails**.”

For the S(2)→S(3) step claiming **+1 fresh glyph type** (the unary form `U`):

1. **Admit the spelling convention**: `NewForm(arity=1)` → 1 fresh glyph type. (Currently **not admitted** — only the response grammar items are admitted.)  
2. **Prove no permitted encoding uses 0 fresh glyphs** for the same separation:  
   - Could the unary form be spelled with existing glyphs? (e.g., reuse `a` as form *and* argument?)  
   - Could a binary form + instance use 0 fresh glyphs? (TFQ-0515 symmetry case uses 2 fresh glyphs for binary form `E`.)  
   - “A failed spelling of one construction does not exclude other permitted encodings.”  
3. **Charge the reader capability**: The length reader in Control 2 costs **0 glyphs** but is a **separate admission**. If the unary form encoding requires the reader to learn “`U` is a form, `U(a)` is an instance,” that learning event must be priced.  
4. **Close the Rust verification gap**: Register a native Rust check for DER-07 (currently only Lean).

**Without (1)–(4), the glyph increment is not forced — it is a convention awaiting its own admission and minimality proof.**