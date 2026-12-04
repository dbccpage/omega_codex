## Answer and evidential scope

**Question:** Does DER-07/TFQ-0514’s minimum of two admitted S(3) response items force a positive increase—especially exactly one—in primitive glyph types?

**Answer:** **No.** It establishes a minimum in an admitted four-constructor response grammar. It does not establish a lower bound for serialized glyph inventories. With complete, separately framed unary words and a length decoder, the two response items can be encoded using only the existing glyph `a`. A native S(n)-grammar glyph minimum remains unresolved.

No repository, Lean, or Rust commands were executed. The calculations and replays below use the supplied excerpts; cited theorem bodies were not supplied or rerun.

## Sources, terms, and warnings

### DER-07

- Snapshot/claim revision: `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`
- Exact source: `dag/derivation_dag.json:11191`
- Blob SHA-256: `b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a`
- Defined-on terms:
  - `S0_lean_core_host`, supplied by `OWE-01`: Lean’s type-theoretic host is admitted, not derived from an initial inscription.
  - `S5_additive_cost_target`, supplied by `OWE-03`: additive arity/cochain pricing is likewise an admitted cost convention.
- `negative_witnesses` is empty.
- The statement itself supplies the RT-01 scope countermodel:
  ```text
  [newForm 1, newForm 1, newInst 0 [0]]
  ```
  With `phi(1)=0` and response length not fixed to two, it separates the pair with arity sum zero.
- Missing-evidence warning: a Lean receipt is present and reported verified, but:
  - `rust_checks: []`
  - `verification_mode: NONE`
  - `rust_current_receipt: false`
  - no native Rust check is registered
  - `human_reviewed: false`

Thus the structured evidence supports a Lean receipt, not a current registered Rust verification, despite the broad `LEAN4_AND_RUST_VERIFIED` status label.

A two-edge dependency trace is:

```text
OWE-01 --supplies S0_lean_core_host--> DER-06
DER-06 --supplies Regime4 separation--> DER-07
```

There is also a direct `OWE-01 → DER-07` term-supply edge, while `OWE-03 → DER-07` supplies the cost target. One layer below DER-06, `DER-02` supplies two-position machinery and `DER-05` supplies the kernel/quotient bridge.

### TFQ-0514

Repository excerpt revision: `4b4a7047869b1e378c9a4c0eeb54175c83df56a5`

Exact span:

```text
dag/derivations/05_mssn_sn/tfq_0514_sn3_cost_two_unary_mark.md:1–48
```

Header:

- Stage: `MSSN_SN`
- Status: `SOURCE_RECORD`
- UUID: `b6c3cbd8-ff69-500b-933a-29bcc3cbf6a1`
- Parent: `TFQ-0513`

`SOURCE_RECORD` is TFQM’s source classification, not an independent proof receipt. The dossier admits the grammar

```text
NewDatum, NewForm, NewInst, NewRuleAll
```

and the costs `mu1` and `mu2`. It explicitly warns that a binary edge merely ties under item count, that calling it an “edge” adds semantics, and that a fixture value `cost_floor = 2` does not prove minimality.

The dossier cites:

- `.../lean4/Derivation/Minimality.lean::cost1_insufficient_general`
- `.../lean4/Derivation/Minimality.lean::mu2_unique`
- `.../lean4/Derivation/MinimalityF.lean::mu2_unique_F`
- `.../code/rust/src/minima.rs::min_responses`

No theorem-body line spans or execution output were supplied, so those are inspectable locations rather than proofs rerun here.

Other supplied spans are:

- Counting controls:  
  `atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md:13–46`, revision `4b4a704…`
- Reading cautions:  
  `education/002_sn/reading_guide.md:1–47`, revision `4b4a704…`
- S(n) grammar guide: revision `5f82485f643f6ed0be130d170f2d2ecac7887490`; no text or exact line span was supplied.

These revisions should not be conflated.

## Participants and permitted observations

There is no encounter dialogue in the supplied records. I therefore preserve the source labels exactly:

- The dossier names the opaque presentations **`<a>`** and **`<ab>`**.
- The formal target endpoints are indexed `0` and `1`.
- Reading `L` has the demanded pair; reading `F` retains a third datum.

Genesis treats `<ab>` as one opaque token. The reading guide says the local S(n) parser treats the same spelling differently, so an explicit parser map is required before counting its characters as primitive glyphs.

| Case | Participants and available operations |
|---|---|
| One-glyph control | A sender chooses among three outcomes; a receiver sees exactly one glyph identity. No length, repetition, timing, framing, or position channel. |
| Complete-word control | The receiver obtains a complete finite word, is told where it ends, and may count its length. |
| S(3) formal response | A response builder supplies an ordered list of admitted grammar items; the observer compares the resulting endpoint profiles. Constructor tags, indices, tuples, and execution are grammar-level operations. |
| Encoding below | The reader receives two separately framed complete records, counts lengths, applies a fixed length-to-AST decoder, and executes the decoded items in order. |

## Control 1: exactly one glyph

Start with \(G_0=\{a\}\). If \(k\) fresh glyph types are added, there are \(1+k\) possible one-glyph reports. Three distinguishable outcomes require an injection

\[
\{x_1,x_2,x_3\}\hookrightarrow G,
\]

hence

\[
1+k\ge 3,\qquad k\ge 2.
\]

Every cheaper inventory fails:

- \(k=0\): only `a`, hence one report;
- \(k=1\): only two glyph identities, hence at most two reports.

The lower bound is attained by one enlargement adding `b` and `c`:

```text
x1 ↦ a
x2 ↦ b
x3 ↦ c
```

Therefore the exact minimum is **two fresh glyph types**.

## Control 2: complete words

Keep \(G_0=\{a\}\), but supply complete-word boundaries and a length reader:

```text
x1 ↦ a
x2 ↦ aa
x3 ↦ aaa
```

Their lengths \(1,2,3\) distinguish the outcomes, so the minimum fresh-glyph cost is **zero**.

The end-of-word event and length operation are genuine capabilities. Under the declared fresh-glyph-type tariff they add no glyph type. If an operation-inclusive tariff prices framing, counting, or decoding, that price must be added; no such numerical prices were supplied.

The witness-tower excerpt says these spellings are accepted at the MSS `word` start, while even bare `a` fails the S(n) flat `sn_presentation`. This control therefore is not evidence of a native S(n) parse.

This is the closest counterexample to the inference that “three distinguishable reports force fresh glyphs”: changing only the report discipline from one glyph to a known-end word reduces the minimum from two fresh types to zero.

## Actual S(2)-to-S(3) replay

Initially the target pair has no separating forms or instances. Use

```text
Δ = [newForm 1, newInst 0 [0]]
```

Replay:

1. `newForm 1` creates unary form index `0`.
2. `newInst 0 [0]` places endpoint `0` in that form’s extension.
3. The resulting observation is true at `0` and false at `1`.

| Endpoint | New unary observation |
|---|---:|
| `0` | true |
| `1` | false |

The retained third datum in reading `F` may remain unmarked; it does not prevent separation of `0` and `1`.

Under item count,

\[
\mu_1(\Delta)=2.
\]

Under the dossier’s lexicographic cost,

\[
\mu_2(\Delta)
 =(\text{items},\text{new-form arity sum})
 =(2,1).
\]

The cited theorem `cost1_insufficient_general` supplies the formal lower bound that no valid zero- or one-item response separates the pair. Informally, a form without an instance marks neither endpoint, while an instance cannot mark an endpoint before a form exists; the cited theorem is the inspectable source for the exhaustive `NewDatum`/`NewRuleAll` cases.

Binary links and self-loops can tie at item cost two. The arity component selects the unary mark only under the packet’s positive-unary and strictly-higher-arity hypotheses.

## Encoding and the two ledgers

Using the complete-word convention, send two separately completed records:

```text
sendWord(a)  ↦ newForm 1
sendWord(aa) ↦ newInst 0 [0]
```

The constructor names, indices, brackets, and tuple are constants produced by the decoder; they are not transmitted as hidden glyphs.

### Ledger 1 — admitted response items

| Admission | Count | Effect |
|---|---:|---|
| `newForm 1` | 1 | Introduces the unary form |
| `newInst 0 [0]` | 1 | Marks endpoint `0` |
| **Total** | **2** | Separates `0` from `1` |

### Ledger 2 — primitive glyph types

| Record | Glyph occurrences | Types used | Fresh types |
|---|---:|---|---:|
| `a` | 1 | `{a}` | 0 |
| `aa` | 2 | `{a}` | 0 |
| **Combined** | **3** | **`{a}`** | **0** |

This encoding requires:

1. a completion event for each record;
2. a length reader;
3. the fixed length-to-AST decoder;
4. ordered execution of the two decoded items.

If those operations are supplied, the fresh-glyph cost is zero. If they are newly priced operations, their total cost is unresolved.

Without record boundaries, concatenation gives `aaa`, and this particular itemwise code is ambiguous. That only refutes this spelling under an unframed-stream convention; it does not exclude every old-alphabet encoding. A complete response could, for example, be assigned a unary length by an agreed enumeration of response ASTs.

The encoding is external and is **not** claimed to parse as native `sn_presentation`.

## What would force exactly one more glyph?

For example, add the extra premises that:

- every response item is represented by exactly one glyph;
- decoding is uniform and position-independent;
- parser state and contextual decoding are forbidden;
- the two distinct AST items require distinct codewords.

Then `{a}` provides only one codeword, so it cannot encode both items. Adding `b` suffices:

```text
a ↦ newForm 1
b ↦ newInst 0 [0]
```

Under those additional premises, the increment is exactly \(+1\). They are not conclusions of DER-07 or TFQ-0514.

A native exact-\(+1\) theorem still needs:

1. the actual retained S(2) glyph inventory;
2. an explicit parser map for opaque `<a>` and `<ab>`;
3. the complete legal serialization language and boundary rules;
4. the reader’s available operations and side channels;
5. prices for any new framing, length, indexing, or decoding operation;
6. a lower bound excluding **every** permitted encoding over the old inventory;
7. a working native encoding after adjoining one glyph;
8. preservation of all earlier agreed readings.

Finally, DER-07’s own scope countermodel

```text
[newForm 1, newForm 1, newInst 0 [0]]
```

shows that if `phi(1)=0` and response length is unrestricted, a three-item, two-form separator has arity sum zero. It does not refute the two-item `mu1` lower bound; it prevents extending the packet’s arity-based uniqueness claim outside its stated hypotheses.

Thus the inspectable result is a **two-admitted-item minimum**. A positive primitive-glyph increment, particularly in the native S(n) grammar, remains unproved.