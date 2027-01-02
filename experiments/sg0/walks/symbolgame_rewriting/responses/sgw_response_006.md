# SGW-006 · OpenRouter proposal

Model `tencent/hy4.1-flash` · finish `stop` · `17097` tokens · cost `$0.003793272`.

Independent controls were not run by the model dispatch.

## Result

**Proposed result, not an executed check.** For SGW-006/G0, define one canonical byte-length encoding and two exact rational cost reports:

1. **Canonical length encoding:** `LE32-FRAME`
   For any octet string `x`, define:

   `F(x) = U32BE(|x|) || x`

   where `U32BE(n)` is the exact 4-byte big-endian unsigned encoding of `n`, and `|x|` is the number of serialized octets in `x`.
   Therefore:

   `|F(x)| = 4 + |x|`

   Count the 4-byte prefix as charged bytes. Do not count tokens, characters, decoded text, display width, or unframed internal state.

2. **Standalone workload cost report**
   For each response `i`, require charged octet strings:

   - `D_i` = decoder bytes,
   - `K_i` = dictionary bytes,
   - `P_i` = payload bytes.

   Canonical standalone record:

   `S_i = F(D_i) || F(K_i) || F(P_i)`

   Byte cost:

   `L_i = (4 + |D_i|) + (4 + |K_i|) + (4 + |P_i|) = 12 + |D_i| + |K_i| + |P_i|`

   Let `N` be the total number of attempted answers, including nonresponses. Let `R` be the number of responses. For wire-silent nonresponses, numerator contribution is `0`, denominator contribution is `1`.

   Standalone total:

   `B_standalone = Σ_{i∈R} L_i`

   Standalone exact rational mean:

   `B_standalone / N`

   The denominator is always `N`, including nonresponses. Do not replace `N` with `|R|`.

3. **Shared-decoder workload cost report**
   Require one shared charged decoder byte string `D*` and one shared charged dictionary byte string `K*`, plus one charged payload byte string `P_i*` for each response `i`.

   Canonical shared byte stream:

   `S_shared = F(D*) || F(K*) || Π_{i∈R_order} F(P_i*)`

   Byte cost:

   `B_shared = (4 + |D*|) + (4 + |K*|) + Σ_{i∈R} (4 + |P_i*|)`

   Shared exact rational mean:

   `B_shared / N`

   Again, the denominator is `N`, including nonresponses.

4. **Stop rule**
   If any required charged byte string for a response is missing, return `COST_UNASSESSED`. A wire-silent nonresponse is not a missing charged byte; it remains in the denominator with zero numerator contribution. If nonresponse wire status or emitted bytes are unclear, that is unresolved and must be adjudicated from raw evidence.

**Executed checks:** None. No raw bytes, repository fixture, pins, or control computation have been loaded or executed in this response. Both controls below are **NOT EXECUTED**.

---

## Exact contract

**Proposed exact contract for the independent custodian.** The custodian’s frozen raw evidence and fixed decision table are authoritative; nothing here asserts an actual fixture, pin value, or computed cost.

### Byte and rational semantics

- All cost data are exact integers or exact rationals.
- Byte lengths are integers counting complete serialized octets.
- Every `F(x)` frame contributes `4 + |x|` octets.
- Per-attempt means are exact rationals of the form `B / N`.
- `N` is the total attempted-answer count, including nonresponses.
- Report `B` and `N` explicitly before any reduction. A reduced fraction may be shown only as an additional representation.
- Do not round, truncate, use floating-point decimals, or report percentages as primary data.
- If `N = 0`, no per-attempt rational mean is defined.

### Canonical encoding and parser semantics

The parser is deterministic and left-to-right.

For each frame:

1. Read exactly 4 bytes as `U32BE(n)`.
2. Require `0 ≤ n < 2^32`.
3. Read exactly `n` bytes as the frame body.
4. Charge `4 + n` bytes.
5. Reject if fewer than `4 + n` bytes remain.
6. Reject trailing unconsumed bytes after the declared record or stream.
7. Reject any use of token count, character count, decoded-answer length, or external table size as a substitute for serialized bytes.

Standalone record grammar:

`standalone_response := F(decoder) || F(dictionary) || F(payload)`

Shared stream grammar:

`shared_stream := F(shared_decoder) || F(shared_dictionary) || F(payload_1) || ... || F(payload_m)`

where `m` must equal the number of responses whose payloads are present. If nonresponse positions or response-to-payload alignment are not recoverable from pinned raw evidence, the shared stream is not parseable. A presence bitmap or ordering metadata may be added only if it is itself serialized, pinned, and charged; no such metadata is asserted here.

If raw evidence is displayed as hex, base64, JSON strings, or any other transport encoding, the custodian must decode to the pinned octet sequence under the declared source encoding and count the decoded octets, not the display text.

### Graph orientation

Fix the cost graph as **transmitter/encoder → receiver/decoder**. Only serialized bytes on this direction are charged.

- **Standalone orientation:** each response has its own directed cost path carrying `F(D_i) || F(K_i) || F(P_i)`. Decoder, dictionary, and payload for answer `i` are charged to answer `i`.

  `Encoder_i --[F(D_i)||F(K_i)||F(P_i)]--> Decoder_i -> Answer_i`

- **Shared-decoder orientation:** one shared decoder and one shared dictionary are charged once, then individual payloads fan out to responses.

  `Encoder --[F(D*)||F(K*)]--> SharedDecoder/DictionaryNode`
  `Encoder --[F(P_i*)]--> Decoder_i -> Answer_i`

The shared decoder/dictionary are upstream common nodes, not reverse edges from answers. A per-answer table that is external and uncharged is not a valid hidden node; if such a table is required to decode an answer, its bytes must be charged either once for a shared table or per answer for per-answer tables.

### What the independent evaluator must recompute

From raw evidence and the fixed decision table, the custodian must recompute:

1. `N`, the total attempted-answer count, including nonresponses.
2. `|R|`, the number of responses, and `|NR|`, the number of nonresponses, with `|R| + |NR| = N`.
3. For each standalone response: exact `D_i`, `K_i`, `P_i` octet strings and their complete framed lengths.
4. For the shared workload: exact `D*`, `K*`, and each `P_i*` octet string and their complete framed lengths.
5. All pins/digests from the raw bytes using the declared pin algorithm; no pin value is asserted in this response.
6. Parser validity: canonical `U32BE` framing, exact consumption, no truncation, no trailing bytes, correct ordering, and correct response alignment.
7. Exact rational reports:
   - `B_standalone / N`,
   - `B_shared / N`,
   - optionally exact comparison data such as `(B_standalone - B_shared) / N` or `B_standalone / B_shared` when `B_shared > 0`.
8. Control outcomes from actual bytes.
9. Final decision under the fixed decision table.

Material decision conditions:

- Missing required charged bytes for any response → `COST_UNASSESSED`.
- Present bytes failing canonical parsing or schema → schema failure.
- Positive control count mismatch → control failure.
- Negative one-token uncharged-table trick accepted as valid → control failure or contract falsification.
- Otherwise, costs are assessed under the exact rational reports above.

---

## Positive control

**Status: NOT EXECUTED.**

Control statement: a prefix-framed decoder, dictionary, and payload reproduce a byte count from actual bytes.

Proposed computation, not executed:

For a standalone response with actual octet strings `D`, `K`, `P`, the evaluator parses:

`F(D) || F(K) || F(P)`

and recomputes:

`count = |F(D)| + |F(K)| + |F(P)| = (4 + |D|) + (4 + |K|) + (4 + |P|)`

The parsed count must equal the reported count. The prefix values must equal the actual body lengths; the parser must consume all bytes.

Evidence needed to adjudicate:

1. Raw octet strings, or pinned transport encodings that decode to them, for `D`, `K`, and `P`.
2. The exact serialized byte stream being counted.
3. Declared pin values/digests, if pins are part of the frozen evidence.
4. A parser transcript showing each frame length, body length, and total byte count.
5. The reported standalone cost to compare against the recomputed count.

Adjudication:

- If the raw bytes parse under `LE32-FRAME`, exact consumption occurs, and the recomputed total equals the reported total, the positive control passes.
- If the bytes are absent, the positive control is not executed and the cost path stops with `COST_UNASSESSED` for missing charged bytes.
- If the bytes exist but the framing or count is wrong, the positive control fails.

No such computation has been performed in this response.

---

## Negative control

**Status: NOT EXECUTED.**

Control statement: give a one-token index into an uncharged per-answer table.

Proposed rejection rule:

A one-token index such as an integer or symbol ID is not a complete serialized cost unit. If decoding requires an external per-answer table that is not charged, the report has missing charged dictionary/table bytes. Under the frozen stop condition, that yields `COST_UNASSESSED`. If the table bytes are present in raw evidence but excluded from the reported cost numerator, the report fails as a schema/control violation.

Evidence needed to adjudicate:

1. The exact raw bytes of the one-token index.
2. Identification of the uncharged per-answer table it indexes into.
3. Whether that table is absent from charged raw evidence or present but omitted from the numerator.
4. The reported cost that treats the table as uncharged.
5. The fixed decision-table outcome for missing charged bytes.

Adjudication:

- If the per-answer table bytes are absent, the evaluator must not accept the one-token index as a valid cost; it must stop with `COST_UNASSESSED`.
- If the table bytes are present but excluded from the cost, the evaluator must reject the report as an incomplete serialized-byte accounting.
- If the evaluator accepts the one-token index into an uncharged table as a valid low cost, the proposed contract is falsified.

No negative-control computation has been performed in this response.

---

## Falsifiers

The proposed result would be falsified by any of the following, if adjudicated by raw evidence and the frozen decision table:

1. **Counting non-serialized units:** token count, character count, decoded-answer length, or display-text length used instead of complete serialized byte length.
2. **Omitting prefix bytes:** `|D| + |K| + |P|` reported instead of `(4+|D|) + (4+|K|) + (4+|P|)`.
3. **Omitting decoder or dictionary bytes:** charging only payload bytes.
4. **Uncharged external tables:** accepting a one-token index into a per-answer table without charging the table bytes.
5. **Dropping nonresponses from denominators:** using `|R|` instead of `N`.
6. **Treating missing charged bytes as zero:** returning a cost instead of `COST_UNASSESSED`.
7. **Noncanonical framing:** variable, ambiguous, truncated, or trailing-byte frames accepted by the parser.
8. **Wrong graph orientation:** shared decoder/dictionary charged once is treated as a reverse or hidden edge, or external decoder state is not placed on the transmitter-to-receiver cost path.
9. **Rounded rational data:** primary costs reported as decimals or rounded ratios rather than exact `B / N`.
10. **Positive-control failure:** actual prefix-framed bytes do not reproduce the reported byte count.
11. **Negative-control success:** an uncharged one-token index is accepted as a valid cost report.

---

## Unresolved obligations

1. No raw evidence has been loaded, inspected, or counted here.
2. No repository fixture is claimed to exist or be loaded.
3. Pin format, pin algorithm, and pin values must come from the custodian’s frozen evidence.
4. The authoritative values of `N`, response/nonresponse labels, and response-to-payload ordering must be pinned.
5. It remains unresolved whether nonresponses are always wire-silent. If any nonresponse emits serialized bytes, the nonresponse byte grammar and its charged length must be specified before cost execution.
6. If a shared dictionary is not supplied directly, a canonical dictionary construction rule is not yet fixed; this step only costs an explicitly supplied `D*` and `K*`.
7. If shared payload order is not recoverable from raw evidence, a serialized presence/ordering structure must be added, pinned, and charged.
8. The exact status-label names of the fixed decision table must be used by the custodian; the material conditions above are not an executed decision.

---

## Next step

SGW-007 should request or receive custodian-supplied raw byte evidence and pinned labels for one standalone positive control and one negative control. Then execute the parser and count computations entirely in the prompt, including each frame prefix and body length. If any required charged response byte string is absent, stop with `COST_UNASSESSED` rather than producing a cost report.
