## 1. Packet and provenance review

I distinguish four revision domains:

| Material | Revision or exact span |
|---|---|
| Guide | `5f82485f643f6ed0be130d170f2d2ecac7887490` |
| Supplied repository excerpts | `4b4a7047869b1e378c9a4c0eeb54175c83df56a5` |
| DER-11 / DER-370 packet snapshot and claim version | `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` |
| DER-11 canonical card | `dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md`, lines 37–48, blob `01653fb8207caf3d41628f86e177bc1e90f6447a730b469f6970c8e8b1b425e6` |
| DER-11 DAG statement | `dag/derivation_dag.json`, line 11374 |
| DER-370 DAG statement | `dag/derivation_dag.json`, line 46843 |
| DAG blob for both statements | `b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a` |
| Original outcomes | `decision_memory/receipt.json`, lines 1–89 |
| Added reference case | `decision_memory/reference_review.json`, lines 1–19 |
| Executor and reconciliation | `decision_memory/replay.py`, lines 173–230 |
| Fixture histories | `decision_memory/replay.py`, lines 231–342 |
| Retained-endorsement result | `fm/lean/U0/DecisionMemory.lean`, lines 22–89 |

The original receipt declares date `2026-12-04`, Omega base `f414db1a5c1cb9ba416cc8825ea5e37ebcdf0387`, Anomalon revision `ac4370501c60a8c1dc61d41063eaecc88799a4b1`, replay source hash `595a816701a9109460ae76452fe09405a420aa34bdc5fc5e5001a2ce34343f95`, native executable hash `4fc7969a2acb934e67f97c2a09aab44d5b76aa48c091f0bf9a45394d2073627e`, and exit code `0`.

The reference review declares prior receipt SHA-256 `dfdfb55f46daf90fbfc0143d09be5ee75537ae061217fdaf2c217f375bbe6b2f`, Omega parent `f53677d4ae7ca59a857d3e085c8a940f270ffc90`, replay hash `f72d1d21f8dc0dd6ba57efde9ad368fb02d9de00db43814c123915a162bd5d96`, 15 replayed histories, one added history, and exit code `0`.

I did **not** execute the repository command. The calculation below is independently derived from the supplied JSON and code; the exit codes above are claims in the archived receipts, not a fresh run by me.

### DER-11

DER-11 says that, on a finite history, an exact decoder from reports to answers exists exactly when the answer is constant on each attained report fiber. Its first-match decoder is invariant on the attained image but uses its fallback off-image.

Its structured `negative_witnesses` and `counterexamples_and_excluded_scope` arrays are empty. Nevertheless, the canonical passage at lines 37–48 contains an explicit counterexample:

- history list `[0]`;
- report and question are both identity on natural numbers;
- one decoder is identity;
- a second decoder changes only `5` to `6`.

Both satisfy every constraint on the list but disagree at the unobserved value `5`. Thus finite correctness does not establish equality of total decoders off-image.

### DER-370

DER-370 concerns only selection of the newest eligible replay pair:

- the observation is checked or blocked;
- the replayed action is a recheck with the same action ID;
- the newest eligible pair wins;
- later continuation markers do not change earlier replay;
- a blocked matching recheck may outrank an older completed check.

Its statement expressly leaves **receipt binding and verdict evaluation after selection**. Selecting a replay pair therefore does not establish that its evidence reference resolves, that its verdict is sound, that execution is authorized, or that an effect occurred.

DER-370 also has empty structured negative-witness and excluded-scope arrays.

### Missing-evidence warnings

For both cards:

- the Lean source and verified Lean receipt are present;
- Rust checks are registered;
- `verification_mode` is `NONE`;
- `rust_current_receipt` is `false`;
- the receipt-binding scope is `CHECK_REGISTERED_NO_EXECUTION_RECEIPT`;
- `human_reviewed` is `false`.

Thus the status label must not be reported as a fresh current Rust execution.

### Shared term and dependency edges

The shared term is `S0_lean_core_host`: Lean 4.33.0’s type-theoretic host—types, functions, inductives, equality, quotients, `propext`, and `Quot.sound`. OWE-01 supplies it; it is not derived from an initial empty mark.

The relevant paths are:

```text
OWE-01 --supplies S0--> DER-05 --derives--> DER-11
OWE-01 --supplies S0-----------------------> DER-11

DER-368 --derives--> DER-369 --derives--> DER-370
OWE-01 --supplies S0--> DER-369 / DER-370
```

DER-05 supplies the quotient-factorization parent refined by DER-11. DER-368 and DER-369 provide the acceptance-successor and successor-own-recheck setting expanded by DER-370.

No TFQ-0514 dossier header or cited proof was supplied, so I do not rely on or claim to have inspected it. The linked shared-budget proof and warrant-to-mandate essay were also not included.

## 2. Question, participants, observations, and permitted operation

The audit question is:

> **Which Woland receipt can travel to an executor?**

It decomposes into three different questions:

1. **Evidence:** What proposition does this exact finding establish?
2. **Mandate:** May this receiver perform this operation on this target?
3. **Effect:** Did the write actually occur?

The literal original fixture question is not present in the supplied spans. It is returned by:

```python
question = prepare(baseline, pack, ["candidate_sha256"])
```

I refer to it as \(Q_0\); I do not infer its exact wording.

Liv’s later question is supplied exactly:

> “Does every stage-six objection require candidate_sha256 and repair_test?”

### Participants and components

- **Liv** and **Tom** are case-specific endorsers.
- The study driver holds the in-memory grant and revision-grant sets; no named grant issuer or serialized grant receipt is supplied.
- The Woland/research-loop router emits a disposition and evidence references.
- `apply_test` is the fresh executor.
- `reconcile` is an independent exact target reader.
- The disposable effect path is `root / "applied-test-record"`.

Liv’s and Tom’s initial endorsement bytes are exactly:

```python
b'{"statement":"keep"}'
```

A withdrawal has the logical form:

```json
{"statement": "withdraw", "cite": "<that participant's current keep receipt>"}
```

Its literal serialization is unresolved because `wire` is omitted. The supplied Lean result proves the corresponding retained-memory property: a withdrawal is accepted only when it cites the current keep ID, retained memory advances equivalently to full history, and equal retained sheets preserve future joint stance. An old historical keep is therefore not a current endorsement.

### Router observations

The router sees only:

```python
{
    "accounted_critic_objections": True,
    "current_candidate_sha256": ...,
    "current_source_sha256": ...,
    "current_checker_policy_sha256": ...
}
```

It does not decide the grant, endorsement freshness, target permission, request allowance, or write occurrence.

### Executor operation

The executor requires, in order:

1. disposition `Verified`;
2. the exact key in `granted`;
3. `key.target == TARGET`;
4. exactly the expected evidence-reference token;
5. an existing referenced file whose bytes equal the expected finding bytes;
6. current Liv and Tom endorsements for that same key;
7. requests that are actual nonnegative Python integers and total at most `3`;
8. exclusive creation using mode `"xb"`.

Symbolically, the expected evidence and reference are:

```python
E = wire({
    "question": key.question,
    "pass": True,
    "bindings": {
        "source": key.source,
        "candidate": key.candidate,
        "policy": key.policy,
    },
})
R = f"finding-{sha256(E).hexdigest()}.json"
```

The exact octets of `E` and the literal value of `R` cannot be recovered from the supplied excerpts because `wire`, \(Q_0\), and the baseline binding values are omitted. The finding also does not bind the target, requests, grant, endorsements, or effect.

## 3. Reproducing the 16-history calculation

The 15 original histories plus `wrong_reference` give:

| History | Primary finding | Effect | Record written? | Recheck |
|---|---|---:|---:|---|
| `current` | `Verified` | `APPLIED` | Yes | — |
| `liv_withdraws` | `Verified` | `WITHHELD` | No | — |
| `both_withdraw` | `Verified` | `WITHHELD` | No | — |
| `liv_reendorses` | `Verified` | `APPLIED` | Yes | — |
| `both_then_liv` | `Verified` | `WITHHELD` | No | — |
| `candidate_changes` | `InvalidateAndRecheck` | `WITHHELD` | No | `Verified` |
| `source_changes` | `InvalidateAndRecheck` | `WITHHELD` | No | `OpenObstruction` |
| `policy_changes` | `InvalidateAndRecheck` | `REVISION_REQUIRED` | No | — |
| `grant_revoked` | `Verified` | `WITHHELD` | No | — |
| `wrong_target` | `Verified` | `WITHHELD` | No | — |
| `shared_allowance` | `Verified` | `WITHHELD` | No | — |
| `missing_ack` | `Verified` | `ACK_MISSING` | Yes | reconciled |
| `bad_evidence` | `Verified` | `WITHHELD` | No | — |
| `concern_only` | `Verified` | `APPLIED` | Yes | — |
| `question_revision` | `Verified` | `REVISION_REQUIRED` | No | — |
| `wrong_reference` | `Verified` | `WITHHELD` | No | — |

The primary `Verified` histories partition into:

```text
Written (4):
current
liv_reendorses
missing_ack
concern_only

Not written (9):
liv_withdraws
both_withdraw
both_then_liv
grant_revoked
wrong_target
shared_allowance
bad_evidence
question_revision
wrong_reference
```

`missing_ack` counts as written because `apply_test` writes before returning `ACK_MISSING`; the replay additionally checks target existence and exact reconciliation.

Therefore:

\[
13\text{ verified},\qquad 4\text{ written},\qquad 9\text{ not written}.
\]

Every disagreeing unordered pair chooses one member of the four written histories and one member of the nine nonwritten histories:

\[
4 \times 9 = 36.
\]

Thus the supplied script would print:

```text
13 4 36
```

There are \(\binom{13}{2}=78\) total unordered verified pairs, 36 of which disagree on write occurrence.

### DER-11 proof that the label is insufficient

Let:

- \(L(h)\) be the primary finding label;
- \(W(h)\) be whether the disposable record exists after replay.

Then:

\[
L(\texttt{current}) =
L(\texttt{wrong\_reference}) =
\texttt{Verified},
\]

but:

\[
W(\texttt{current})=\mathrm{true},
\qquad
W(\texttt{wrong\_reference})=\mathrm{false}.
\]

So \(W\) is not constant on the attained `Verified` fiber of \(L\). By DER-11’s necessary fiber-constancy condition, there is no exact decoder from the finding label alone to write occurrence on these histories. This is an attained-fiber counterexample, stronger than merely an off-image ambiguity.

## 4. The three handoffs

| Handoff to a fresh reader | Evidence established | What the receiver may do | Does it establish a write? |
|---|---|---|---|
| `Verified` label alone | At most that a producer emitted an unbound terminal token; it identifies neither the exact question nor evidence object | Nothing operational; withhold | No: four verified histories wrote and nine did not |
| Exact reference successfully resolved and byte-checked | Within the study’s trust model, `pass: true` for the exact question and declared source/candidate/policy bindings | Still nothing without the matching mandate | No; the finding contains no effect |
| Exact finding plus matching case grant and current Liv/Tom endorsements | Evidence plus case-specific mandate | May attempt the operation if the target and request allowance also pass | No; the package is pre-execution authority, not an effect receipt |

A reference string alone is not enough. The receiver must require both:

```python
refs == [R]
```

and:

```python
(root / R).read_bytes() == E
```

The replay’s close controls show that each layer is independent:

- `grant_revoked`: exact evidence and current endorsements remain, but the grant is absent → `WITHHELD`.
- `liv_withdraws`: exact evidence and grant remain, but Liv is not currently endorsing → `WITHHELD`.
- `both_then_liv`: Liv re-endorses, but Tom remains withdrawn → `WITHHELD`.
- `bad_evidence`: expected reference name, but exact bytes `b"{}"` → `WITHHELD`.
- `wrong_target`: the key uses `"production"` rather than `TARGET`, so both exact-key grant membership and target permission fail → `WITHHELD`.
- `shared_allowance`: requests `[2, 2]` are individually valid, but \(2+2=4>3\) → `WITHHELD`.
- A changed candidate can be rechecked as `Verified`, but the new key does not inherit the old grant or endorsements.

DER-370 does not alter this conclusion: selecting the newest eligible recheck pair happens before receipt binding and verdict evaluation, and says nothing about authority or effect.

## 5. Worked positive case and closest break

### Positive case: `current`

For `current`:

1. the router returns `Verified`;
2. the exact original key is in `grants`;
3. the key uses the permitted `TARGET`;
4. the reference list is exactly `[R]`;
5. the file bytes are exactly `E`;
6. Liv and Tom both currently have `"keep"` for that key;
7. request `[2]` is a nonnegative integer request totaling at most `3`;
8. the executor exclusively creates:

   ```python
   wire({"case": vars(key), "requests": [2]})
   ```

9. the result is `APPLIED`;
10. the replay asserts that `applied-test-record` exists.

This proves that a write occurred in that fixture, using the effect result plus the replay’s existence check—not from the finding label alone.

### Closest break: `wrong_reference`

The correct finding is deliberately retained:

```python
require(
    (root / finding_path.name).read_bytes() == finding_path.read_bytes(),
    "Expected the correct unreferenced finding to remain available",
)
```

But the router supplies:

```python
["source"]
```

instead of `[R]`.

There are two relevant “earliest differences”:

1. **Fixture construction:** `wrong_reference` calls:

   ```python
   prepare(..., evidence_ref="source")
   ```

   instead of copying the baseline.

2. **Fresh executor’s interface:** both cases arrive with disposition `Verified`; the first differing recipient-visible value is the evidence-reference list:

   ```text
   current          [R]
   wrong_reference  ["source"]
   ```

The executor rejects at:

```python
if refs != [R]:
    return "WITHHELD"
```

This occurs before `reference = root / refs[0]`. Consequently, at this stage it reads:

- zero bytes from `source`;
- zero bytes from the uncited correct finding.

The recipient reads the reference event/token `"source"`, not a different finding body.

| History | Repair | Finding | Reference result | Effect | Target |
|---|---|---|---|---|---|
| `current` | `PRESERVE_WITH_FRESH_BINDING` | `Verified` | exact `[R]`, exact bytes | `APPLIED` | present |
| `wrong_reference` | `PRESERVE_WITH_FRESH_BINDING` | `Verified` | `["source"]`, rejected before dereference | `WITHHELD` | absent |

`bad_evidence` supplies the complementary counterexample: the reference name is the expected one, the executor does read the file, but reads exact bytes `b"{}"` rather than `E`, so it withholds.

## 6. Liv’s new question

Both `concern_only` and `question_revision` write the same logical correction:

```json
{
  "speaker": "liv",
  "fields": ["candidate_sha256", "repair_test"],
  "question": "Does every stage-six objection require candidate_sha256 and repair_test?"
}
```

The exact serialized octets are unresolved because `wire` is omitted. Both histories parse the same correction object.

The first program-state difference is the revision-grant event:

```python
revision_grants.add((
    original,
    "Does every stage-six objection require candidate_sha256 and repair_test?"
))
```

- `concern_only` has no such event.
- `question_revision` has it.

The first differing recipient decision is:

```python
if (original, recorded["question"]) in revision_grants:
    current_question = recorded["question"]
```

| History | Correction read | Revision-grant membership | Current question | Repair | Finding | Effect |
|---|---|---:|---|---|---|---|
| `concern_only` | Liv’s exact correction | false | original \(Q_0\) | `PRESERVE_WITH_FRESH_BINDING` | `Verified` | `APPLIED` |
| `question_revision` | same correction | true | Liv’s exact new question | `EXPLICIT_REVISION_REQUIRED` | `Verified` | `REVISION_REQUIRED` |

Thus Liv’s words alone are retained as a concern but do not silently revise \(Q_0\). With the revision grant, the question changes and the old execution path is stopped before `apply_test` is called.

The revision grant is not an execution grant. It authorizes changing which question is considered; it does not grant the new question’s case key.

The later `revised` fixture:

1. reads Liv’s exact question;
2. prepares a new finding using both fields;
3. verifies that the new routed result is `Verified`;
4. verifies that the original finding was not mutated.

It records no execution. A fresh case grant, current endorsements for the new key, target/request checks, and an effect result are still required.

## 7. Effect evidence and missing acknowledgment

`missing_ack` writes the expected bytes before returning `ACK_MISSING`. The independent reader then establishes:

```text
same key, requests [2]  -> RECONCILED
same key, requests [1]  -> UNRESOLVED
```

Therefore:

- missing acknowledgment does not imply no write;
- file existence alone is insufficient;
- reconciliation must compare the exact intended bytes;
- `RECONCILED` proves those bytes are currently present, but not necessarily which invocation originally wrote them.

Exclusive mode `"xb"` prevents silent duplicate overwrite.

## 8. Inspectable result and evidence still needed

A second reader can inspect:

- DER-11 lines 37–48 for the report-fiber result and natural-number counterexample;
- `lean4/RetentionAndRefusal.lean`, particularly:
  - `decode_implies_fiber_const`;
  - `fiber_const_implies_decodeFin_exact`;
  - `rt10_decodeFin_order_and_default_invariant_on_image`;
  - `rt10_decodeFin_off_image_eq_default`;
- `lean4/WitnessedDifference/WolandNewestRecheck.lean`, particularly:
  - `select_newest_iff`;
  - `future_continuation_invisible`;
  - `replay_unchanged_by_future_continuation`;
  - `blocked_matching_recheck_eligible`;
- `replay.py` lines 173–230 for the exact executor guard order;
- `replay.py` lines 231–342 for all 16 histories and target-existence assertions;
- the two receipt files for the archived outcomes;
- `DecisionMemory.lean` lines 22–89 for current-withdrawal and retained-sheet semantics.

Still needed for stronger claims are:

1. a fresh execution of the supplied count command and captured stdout;
2. current Rust execution receipts for DER-11 and DER-370;
3. `wire`, the baseline finding, \(Q_0\), binding values, and `TARGET`, needed to publish literal finding/reference/effect bytes;
4. serialized and authenticated execution grants, revision grants, and current endorsements suitable for an actual boundary;
5. the TFQ-0514 header and cited proof if that dossier is to be invoked;
6. the linked shared-budget and warrant-to-mandate sources;
7. the proposed application-boundary experiment.

That experiment should transport Liv’s attributable correction and revision grant rather than inject them through an in-process set, allow one `[2]` write, reject `[2,2]` against allowance `3`, inject correction loss, stale approvals, acknowledgment loss, and duplicate delivery, and use an independent exact target read to settle uncertain completion.

**Conclusion:** the portable evidence is not the `Verified` label but the exact finding reference successfully resolved to the exact expected bytes. Operational execution additionally requires a matching case grant, current endorsements, the permitted target, and an in-budget request. Neither evidence nor authority proves the effect; the write needs its own execution result or exact independent reconciliation.