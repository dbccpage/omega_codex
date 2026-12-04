**DER-11 and DER-370 distinguish a finding that can travel as evidence from a receipt that permits action.** A receiver can inspect the exact, case-bound finding. To act on it, the executor must also check a live grant, both current endorsements, the target, and the allowance. Even a handoff that passes all those checks is not evidence that the write has *already occurred*.

### Packet basis and scope

At atlas revision `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`:

- **DER-11** gives the test for the question “was the record written?” Let \(R(h)\) be what the reader receives and \(W(h)\) the answer. A decoder on the supplied history list exists iff \(R(a)=R(b)\) implies \(W(a)=W(b)\) on that list. With decidable report equality, `decodeFin` can use first-match lookup; no choice of an unknown representative is needed. The dependency is `OWE-01 → DER-05 → DER-11`: the supplied Lean 4.33.0 host `S0_lean_core_host` supports the observation-kernel factorization, which DER-11 refines for a list. The card’s negative example matters: on `[0]`, identity and a decoder that sends 5 to 6 both meet all the identity-report constraints. Agreement on observed reports is not global correctness. Source: `dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md:37–48`; `dag/derivation_dag.json:11374`; proof `RetentionAndRefusal.oq06_history_report_criterion_fin`.
- **DER-370** concerns which replay pair to inspect, not what it authorizes. On the same host, `DER-368 → DER-369 → DER-370` connects current acceptance and final-manifest checking to a successor’s *own* recheck and the selection of its replay pair. At index \(i\), replay uses earlier observations and continuation markers effective through \(i\). A checked or blocked observation is eligible if the replayed action is a recheck with the matching action ID. The newest eligible pair wins, or there is none. Thus a newer eligible **blocked** pair displaces an older completed check; “take the last success” is wrong. A future marker cannot change the earlier replay. Binding the receipt and evaluating the verdict come *after* selection. Source: `dag/derivation_dag.json:46843`; `lean4/WitnessedDifference/WolandNewestRecheck.lean`, particularly `select_newest_iff` and `replay_unchanged_by_future_continuation`.

Both packets have empty `negative_witnesses` lists; that does not remove the restrictions above. Both report verified Lean proofs and registered Rust checks **without a current Rust execution receipt**. Neither proves an end-to-end executor.

The guide revision is `5f82485f643f6ed0be130d170f2d2ecac7887490`; the study excerpts are at `4b4a7047869b1e378c9a4c0eeb54175c83df56a5`. Below, `D` means `atlas/archive/000_genesis/000_u0_eschaton/decision_memory`. `D/receipt.json:1–9` identifies a disposable, single-writer fixture study; `D/reference_review.json:1–12` links the prior receipt and records 15 prior histories replayed. The participants are the fixture submitters `liv` and `tom`, the driver maintaining the grants and sheet, the native check/router, and the recipient of the routed finding. I calculated the results and hand-traced the recipient from the supplied excerpts; I did not run a command or a new application trial.

### Reproducing the file-existence calculation

Grouping the disjoint `histories` and `new_histories` by the **initial** `finding` and `effect` gives:

| Finding | Effect | Histories | File |
|---|---|---|---|
| `Verified` | `APPLIED` | `current`, `liv_reendorses`, `concern_only` | yes |
| `Verified` | `ACK_MISSING` | `missing_ack` | yes |
| `Verified` | `WITHHELD` | `liv_withdraws`, `both_withdraw`, `both_then_liv`, `grant_revoked`, `wrong_target`, `shared_allowance`, `bad_evidence`, `wrong_reference` | no |
| `Verified` | `REVISION_REQUIRED` | `question_revision` | no |
| `InvalidateAndRecheck` | `WITHHELD` | `candidate_changes`, `source_changes` | no |
| `InvalidateAndRecheck` | `REVISION_REQUIRED` | `policy_changes` | no |

Sources: `D/receipt.json:9–89`, `D/reference_review.json:12–19`. `D/replay.py:315–333` checks file existence against the outcome and records later rechecks separately. In particular, the candidate recheck is `Verified`, but the changed case cannot reuse the old authorization; it is not a fourteenth verified history.

Thus the supplied script’s result is **`13 4 36`**: 13 verified out of 16, with 4 writers and 9 nonwriters. Choosing one from each side counts each disagreeing unordered pair exactly once: \(4\times9=36\). The effect field decodes file existence on this fixture list by the asserted test. The finding label cannot: a decoder at `Verified` would have to return both true for `current` and false for `wrong_reference`.

### Three handoffs

Let \(K_0\) be the original `Key` for the baseline question prepared with `["candidate_sha256"]`, its source, candidate and policy bindings, and the disposable `TARGET` (`D/replay.py:231–239, 301–314`). The router observes the current three digests and `accounted_critic_objections=True`; it returns the matched `CLAIM` check’s `evidence_refs` for a `PASS` (`D/replay.py:190–197`). The following are the inspectable byte constructions from `D/replay.py:200–228`:

```python
def E(k):  # finding bytes
    return wire({"question": k.question, "pass": True,
                 "bindings": {n: getattr(k, n) for n in ("source", "candidate", "policy")}})

def ref(k):
    return f"finding-{hashlib.sha256(E(k)).hexdigest()}.json"

def B(k, requests):  # target bytes, not finding bytes
    return wire({"case": vars(k), "requests": requests})
```

These specify the bytes using the study serializer; the literal baseline finding digest is not printed in the excerpts. For each handoff, consider a fresh baseline copy, no existing effect file, and the prospective request \(K_0,\,[2]\).

| What the fresh reader receives | What the evidence establishes | What the receiver may do; local write result |
|---|---|---|
| `Verified` alone | The router reported that disposition. The label does not identify the finding bytes. | Record the report, not execute. With no grant the attempt is `WITHHELD`; even with a grant, empty refs would fail. No write by this attempt; the originating history’s write is unknown. |
| `Verified` and `[ref(K0)]`, with the file accessible | By resolving **that reference** and comparing to `E(K0)`, the reader can identify the positive schema check for that question and those exact bindings. | Inspect the finding. No action grant or current endorsements follow from the reference. With an empty grant set, `apply_test` returns `WITHHELD` *before* opening the file, even though an auditor can read it. `grant_revoked` is the archived counterpart. No originating write can be inferred. |
| That matched finding, a live grant for \(K_0\), and current keeps from both people for \(K_0\) | The same check evidence, now accompanied by authority for a specific proposed use. | With `target == TARGET`, the exact reference and bytes, and `[2]` within budget, `current` permits the test write. The executor opens `applied-test-record` with `"xb"` and writes `B(K0,[2])`: `APPLIED`, file present. **The write step**, not possession of the handoff, establishes the effect here. |

The first two rows are handoff tests, not additional histories in the count. The keeps in the positive case are separate filings by `liv` and `tom`, each exactly `b'{"statement":"keep"}'`. The grant is separately initialized as `{original}` (`D/replay.py:252–257`). Neither person’s statement is a grant for `"production"`.

**Closest broken handoff — first difference.** In `current` the driver copies the baseline. In `wrong_reference` the first material change is `prepare(..., evidence_ref="source")`; the driver checks that the *unreferenced* correct finding is still byte-for-byte identical to the baseline (`D/replay.py:245–251`). Both plans are `PRESERVE_WITH_FRESH_BINDING`, and both routes say `Verified`. The first difference visible to the executor is the routed singleton `["source"]` instead of `[ref(K0)]` (`D/replay.py:302–309`). It fails the reference comparison at lines 206–207. The executor does **not** open `source` on this path or search for a better file: `WITHHELD`, no write. Contrast `bad_evidence`: the name is right, but the bytes read at that name are `b"{}"` rather than `E(K0)` (lines 208–210, 278–279). That also gives `WITHHELD`.

Current endorsements matter even with intact evidence. In `liv_reendorses`, Liv withdraws with `wire({"statement": "withdraw", "cite": liv})` and files a new `b'{"statement":"keep"}'`; Tom’s keep still stands, so the effect is `APPLIED`. In `both_then_liv` the distinguishing event is **Tom’s** intervening `wire({"statement": "withdraw", "cite": tom})`. The same later Liv keep cannot restore Tom’s: `WITHHELD` (`D/replay.py:258–266`; `D/receipt.json:25–34`). The corresponding memory proof retains a next ID and current keep ID per question; withdrawal must cite the current ID. `equal_memory_preserves_future` applies to equal *retained sheets*, not equal joint yes/no labels (`fm/lean/U0/DecisionMemory.lean:22–49, 66–89`).

### Liv’s question: identical bytes, different authority

Both histories write and parse `correction.json` with these contents under `wire` (`D/replay.py:280–290`):

```python
{"speaker": "liv", "fields": ["candidate_sha256", "repair_test"],
 "question": "Does every stage-six objection require candidate_sha256 and repair_test?"}
```

The **first distinguishing event** is not a different utterance or finding. It is the insertion, only in `question_revision`, of `(original, correction["question"])` into `revision_grants` at lines 285–286. The driver reads the correction in *both* cases.

- **`concern_only`:** membership fails. The concern is recorded, but it is neither a withdrawal nor permission to replace the question. The active question remains the original: `PRESERVE_WITH_FRESH_BINDING`, `Verified`, `APPLIED` for \(K_0,[2]\). Nothing is applied for the new question.
- **`question_revision`:** membership succeeds and the recorded question becomes current. `observed_changes` now includes `"question"`. The old check still routes as `Verified` on the unchanged artifact bindings, but the plan is `EXPLICIT_REVISION_REQUIRED`; the driver returns `REVISION_REQUIRED` **without calling the writer**. A separate `revised` round checks the new fields and routes `Verified`, and the driver checks that the parsed original finding is unchanged. There is no execution grant, fresh joint endorsement, or write demonstrated for the revised case.

The decision points are `D/replay.py:173–187, 292–318, 334–341`; the paired recorded outcomes are `D/receipt.json:78–87`. A grant to revise a question is not a grant to execute its answer.

### Allowance, completion, and the missing boundary test

- **Shared allowance:** the check is on the whole request list: exact nonnegative integers and sum at most 3. Each 2 fits separately, but `[2,2]` totals 4. `shared_allowance` is `Verified` / `WITHHELD`, with no partial write (`D/replay.py:211–219, 312–318`). This is a serial batch check, not proof of concurrent budget reservation.
- **Uncertain completion:** in `missing_ack` the exclusive create and write precede `ACK_MISSING`. A separate target read matches `B(K0,[2])` and returns `RECONCILED`; comparison to `B(K0,[1])` returns `UNRESOLVED`. An existing file leads to reconciliation, not overwrite (`D/replay.py:215–228, 319–321`; `D/receipt.json:67–72`). Neither a missing acknowledgment nor mere presence of *some* bytes justifies repeating the write.

Against the fixture’s expected outcomes, all four permitted histories produced a file and none of the other twelve did. The one granted question change took the revision path. Those are serial controls, **not application-boundary measurements**: the driver itself wrote the `"speaker": "liv"` record and supplied the grant set.

For the follow-on, deliver the same correction to a separate executor through an authenticated intake, once without and once with the revision grant. Log the event ID, exact received bytes, grant and endorsement versions at decision time, and an independent target observation keyed to the logical request. Count (1) delivered corrections missing from intake or granted revisions missing their transition, (2) approvals using superseded evidence or authority, (3) independently permitted requests needlessly blocked, including a fresh `[2]` positive control, and (4) physical writes beyond one per request after dropping an acknowledgment and redelivering. Include the `[2,2]` rejection and the matching and mismatching target reads above. Without that delivery, authority, retry, and target trace, the four application-level measurements remain unresolved.