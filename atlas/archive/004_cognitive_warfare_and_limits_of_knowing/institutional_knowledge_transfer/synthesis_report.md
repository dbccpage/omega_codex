# Synthesis report: partial sender, comparisons, and teaching

This report collects the maintained institutional knowledge-transfer edition on `a32f21cbe0aaa85cac3c776878ae75093d5aef25`. That commit is the merge of the current-source audit ([PR 612](https://github.com/dbccpage/omega_codex/pull/612), commit `de21e2149bb5123d9ba16be58184478b8e4b09fd`). It contains the manuscript reconciliation ([PR 607](https://github.com/dbccpage/omega_codex/pull/607), merge `c5e92c4a65353cbd01600c377571a9bb4f76bdf0`).

The report gives the partial-sender interface, the implementation comparisons, and the teaching study each its own part. The source survey, the synthetic network census, and the recipient protocol stay in labeled sections. DER-11, DER-209, DER-11010, and DER-16107 keep the results this study applies. The fibre theorem stays with its owners. No new operational, network, or teaching node is added. No edition receipt is written. `edition_report_written` stays false: current mode reports drift and writes nothing.

The published bundle is `4562c2996d3d0ce892257a4d26b6da116e545540`. Working sources for that bundle are `245a3c538d1235f2f9640addec3c96afbcb653d3`. The named comparison checkout is `18104e53a94f4f4bd585a6f6f81a24b3aa73230e`. The manuscript's Darkening historical base, cited where the two studies share a tree, is `25f6b6b2db89bb77b968e6746528e0d95a805cb0`. The maintained Rust port cited beside it is `3c9ad3f89ad7ff2a06bd60dd8d305ea0fe9275a9`.

## 1. Partial-sender interface

The carrier is the stored record or message that reaches the actor. The target is the declared question's answer on the named case. A complete observation is the receiver's prior, authorized messages, accessible memory, public metadata, and permitted evidence requests. A legal action is a send, lookup, lesson, or authorized correction the schedule permits. The decoder is the learner's installed interpreter, including the rule family it assumes. Cost is the wire bits, delivered copies, cells, lookups, or serial sends named by the comparison. The time window is the schedule order, including disconnection before a held-out task.

The installed interpreter, the paid labels, the public metadata, and the held-out task are separate.

For one deterministic fixed-width supplemental message, the smallest sufficient alphabet on the listed cases is the chromatic number of the conflict graph: one vertex per attained sender observation, and an edge when two cases can share a receiver prior and still demand different answers. A self-loop means the complete permitted sender observation leaves the task unresolved. The least width is the smallest `b` with `2^b` at least that number of colors. The sender's choice of recipient, transmission time, codebook, and stopping time is excluded from the bit count. The written argument and the finite witnesses are in [Bound.md](audit/protocol/Bound.md). The local Lean file composes registered results for the prior-first interface: [PartialSender.lean](lean4/PartialSender.lean). The direct Rust search agreed with coloring on 768 comparisons over every subset of the two-symbol sender, two-prior, two-answer relation: [bound.json](receipts/bound.json).

Omega already has the coloring criterion and a decoder in DER-11010, the finite lookup in DER-11, the full-data bound in DER-209, and least palettes in DER-16107. The contribution recorded here is the interface comparison and its applications.

A fixed one-bit request that tells the sender which of two context-dependent labelings to use permits one forward bit on the triangle. The round trip costs two bits. With the context already at the sender, one forward bit suffices. [Adversary audit, feedback](audit/adversary/README.md).

## 2. Implementation comparisons

The principal table is a scheduled result. Comparison class: ten or fewer members, twelve durable cells in total, eight transmitted bits including source grants, 24 delivered copies, 36 lookups, and 24 serial send opportunities. Public schedules and routes carry no case bits. A blocked or missing answer counts as a failure to decide. The four `(a, b)` cases and the three questions `a`, `b`, and `a XOR b` are enumerated.

| Members | Chain | Star | Ring | Broadcast | What the cell is |
|---:|---:|---:|---:|---:|---|
| 10, scheduled | 32/120 | 32/120 | 36/120 | 56/120 | Score of the fixed public schedule |
| 10, stated optimum | 32/120 | 40/120 | 40/120 | 56/120 | Attained route under the same fixed-total terms, with the counting upper bound |

The ten-member broadcast score attains the storage ceiling `2 * 12 + 8 * 4 = 56`. Legal schedules attain 32, 40, 40, and 56. The original star schedule scores 32/120. The original ring schedule scores 36/120. The attaining star and ring routes are in the adversary audit. [Research report table](research_report.md). [Route witnesses](audit/adversary/README.md).

A second comparison enforces two outgoing transmissions, four received copies, two durable cells, and five lookups at each member. At ten members the same public routes score 120/120, 24/120, 64/120, and 120/120 for chain, star, ring, and broadcast. The star hub used 17 sends under the pooled allowance. The local allowance permits two. These are scheduled results on that quota class. [Independent receipt](receipts/adversary.json).

On the ten-member chain, one early lesson attains four guaranteed pupil answers out of twelve inside the eight-wire-bit budget. Thirteen wire bits are necessary and sufficient for all twelve on the stated unique-port terms. The four-bit two-teacher construction uses an extra authorized port, so it is a different graph.

## 3. Teaching study

Exactly 56 of the 70 four-prompt sets identify all sixteen affine rules on three-bit inputs and support onward teaching on their complements. The other 14 leave every unseen output ambiguous. Prompts `0, 1, 2, 3` leave the high coefficient free. Replacing `3` with `4` separates the family at the same four-bit label price. A learner ranging over all 256 binary tables has sixteen completions of every four-label transcript. If the real table differs from zero only at input 3, the affine learner trained at `0, 1, 2, 4` answers 3 incorrectly. [Census](audit/adversary/README.md).

The manuscript's simulated affine learner and its pupil each solve 64/64 held-out applications inside the same eight-input domain. The table-only learner abstains on all 64 novel prompts. "Novel" here means a held-out input in that domain. The 3,904-bit per-copy installation and the four label bits are separate bills. Loops, the empty domain, nonseparating lessons, out-of-family inputs, and charged feedback remain the controls already in the audits.

The 56 is a finite census of those 70 prompt sets. It is a count for that family and that prompt length. This publication varies no new topology, quota, noise, public roster, rule family, representation, or learner installation.

## 4. Source survey

The eight LGGR packages are indexed by [sources.json](audit/lggr/sources.json). An earlier detached checkout at `4562c299`, audited with `audit_sources.py --check --source-checkout` from the tree that held the HEAD-audit change before it was rebased, reported 365 files, 238 registered source spans, 159 numbered rows, 34 selected investigation claims, 50 archive dependencies, and 0 historical cycles in the program's own compilations. That inventory was not repeated on `a32f21cbe`.

Three source-wording limits stay attached to their papers. In LGGR VII the targets 0, 1, and 4 on one observed fibre give pair separation 1 for the pair 0, 1 and fibre width 4. In LGGR VIII a negative defect uses the two passing-local premises. In LGGR I the three-class signed defect and the four-class dashboard are different equality targets. [Research report](research_report.md).

The knowledge-transfer ledger cites [Darkening paper line 115](../institutional_darkening/paper.md) for IK-CLM-0212. On this tree line 115 is the heading of section 7. The sentence "Agreement on all queries allowed in a tree gives agreement of its output." is on line 119. The formal driver, on the pre-rebase tree, exited 1 before Lean with statement drift for that pin. This publication did not re-run the driver. The lines on `a32f21cbe` still disagree with the pin. Current mode is the place that reports the stale span. No edition report was written.

## 5. Current-source audit

Published mode reads the bundle at `4562c299` and the working sources at `245a3c53`. Each path is resolved in the Git tree that supplied its digest. At `245a3c53` the retention receipt is `dag/derivations/integration/lean_receipts/retention_and_refusal_verification.json`, before the `evidence/` relocation. A same-byte move passes. A changed digest, a missing object, and a stale import do not.

Current mode audits the revision the caller names. `HEAD` is that revision. The historical base does not stand in for it. The report lists changed bytes, moved paths, stale spans, and unsupported claims, and it keeps the three failures recorded by the 2026-11-26 review:

| Failure | What the workspace default still shows |
|---|---|
| `historical_current_validator` | `validate.py` exits 1. The `AGENTS.md` digest on the working tree differs from the recorded digest. |
| `historical_current_formal_driver` | `replay.py` without `--mode current` exits 1 because `245a3c53` lacks the migrated `evidence/` path. |
| `lggr_current_inventory` | `audit_sources.py --check` exits 1 because `sources.json` differs from the reconstructed inventory. |

Those three rows stay traceable. They are the recorded review failures. A passing published command is a different mode.

## 6. Milestones

### M4. Communication, networks, and teaching

Ten-member star and ring schedules score 32/120 and 36/120. The stated optima for that fixed-total class are 40/120 and 40/120, and legal routes attain them. Exactly 56 of 70 four-prompt sets identify all sixteen affine rules.

Terms: the fixed-total class in section 2, the per-member quota class beside it, and the 70 four-prompt sets on the sixteen-rule affine family. Loops, the empty domain, nonseparating lessons, out-of-family inputs, and charged feedback stay controls.

Source and check: [adversary audit](audit/adversary/README.md) and [adversary.json](receipts/adversary.json). Section 7 records the Node replay executed for this publication.

Obstruction: a general optimum outside those protocol classes. This publication adds no new varied term, so it supplies no attaining construction for a wider class.

Disposition: the scheduled scores, the four attained fixed-total routes, and the 56/70 census stand. A general optimum beyond those routes is unresolved.

### M5. Transfer with actual recipients

[obligations.yaml](obligations.yaml) states the recipient protocol: rule randomization, a primary score, matched dialogue and fixed-record arms, notebook access varied independently of representation, disconnection of the source, and separate scores for novel applications, warranted abstentions, and onward teaching. All initiated trials are retained. Copying-only, nonseparating, and out-of-family conditions stay controls.

Terms: the protocol text. No recipient was enrolled.

Source and check: the obligations file and [research report](research_report.md). No human-subject receipt exists.

Obstruction: empirical standing requires performed observations. This publication produced none.

Disposition: protocol only. A bounded performance estimate for tested recipients is unclaimed.

### M7. Authentication, if pursued

The arithmetic-tag result in the Darkening manuscript stays accepted-field consistency with the pinned row. No authentication protocol was selected. A security claim would name the adversary and the properties before a protocol is chosen. That claim is not pursued here.

Disposition: unimplemented.

## 7. Reproducible commands

From the repository root. Published mode verifies the frozen bundle. Current mode audits the named revision and writes no edition report. The historical formal driver is the last command.

```powershell
$study = 'atlas/archive/004_cognitive_warfare_and_limits_of_knowing/institutional_knowledge_transfer'
python -B "$study/python/validate.py" --mode published
python -B "$study/python/validate.py" --mode current
python -B "$study/python/test_edition_resolve.py"
python -B "$study/audit/lggr/python/audit_sources.py" --mode published
python -B "$study/audit/formal/python/replay.py" --mode current
python -B "$study/audit/formal/python/replay.py"
node "$study/audit/adversary/js/replay.mjs"
python -B atlas/archive/004_cognitive_warfare_and_limits_of_knowing/institutional_program_review/verify_claim_links.py
```

The detached published checkout and the eight-volume inventory command are in [README](README.md).

On `a32f21cbe` this publication ran three checks.

`node experiments/institutional_knowledge_transfer/audit/adversary/js/replay.mjs` exited 0 under Node v25.3.0. The script printed: `Verified 128 baseline and 64 individually capped rows over four cases, four optimal routes, 70 four-prompt schedules, and the triangle and attribution controls (v25.3.0).`

`py -3.12 -B experiments/institutional_knowledge_transfer/python/test_edition_resolve.py` exited 0. The genuine relocation passed. A changed digest, a missing object, and a stale import were rejected. Current mode resolved the manifest rows in `HEAD`.

`py -3.12 -B experiments/institutional_program_review/verify_claim_links.py` exited 0 and reported `{"darkening_ids": 57, "transfer_ids": 110, "local_links_checked": 717}`.

Published validation, the eight-volume inventory, the formal driver, and every Lean or Cargo command were left on their earlier receipts. They were not re-executed on this commit.
