# 05 — Decision Memory, Authority Boundaries, and Cosmos Handoff (Exercises 10–12)

<!-- markdownlint-configure-file { "MD013": false, "MD033": { "allowed_elements": ["details", "summary"] } } -->

**AuthorityEffect:** None.  
**Sources Integrated:** Teaching exercises `10_does_tom_still_stand.md`, `11_which_keep_is_zero.md`, and `12_may_i_write.md`; `../../../../../fm/lean/Aleph/0.3.5.0.2.DecisionMemory.lean` (historical path, retired/not in current tree); [`../../ANA-003-GEN/docs/decision_memory/README.md`](../../docs/gen/decision_memory/README.md); [`../paper.md`](../../paper.md) and `../paper_claim_ledger.md` (historical path, retired/not in current tree).

Exercises 10–12 apply the same observational-collapse test from earlier chapters to **decision memory** and **write authority**: when can a compact summary replace a full filing log, when does a boolean status fail to carry citation identity or budget, and how does Pre-Genesis hand off to the downstream Cosmos papers?

---

## Does Tom still stand?

Liv and Tom are deciding whether to keep **take 7 for private review**. A keep means its signer currently endorses that use. A withdrawal cites the signer’s current keep. The sheet gives each successful filing the next number, starting at 0.

Make two copies. On both sheets file Liv’s keep at 0 and Tom’s at 1. Then follow the two columns below.

| Filing | Sheet A | Sheet B |
| --- | --- | --- |
| 2 | Liv withdraws 0 | Liv withdraws 0 |
| 3 | Leave this line open | Tom withdraws 1 |

Cover the sheets. Ask your partner to report just “Do **both** still endorse the take?” Record the answer for each. **Now Liv files a keep on each sheet.** Before you uncover them, predict the two new joint answers.

<details>
<summary>Uncover Tom’s entry</summary>

Both reports were “no.” On A, Tom’s keep at 1 still stands. Liv’s new keep takes number 3 and restores joint endorsement. On B, Tom withdrew. Liv’s keep takes number 4 and the joint answer stays “no.” On B she renewed her own endorsement. Only Tom can supply his.

</details>

Hand the two earlier “no” slips to another reader, followed by the one instruction “Liv keeps.” What could they write on the back of each slip to answer this particular next question?

<details>
<summary>Try one extra question</summary>

“Does Tom still stand?” is enough here. After Liv’s new keep, the joint answer is exactly Tom’s standing. That works for this one proposed action. Try giving the reader a numbered withdrawal instead. What does its number refer to?

</details>

The two sheets give a witness you can hand to someone else. They agree on the short report, take the same next instruction, and require different answers. The example uses endorsements about a named use of one take. It says nothing about whether the performance felt the same to the two people.

- **Lean 4 & study references:** `DecisionMemory.lean` (`../../../../../fm/lean/Aleph/0.3.5.0.2.DecisionMemory.lean`, historical path, not in current tree) (`joint_loses_next_decision`) · [`ANA-003-GEN/docs/decision_memory/README.md`](../../docs/gen/decision_memory/README.md)

---

## Which keep is entry zero?

Start two fresh sheets for take 7, private review. This time everybody still endorses. The only difference is who filed first.

| Filing | Sheet A | Sheet B |
| --- | --- | --- |
| 0 | Liv keeps | Tom keeps |
| 1 | Tom keeps | Liv keeps |
| Next unused number | 2 | 2 |

Liv sends the same instruction to both sheets: **“Withdraw my keep 0.”** You know who stands and you know the next number. Decide which sheet accepts the filing. What number comes next on each?

<details>
<summary>Follow the citation</summary>

On A, 0 is Liv’s current keep. Her withdrawal succeeds at 2. Tom still stands and the next number is 3. On B, entry 0 belongs to Tom. Liv’s withdrawal is refused. Both keep their endorsements and 2 is still free.

</details>

**Build a smaller sheet.** Keep a single next-number box. Give each question its own row, named by **person, take and use**. In that row pencil the current keep’s number, or a dash. Start with the first sheet just after Liv’s successful withdrawal.

| Next unused number | Liv · 7 · private review | Tom · 7 · private review |
| --- | --- | --- |
| 3 | — | 1 |

Liv keeps again. Then she tries “withdraw 0” and finally “withdraw 3.” Play the three moves. What remains on the card?

<details>
<summary>Run the card</summary>

Her new keep gets 3, so the next number becomes 4. Citing 0 is stale. Leave everything as it stands. Citing 3 succeeds at 4. Clear Liv’s row and advance the next number to 5. Tom’s row still reads 1. A successful withdrawal uses a number even though it clears a row.

</details>

A keep on a different take gets its own row and uses the same next-number box. The Lean proof checks that for one filing the card accepts exactly what the full sheet accepts and ends up with the same retained entries (`accepts_iff_allowed`, `retain_advance`). Apply that step again for each filing (`equal_memory_preserves_future`). This is why equal cards agree on joint endorsement for any chosen take and use after **every finite list** of these moves (`stance_bits_lose_citation` shows that stance bits plus `nextId` alone still collide without the per-question keep numbers). The card can grow as new questions arrive. Recovering an old date or someone’s original words would be a different task.

- **Lean 4 & study references:** `DecisionMemory.lean` (`../../../../../fm/lean/Aleph/0.3.5.0.2.DecisionMemory.lean`, historical path, not in current tree) (`Memory`, `retain`, `accepts_iff_allowed`, `retain_advance`, `equal_memory_preserves_future`, `stance_bits_lose_citation`) · [`ANA-003-GEN/docs/decision_memory/README.md`](../../docs/gen/decision_memory/README.md)

---

## May I write the record?

Two checks in the Woland study came back **Verified**. A finding records what the checker established about a candidate and its schema. A later step can write one test record in a disposable checkout. Imagine you have the case-specific grant, both current endorsements and enough allowance for the write.

| Case | The right finding is on file | What the check actually cites |
| --- | --- | --- |
| A | Yes | That finding |
| B | Yes | The schema it examined |

**You have the pen.** Which case lets you make the entry? Put a finger on the item each citation would deliver to the next person.

<details>
<summary>Compare the recorded outcomes</summary>

A wrote the permitted record. B withheld it. In B the checker had read a schema and had even kept the right finding, but the citation handed the executor the schema. The executor required the finding for this case. A green status alone looked the same on both slips.

</details>

**Share three counters.** Two requests each cost two counters from one allowance of three. Each fits when checked on its own. Can you pay for the pair? Now try just one request but withdraw its grant.

<details>
<summary>Settle both requests</summary>

The pair costs four, so the shared allowance fails (`independent_budget_checks_insufficient`). One request costs two and fits, but the withdrawn grant also withholds the write. The study records a verified finding in both histories. The mathematical check and the permission to act answer different questions.

</details>

**Lose the acknowledgment.** In a final run the write begins, then its acknowledgment goes missing. Before trying again, what could you read? What if the contents you find differ from the effect you expected?

<details>
<summary>Open the target</summary>

In the recorded run the executor wrote once. A read of the target found the expected bytes and reconciled the missing acknowledgment. Checking those same bytes against a different expected effect left that request unresolved. The receipt describes a single writer and a disposable target. An example with two writers would need terms for telling whose effect was observed.

</details>

The original run records fifteen histories. The reference review replayed them and added B, the mismatched citation. Its five rounds used 35 fixture submissions. All the participants’ responses in those rounds were supplied as fixtures. Which record would you hand a partner who wanted to check B for themselves?

- **Receipts & replay artifacts:** [`receipt.json` (original outcomes)](../../docs/gen/decision_memory/receipt.json) · [`reference_review.json` (mismatched-citation receipt)](../../docs/gen/decision_memory/reference_review.json) · [`decision_memory/README.md` (replay instructions)](../../docs/gen/decision_memory/README.md)

---

## Handoff to S(n), Genesis, and WDP

`ANA-000-PREGEN` establishes the Pre-Genesis boundary before arithmetic, `S(n)`, `MSS-N`, `Genesis`, or `WDP` begins:

1. **Containerless ground and wire notation (`01`):** Raw `<>` (`[0x3C, 0x3E]`), `pre_genesis.ebnf` (`6` productions, `3` starts, `40` conformance cases), and `supply_no_op` / `genesis_underivable` separate byte-level syntax from carriers and state transitions.
2. **Experience reports, primitive difference, and cost boundaries (`02`–`04`):** Exercises `01`–`09`, `PrimDiff.lean`, and Transcripts `01`–`04` establish why compressed reports collide, why bare assertion fails on `Unit` without `Irrefl`, why `S2` symmetry requires observer anchoring (`D2`), why higher-cell fillings and time ordering enter only by explicit external declaration, and why `PreMssnListed` in `fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean` (historical path, retired/not in current tree) (documented in `../docs/pre_genesis_sources_and_listed_history.md` (historical path, retired/not in current tree)) reconstructs finite-list factors without classical choice. The package-local file is historical evidence of that body, not the active owner.
3. **Mechanized Pre-Genesis bridge (`ANA000-GND-01..04`) and open `OWE-05`:** In [`../lean4/PreGenesisOwe05Bridge.lean`](../../../../fm/lean/Aleph/Core/0.1.PreGenesisBridge.lean) and `../paper_claim_ledger.md` (historical path, retired/not in current tree), the running discriminating pair `(x, y)` (`pregenesis_running_pair`: `("<>", Bool, id)` vs. `("<>", Unit, fun _ => false)`) shows identical raw receipts `receive markBytes = some .mark` splitting on `Licensed` and `beginningBill`. Given explicit `Terms`, `inducedPtdRel` is isomorphic in `PtdRel` to `oneOcc` and `d2`, while **`OWE-05` remains explicitly `OPEN`**. A host-constructed `(X, report, UniqueFibers report)` does not discharge it. Closure still requires an explicitly licensed interpretation from the received inscription to the occurrence structure that preserves the required distinctions.
4. **Downstream Cosmos sequence:**
   - **[`ANA-001-SN`](../../paper.md):** Introduces `S(n)`, the initial-entry transition from an empty expression carrier to an inhabited stage (`empty_expr_no_lawful_lift_to_unit`), and `sn.ebnf`.
   - **[`ANA-002-MSSN`](../../paper.md):** Minimal Symbol Systems (`MSS-N`), normal forms, and finite-state rewriting.
   - **[`ANA-003-GEN`](../../paper.md):** Genesis (`supply(<>)`, `Sigma36`, `<a->b>`), `Unpointed` decision memory (`decision_memory/`), and `Genesis` contact/bypass models.
   - **`ANA-004-WDP` (`../../ANA-004-WDP/README.md`, historical path, not in current tree):** The Witnessed Difference Programme (`WDP`), carrying the discriminating pair `(x, y)` and explicit `Terms` discipline across the 9-layer CODA stack.

---

## Claim-Hygiene Summary

1. **What this chapter supports:** Exercises `10`–`12` demonstrating that joint-endorsement booleans, unordered stance bits, mismatched schema citations, independent per-request budgets, and missing write acknowledgments lose distinctions required by downstream filing or execution steps—matching `DecisionMemory.lean` (`joint_loses_next_decision`, `stance_bits_lose_citation`, `equal_memory_preserves_future`, `independent_budget_checks_insufficient`) and the 15-history / 35-fixture `decision_memory` study—together with the scoped handoff to `ANA-001-SN`, `ANA-002-MSSN`, `ANA-003-GEN`, and `ANA-004-WDP`.
2. **What it does not support:** Closure of `OWE-05`, intake completion of queued `ANA-000` bands (`ANA000-DK`, `ANA000-G3`, `ANA000-Genesis`), or claims beyond the single-writer disposable-target setting of Exercise 12.
3. **Narrowest defensible claim:** Under `AuthorityEffect: None`, retaining `(nextId, current : Question → Option Nat)` preserves joint-endorsement answers across finite move lists (`equal_memory_preserves_future`), while execution authority additionally requires exact case-specific finding citations, joint budget feasibility, and target-state reconciliation on missing acknowledgments.
4. **Next test needed:** Replay `ANA-003-GEN/docs/decision_memory/replay.py` against `receipt.json` and `reference_review.json`, and complete automated verification across all files under `ANA-000-PREGEN/levels/`.

---

[Previous: Chapter 04 — Cost Metrics, Simplicial Scaling, and Metatheory](04_cost_metrics_scaling_and_metatheory.md) · [Index](README.md) · Pre-Genesis teaching record (`../docs/pre_genesis_teaching.md`, historical path, not in current tree)
