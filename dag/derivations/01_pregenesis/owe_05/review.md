# First things review

## Decision

For the task of asserting **one unordered occurrence**, the earliest checked claim in the reviewed comparison is that a supplied carrier is covered by two distinct ends, propositionally. A symmetric irreflexive relation with a single covering edge gives exactly the same distinction. For the task of operating on ends, keep the supplied free partner and one-orbit coverage of DER-800. Recovering existence of that structure from the two-point proposition uses decidable carrier equality in DER-9143. The uniform extraction of executable data from the bare proposition is a separate question. Neither review establishes a strict Lean 4 non-derivability result or a minimum over other foundations. [DER-9143](der_9143_first_things.md) · [DER-800](../../../../atlas/atlas_claim_ledger.md#der-800).

The reviewers propose a semantic rule that treats `<>`, when read over a supplied carrier, as asserting the two-point proposition up to swapping the witnesses. This would add the proposition as an explicit admission. The rule checked here gives a denotation when either the two-point proposition or `U0` is supplied independently. The act of licensing the mathematical input is still open in OWE-05. Raw input admits spelling and custody checks. The same token can be paired with either `Unit` or `Bool`, and only the latter has a free orbit. [OWE-05](../../../../atlas/atlas_claim_ledger.md#owe-05).

## First extension

A pair gives local distinction. For recurrence the existing proof supplies an incidence index, two poles at each incidence, and links expressing required equality. The shared and fresh fillings give opposite recurrence answers with the same local report. Positive equalities forced by a consistent link presentation are exactly equalities of quotient classes. To test whether a proposed equality is possible, adjoin it and check for local collapse. Do this for a set of candidate equalities together if they must coexist.

With the stated three links all three are needed for the obstruction. One deletion is the minimum in the comparison that permits only deleting given links at unit cost per deletion and keeps all local distinctions. All three one-link deletions succeed. Creating structure in this calculation means forming the quotient after the presentation is consistent. The canonical quotient supplies its own occupant type. A preassigned occupant budget imposes separate colorability constraints. Transport of the declarations along local pole swaps preserves the comparison. Same-incidence equality is a valid obstruction query even if an input format reserves the external declarations for cross-incidence links. [DER-9140 derivation](../../09_information/der_9140_incidence_identity.md) · [Occupant budget claim](../../../../atlas/atlas_claim_ledger.md#der-346).

The existing Rust replay passed seven tests. Its independent partition search uses 203 equality partitions on six poles, of which 87 preserve local distinction. It agrees with closure over all 4,096 cross-incidence link sets, with 243 consistent sets, 2,916 forced-equality comparisons on consistent sets, and 49,152 possible-equality comparisons. The three-link test covers all eight subsets. [Rust replay target](../../../../code/rust/tests/spine/distinction.rs).

## Independent review records

The coordinator sent only the linked standalone briefs, with no repository tools attached. Each provider answered both independently. The coordinator checked the proposals against the formalization and finite replays. Both models distinguished an unordered proposition from a partner as data. Fable supplied the covering-relation proof sketch and the omitted-freeness control. Codex singled out the occupant-budget premise. In the synthesis, existence proved in Prop and extraction as executable data are different outcomes. The proposed general impossibility or unique-choice necessity arguments remain unresolved. The finite incidence calculation requires finite, explicit link data for its exhaustive decision procedure.

| Part | Prompt | Claude Fable 5.2 | GPT-5.3-Codex |
|---|---|---|---|
| Floor | [Markdown](floor_review_prompt.md) | [Answer](evidence/fable_floor.md) · [Receipt](evidence/fable_floor.json) | [Answer](evidence/codex_floor.md) · [Receipt](evidence/codex_floor.json) |
| Extension | [Markdown](extension_review_prompt.md) | [Answer](evidence/fable_extension.md) · [Receipt](evidence/fable_extension.json) | [Answer](evidence/codex_extension.md) · [Receipt](evidence/codex_extension.json) |

All four split requests reached their normal completion status with 128,000 tokens available to each response. The two Fable calls used 10,983 and 9,493 output tokens, including provider-reported thinking. The two Codex calls used 8,842 and 7,591 output tokens, including reasoning. The receipts bind prompt and answer bytes and record the provider, returned model, request digest, completion code, and usage. They provide a provenance trail for the proposals. The Lean and Rust commands in the derivation supply the checks.

The first two requests per provider used [the combined brief](first_things_scenario.md). The first Fable run ended at 12,000 tokens with no visible answer. The second ended at 24,000 with no visible answer. The shorter [combined Fable brief](first_things_fable_scenario.md) produced a partial answer at 12,000. The first Codex run was partial at 12,000, and the second finished under its 20,000 ceiling. [Initial Fable](evidence/initial_fable.json) · [Second Fable](evidence/second_fable.json) · [Focused Fable](evidence/focused_fable.json) · [Initial Codex](evidence/initial_codex.json) · [Second Codex](evidence/second_codex.json).

## Replaying the split requests

Build or run the Rust client below. Substitute the path of a local credential file and a fresh destination outside the repository. Replace `floor_review_prompt.md` with `extension_review_prompt.md` to replay the second part. These commands make paid API requests. Credentials are read in the client and sent to the respective provider over HTTPS. The receipts omit credential paths and private reasoning text.

```powershell
cargo run --offline --locked --manifest-path code/rust/src/tools/first_things_review/Cargo.toml --bin first_things_review -- anthropic "<LOCAL_ENV>" claude-fable-5-2 dag/derivations/01_pregenesis/owe_05/floor_review_prompt.md "<FRESH_FABLE_RECEIPT>" 128000 medium
cargo run --offline --locked --manifest-path code/rust/src/tools/first_things_review/Cargo.toml --bin first_things_review -- openai "<LOCAL_ENV>" gpt-5.3-codex dag/derivations/01_pregenesis/owe_05/floor_review_prompt.md "<FRESH_CODEX_RECEIPT>" 128000 high
```

[Rust review client](../../../../code/rust/src/tools/first_things_review/main.rs) · [Claude model specification](https://platform.claude.com/docs/en/models/fable-5-2/overview) · [Codex model specification](https://developers.openai.com/api/docs/models/gpt-5.3-codex).
