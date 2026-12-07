# Observer-context run

Pinned revision: `51ef9154c86276f4bd740e93f21fe0a6f672d5bf`
Branch: `research/observer-context-expansion`
Worktree: `C:\Users\a343o\source\repos\cogwar_observer_context_wt`

## Archive

- Inventory: 1,175 archive files and 447 zip members, 1,622 rows, 999 unique digests, 0 extraction failures.
- Reading notes: 643 unique text digests, 7 of them partial because the middle was omitted, and 2 page images. 320 unique text digests were not read. The stop is in `reading/stop.json`. Those 320 remain gaps. The four selected editions are grounded in Papers 009–011, which were read.
- Open obligations touching Papers 004 and 006–008: 2,463 owed nodes. Papers 009–012 are not DAG source nodes at this pin.

## Generation

- Opus produced 150 proposals. Billed `$1.602158`.
- Sonnet produced 150 attempts. Billed `$2.845925`. Offline replay: 148 pass, 2 fail (`N-DEC-07`, `N-SIT-07`). Failures are kept.
- Fable 5.2 was not submitted. The Anthropic balance refused the call. Fable spend is `$0`.
- Codex Astra ranked the 150 drafts on Flex. Response `resp_09ba0c06f0dc4f18006afa6000296887d18dd23f89bd63132c`. Billed `$0.59436`.
- Selection: upgrades `U-DEC-01` and `U-DEC-10`; new papers `N-OBS-02` and `N-OBS-10`. `N-OBS-02` is the same-assertion benchmark. `U-DEC-10` is the institution case. `U-DEC-15`, `U-MAT-06`, and `U-MAT-07` were not selected.

## Editions

- Paper 013, `N-OBS-02`: same claim, case A salience with the admitted mask fixed, case B a rule-admitted observation. 22 Lean theorems.
- Paper 014, `N-OBS-10`: report, finding, and authorization are separate. Salience and confidence are not gates. 12 Lean theorems. DAG node `SRC-e2197507111a929d` stays `SOURCE_CLAIM_OWED_REVIEW`.
- Paper 009 edition 0.2, `U-DEC-01`: process witness. A self-report without a trace stays unclassified. Authority stays none. 9 Lean theorems. Draft 0.1 still has 22.
- Paper 011 edition 0.2, `U-DEC-10`: logged suppression versus a dropped correction. The class does not require the incumbent claim to be false. 10 Lean theorems. Draft 0.1 still has 9.
- Python and Rust agree on the fixtures. `verify_repository` passed 47 commands and the links in 525 Markdown files. The Atlas DAG remains 41,002 nodes and 1,865 edges.
- Astra reviewed the four Lean modules and four checkers at reasoning effort `max`. Response `resp_0aad14c91cd219b7006afa668cbf8c87d183666e76d6b61d99`. It returned no defects. Review bill `$0.28814`. Combined Astra spend `$0.8825`.

## Not done

- A HoTT or higher-category lift of the triangle cover is not formalized.
- `dag/derivation_dag.json` and the claim ledger were not edited. Inserting nodes without a matching recount fails the gate. The checks live under `dag/derivations/observer_context_2026_11_15/`.
- The branch has not been pushed.
