# Archive gate for H3V7N5QF@e38945d

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`. Counts below were taken from a shallow clone of that commit, the historical archive at `atlas/archive/finite_obstruction_calculus/genesis_ongoing/`, the pin delta beside it, and the ten inventories in `inventories/`. This file adds no theorem.

GitHub can be archived when both of these are true.

1. Every path in [pin_files.tsv](pin_files.tsv) has `byte_home` `archive-match` or `pin-delta`.
2. Every row in [derivations.tsv](derivations.tsv) with `blocks_archive=yes` has `recovery=full`.

## Files

[pin_files.tsv](pin_files.tsv) lists all 1902 files at the pin. Columns: `path`, `derivation`, `byte_home`, `lean_inventory_status`.

| byte_home | files |
|---|---:|
| archive-match | 1779 |
| pin-delta | 123 |
| missing | 0 |

`archive-match` means the historical archive has the same text after newline normalization. `pin-delta` means the pin bytes are the files under `atlas/archive/finite_obstruction_calculus/genesis_ongoing_pin_e38945d/`, named in that directory's `SHA256SUMS.txt`. The historical archive was not edited. Five archive paths are absent from the pin and are not part of this gate: `run_contract.md`, `tests/test_live_round_axiom_policy.py`, and three files under `meta/next_ten/02-relation-cross-guard/derivation/` (`cost.py`, `evidence/cost_checks.json`, `evidence/formal_status.json`).

The 849 files of the seeds that stay partial are [open_seed_files.tsv](open_seed_files.tsv). Seventeenth and the seeds now marked full stay in [pin_files.tsv](pin_files.tsv) and are absent from that open list.

## Derivations that still block archiving

A seed is `full` when an Omega derivation accounts for the pin derived claims and its computed checks, and names the source paths. Seventeenth was already full by the DER-503 refutation. This discharge adds a live account for each of the other 24. Thirteen of those accounts close the named gap. Eleven stay partial because a named remainder is still open. The gate is not met. `partial` means a live node covers some of the pin and leaves a named gap.

| derivation | files | recovery | omega nodes | what full recovery still requires |
|---|---:|---|---|---|
| base | 57 | partial | DER-87, OWE-5000, DER-9303 | Answer tables, explored cost, and the shipped orbit census are on DER-9303. Basic.lean and Cost.lean still omit declarations. |
| second | 69 | partial | DER-147, OWE-5001, DER-9304 | The converse and the shipped pair search are on DER-9304. Second cost and rename files still omit declarations. |
| third | 67 | partial | DER-149, OWE-5002, DER-9305 | Up-to-writing, containment, unique length, and no return are on DER-9305. Permutation reach and rows D8 and D13 stay open. |
| fourth | 111 | partial | DER-149, OWE-5003, DER-9306 | The closed form and the bra-once bijection are on DER-9306. Rows D17 and D18 stay open. |
| fifth | 111 | partial | DER-9307, OWE-5004 | The cleared minimum is on DER-9307. The remaining Fifth rows stay open. Row D19 is not decided. |
| sixth | 110 | partial | DER-9308, OWE-5005 | The one-change loop and the separation from the fifth potential are on DER-9308. The remaining Sixth rows stay open. Row D19 is not decided. |
| seventh | 59 | full | DER-9309, OWE-5006 | Closed by DER-9309. Historical helper declarations are not restated one by one. |
| eighth | 110 | partial | DER-99, OWE-42, OWE-5007, DER-9310 | Size steps are on DER-9310. The named cost and reach stay OWE-42. |
| ninth | 59 | full | DER-99, OWE-5008, DER-9311 | Closed by DER-9311. The two-term count is not the twenty-fourth orbit count. |
| tenth | 47 | full | DER-146, DER-172, OWE-5009, DER-9312 | Closed by DER-9312. Reading C-L2 is stated there. |
| eleventh | 47 | full | DER-9300, OWE-5010, DER-9313 | Closed by DER-9313. |
| twelfth | 47 | full | DER-146, DER-9300, OWE-5011, DER-9314 | Closed by DER-9314. Reading C-M2 is stated there. |
| thirteenth | 47 | full | DER-9300, OWE-5012, DER-9315 | Closed by DER-9315. |
| fourteenth | 47 | full | DER-9301, OWE-5013, DER-9316 | Closed by DER-9316. The shipped tagged census is the live home. |
| fifteenth | 47 | full | DER-9301, OWE-5014, DER-9317 | Closed by DER-9317. This admission bit is not the sixteenth aggregate. |
| sixteenth | 57 | partial | DER-144, DER-145, OWE-26, OWE-35, DER-9318 | The finite census is on DER-9318. The search of 27889 pairs stays OWE-26. |
| seventeenth | 30 | full | DER-95, DER-165, DER-503 | Recorded by DER-503. The false attainment statement is not a theorem. |
| eighteenth | 21 | full | DER-95, OWE-5015, DER-9319 | Closed by DER-9319. The shipped letter_supply call is the Rust check. |
| nineteenth | 21 | full | DER-9301, OWE-5016, DER-9320 | Closed by DER-9320. The census length is the value that function returns. |
| twentieth | 20 | full | DER-95, OWE-5017, DER-9321 | Closed by DER-9321. |
| twentyfirst | 20 | partial | DER-95, OWE-5018, DER-9322 | The discharge carrier refusal is on DER-9322. That reach is not Reach17. |
| twentysecond | 69 | full | DER-88, OWE-5019, DER-9323 | Closed by DER-9323. |
| twentythird | 63 | partial | DER-97, OWE-37, OWE-5020, DER-9324 | The example cost is on DER-9324. Equality with Phi_1 stays OWE-37. |
| twentyfourth | 67 | full | DER-148, DER-9302, OWE-5021, DER-9325 | Map, record, rename, and swap headlines are on DER-9325. Reading C-I3 stays DER-9302. Filled-mark cost stays DER-148. |
| twentyfifth | 74 | partial | DER-98, DER-148, DER-9302, OWE-5022, DER-9326 | Map, record, and rename facts are on DER-9326. The zero-loop rank stays DER-9302. Equality with Phi_1 stays OWE-37. |

The file list for each row is the paths in `pin_files.tsv` with that `derivation` value. `open_seed_files.tsv` collects those paths for the rows that are not `recovery=full`.

## Lean files with no live home

`lean_inventory_status` in `pin_files.tsv` is the per-file score from [inventories/09-lean4.md](inventories/09-lean4.md) and [inventories/10-lean4core-evidence-root.md](inventories/10-lean4core-evidence-root.md). A file is `carried` only when an opened Omega module names that path and accounts for every declaration. Two files are carried: `lean4/Seventeenth/Answers.lean` and `lean4/Seventeenth/Rename.lean`. Sixty-four are `partial`. Sixty-three are `absent`:

- `lean4/Eighth/Compare.lean`
- `lean4/Eighth/Rename.lean`
- `lean4/Eighth/State.lean`
- `lean4/Eighth/Step.lean`
- `lean4/Eleventh/Compare.lean`
- `lean4/Eleventh/Rename.lean`
- `lean4/Fifteenth/Rename.lean`
- `lean4/Fifteenth/State.lean`
- `lean4/Fifteenth/Step.lean`
- `lean4/Fifth/Answers.lean`
- `lean4/Fifth/Compare.lean`
- `lean4/Fifth/Cost.lean`
- `lean4/Fifth/Reach.lean`
- `lean4/Fifth/Rename.lean`
- `lean4/Fifth/State.lean`
- `lean4/Fifth/Step.lean`
- `lean4/Fourteenth/Rename.lean`
- `lean4/Fourteenth/State.lean`
- `lean4/Fourteenth/Step.lean`
- `lean4/Fourth/Answers.lean`
- `lean4/Fourth/Rename.lean`
- `lean4/Fourth/State.lean`
- `lean4/Fourth/Step.lean`
- `lean4/Nineteenth/Partial.lean`
- `lean4/Ninth/Compare.lean`
- `lean4/Ninth/Rename.lean`
- `lean4/Second/Cost.lean`
- `lean4/Second/Rename.lean`
- `lean4/Seventh/Compare.lean`
- `lean4/Seventh/Cost.lean`
- `lean4/Seventh/Reach.lean`
- `lean4/Seventh/Rename.lean`
- `lean4/Seventh/State.lean`
- `lean4/Seventh/Step.lean`
- `lean4/Sixth/Compare.lean`
- `lean4/Sixth/Cost.lean`
- `lean4/Sixth/Reach.lean`
- `lean4/Sixth/Rename.lean`
- `lean4/Sixth/State.lean`
- `lean4/Sixth/Step.lean`
- `lean4/Tenth/Rename.lean`
- `lean4/Third/Answers.lean`
- `lean4/Third/Contain.lean`
- `lean4/Third/Step.lean`
- `lean4/Thirteenth/Compare.lean`
- `lean4/Thirteenth/Rename.lean`
- `lean4/Thirteenth/State.lean`
- `lean4/Thirteenth/Step.lean`
- `lean4/Twelfth/Rename.lean`
- `lean4/Twelfth/State.lean`
- `lean4/Twentyfirst/Refusal.lean`
- `lean4_core/Twentyfifth/Map.lean`
- `lean4_core/Twentyfifth/Record.lean`
- `lean4_core/Twentyfifth/Rename.lean`
- `lean4_core/Twentyfourth/Map.lean`
- `lean4_core/Twentyfourth/Record.lean`
- `lean4_core/Twentyfourth/Rename.lean`
- `lean4_core/Twentyfourth/Swap.lean`
- `lean4_core/Twentysecond/Merge.lean`
- `lean4_core/Twentysecond/Record.lean`
- `lean4_core/Twentysecond/Seventh.lean`
- `lean4_core/Twentysecond/Undo.lean`
- `lean4_core/Twentythird/Map.lean`

Their pin bytes are already in Omega. Full recovery means a core-only Omega module that names the path and states the declarations, not a Mathlib import. The legacy package stays out of `lakefile.toml`.

## Not part of the derivation gate

`meta/README.md` fences `meta/`: its vocabulary is not an input, and a claim there is not an inherited theorem. The rows in `derivations.tsv` with `kind=fenced` or `kind=machinery` have `blocks_archive=no`. Their files are among the 1902, and their bytes are held. Promoting a fenced package to a DAG node is a separate choice. It is not required to archive the GitHub repository.

Owed nodes already on the DAG that this gate does not discharge: OWE-26, OWE-35, OWE-36, OWE-37, OWE-38, OWE-41, OWE-42. DER-503 records that OWE-41 as worded is false.
