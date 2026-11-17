# Archive gate for H3V7N5QF@e38945d

**Frozen on 16 November 2026.** H3V7N5QF stays frozen at the pin until Jeremy unfreezes it. See [FROZEN.md](FROZEN.md).

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`. Counts below were taken from a shallow clone of that commit, the historical archive at `atlas/archive/000_finite_obstruction_calculus/003_genesis_ongoing/`, the pin delta beside it, and the ten inventories in `inventories/`. This file adds no theorem.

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

`archive-match` means the historical archive has the same text after newline normalization. `pin-delta` means the pin bytes are the files under `atlas/archive/000_finite_obstruction_calculus/004_genesis_ongoing_pin_e38945d/`, named in that directory's `SHA256SUMS.txt`. The historical archive was not edited. Five archive paths are absent from the pin and are not part of this gate: `run_contract.md`, `tests/test_live_round_axiom_policy.py`, and three files under `meta/next_ten/02-relation-cross-guard/derivation/` (`cost.py`, `evidence/cost_checks.json`, `evidence/formal_status.json`).

Fifteen blocking seeds stay partial: base, second, third, fourth, fifth, sixth, seventh, eighth, ninth, tenth, sixteenth, twentysecond, twentythird, twentyfourth, and twentyfifth. Their pin paths are listed in [open_seed_files.tsv](open_seed_files.tsv). Every pin path also stays in [pin_files.tsv](pin_files.tsv).

## Seeds with blocks_archive=yes

A seed is `full` when an Omega derivation accounts for the pin derived claims and its computed checks, and names the source paths. A seed is not `full` while its account sets `full_recovery_honest: no`, or names a pin claim as open, not carried, or outside its carrier; `checks_g10` tests `h3_recovery_dispositions` enforce this. Seventeenth is full by the DER-503 refutation. Ten blocking rows are `recovery=full`. Fifteen stay `partial` because the named account still leaves a clause open. Condition 2 is not met. The source repository was not archived.

| derivation | files | recovery | omega nodes | what full recovery still requires |
|---|---:|---|---|---|
| base | 57 | partial | DER-87, OWE-5000, DER-9303 | Basic.lean and Cost.lean stay open on DER-9303. |
| second | 69 | partial | DER-147, OWE-5001, DER-9304 | The only-if direction of the carrying map is not a theorem of DER-9304. Second/Cost.lean and Second/Rename.lean stay open. |
| third | 67 | partial | DER-149, OWE-5002, DER-9305 | Answers, Contain, and Step stay open beyond the witnessed headlines. |
| fourth | 111 | partial | DER-149, OWE-5003, DER-9306 | D17, D18 on a general counted state, and the Answers, State, and Step declarations stay open. |
| fifth | 111 | partial | DER-9307, OWE-5004 | D3, D5, D6, D9, D10, and D14 stay open. Row D19 is not assigned to another seed. |
| sixth | 110 | partial | DER-9308, OWE-5005 | D2 through D7, D9, and D10 stay open. Row D19 is not assigned to another seed. |
| seventh | 59 | partial | DER-9309, OWE-5006 | The pin's Step7 also removes and identifies; DER-9309 covers walks that only add. The lower bound over the pin's class (fewest_changes7_lower, shortest_are_additions), the removal and identification steps, and renaming for every permutation stay open. |
| eighth | 110 | partial | DER-99, OWE-42, OWE-5007, DER-9310 | The named cost and reach stay open. The two-name statement for every well-formed state stays OWE-42. |
| ninth | 59 | partial | DER-99, OWE-5008, DER-9311 | Fewest changes for every well-formed state and every writing, commutation of a general renaming with each change, the eighth-reach lower bound of 2 from the eighth given, and orbit counts for more than two terms past total 6 stay open. The two-term count is not the twenty-fourth orbit count. |
| tenth | 47 | partial | DER-146, DER-172, OWE-5009, DER-9312 | The identification case of relation exchange in Tenth/Rename.lean, totality of the three-outcome classification as a function, the 2-term 4-round census, and the bare criterion for every state stay open. Reading C-L2 is stated on DER-9312. |
| eleventh | 47 | full | DER-9300, OWE-5010, DER-9313 | Closed by DER-9313. |
| twelfth | 47 | full | DER-146, DER-9300, OWE-5011, DER-9314 | Closed by DER-9314. Reading C-M2 is stated there. |
| thirteenth | 47 | full | DER-9300, OWE-5012, DER-9315 | Closed by DER-9315. |
| fourteenth | 47 | full | DER-9301, OWE-5013, DER-9316 | Closed by DER-9316. The shipped tagged census is the live home. |
| fifteenth | 47 | full | DER-9301, OWE-5014, DER-9317 | Closed by DER-9317. This admission bit is not the sixteenth aggregate. |
| sixteenth | 57 | partial | DER-144, DER-145, OWE-26, OWE-35, DER-9318 | The 27889-pair clause stays open with OWE-26. The carrying criterion for every well-formed state stays OWE-26. |
| seventeenth | 30 | full | DER-95, DER-165, DER-503 | Recorded by DER-503. The false attainment statement is not a theorem. |
| eighteenth | 21 | full | DER-95, OWE-5015, DER-9319 | Closed by DER-9319. The shipped letter_supply call is the Rust check. |
| nineteenth | 21 | full | DER-9301, OWE-5016, DER-9320 | Closed by DER-9320. The census length is the value that function returns. |
| twentieth | 20 | full | DER-95, OWE-5017, DER-9321 | Closed by DER-9321. |
| twentyfirst | 20 | full | DER-95, OWE-5018, DER-9322 | Closed by DER-9322. The refused image stays outside the discharge closure. |
| twentysecond | 69 | partial | DER-88, OWE-5019, DER-9323 | DER-9323 works on a chosen excess list, not on the pin's operations. merge_loses on ninth size, two_additions_return_iff for every atom, recorded as the pair (n, plain length), identify_takes for every even drop, and readBack_none_phi stay open. |
| twentythird | 63 | partial | DER-97, OWE-37, OWE-5020, DER-9324 | Map.lean has no declaration-level home. Equality with Phi_1 stays OWE-37. |
| twentyfourth | 67 | partial | DER-148, DER-9302, OWE-5021, DER-9325 | The pin's FSt.swap exchanges relations r and s and keeps the filled terms; DER-9325 swaps term names 0 and 1, a renaming example. Relation exchange, its balance theorem at the same index, and the change, cost and reachability symmetries of Twentyfourth/Swap.lean stay open. Map, record and rename are on DER-9325. Reading C-I3 stays DER-9302. Filled-mark cost stays DER-148. |
| twentyfifth | 74 | partial | DER-98, DER-148, DER-9302, OWE-5022, DER-9326 | Equality with Phi_1 stays OWE-37, and the account keeps full_recovery_honest no. The zero-loop rank stays DER-9302. |

The file list for each row is the paths in `pin_files.tsv` with that `derivation` value. `open_seed_files.tsv` collects paths for the fifteen blocking rows that are `recovery=partial`.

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
