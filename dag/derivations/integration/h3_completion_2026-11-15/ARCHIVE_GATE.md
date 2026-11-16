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

The 1447 files of the seeds that are not yet full derivations are [open_seed_files.tsv](open_seed_files.tsv). Seventeenth's 30 pin paths stay in [pin_files.tsv](pin_files.tsv) and are absent from that open list.

## Derivations that still block archiving

A seed is `full` when an Omega derivation accounts for the pin's derived claims and its computed checks, and names the source paths. Seventeenth is full: the claim still required was attainment for every target, and DER-503 records that this wording is false. The other 24 are not full. `partial` means a live node covers some of the pin and leaves a named gap. `absent` means no live module and no Rust check of that seed.

| derivation | files | recovery | omega nodes | what full recovery still requires |
|---|---:|---|---|---|
| base | 57 | partial | DER-87 | Orbit census, cost equality against explored rounds, and the answer tables. `Basic.lean` and `Cost.lean` are partial. |
| second | 69 | partial | DER-147 | Carrying-map converse and the pair search. `Second/Cost.lean` and `Second/Rename.lean` have no live home. |
| third | 67 | partial | DER-149 | Up-to-writing clause. `Answers.lean`, `Contain.lean`, and `Step.lean` have no live home. |
| fourth | 111 | partial | DER-149 | Two-term closed form and the bra-once bijection. `Answers.lean`, `Rename.lean`, `State.lean`, and `Step.lean` have no live home. |
| fifth | 111 | partial | | `H3SeedFifth.cleared_minimum`. The rest of Fifth has no live home. |
| sixth | 110 | partial | | `H3SeedSixth.merged_loop_minimum`. The rest of Sixth has no live home. |
| seventh | 59 | partial | | `H3AccountSeventh.fewest_changes7`. `Compare.lean`, `Rename.lean`, `State.lean`, and `Step.lean` have no live home. |
| eighth | 110 | partial | DER-99, OWE-42 | The named cost and reach, which are OWE-42. `Compare.lean`, `Rename.lean`, `State.lean`, and `Step.lean` have no live home. |
| ninth | 59 | partial | DER-99 | Counts past the bound in `two_relation_counts.rs`. `Compare.lean` and `Rename.lean` have no live home. |
| tenth | 47 | partial | DER-146, DER-172 | Tagged-cost reading C-L2. `Rename.lean` has no live home. |
| eleventh | 47 | partial | | `H3AccountEleventh` separates an r collision from s. `Rename.lean` and the ninth-state quotient have no live home. |
| twelfth | 47 | partial | DER-146 | Reading C-M2. `Rename.lean` and `State.lean` have no live home. |
| thirteenth | 47 | partial | | `H3AccountThirteenth` separates `0 r 1` from `0 s 1` after the coarser sum. The ninth-state quotient has no live home. |
| fourteenth | 47 | partial | | `H3AccountFourteenth.remove_minimum`. The two-relation census has no live home. |
| fifteenth | 47 | partial | | `H3AccountFifteenth.admitted_minimum`. `Rename.lean` has no live home. |
| sixteenth | 57 | partial | DER-144, DER-145, OWE-26, OWE-35 | Carrying-criterion search of 27,889 pairs (OWE-26) and the totals map (OWE-35). |
| seventeenth | 30 | full | DER-95, DER-165, DER-503 | Recorded by DER-503. The false attainment statement is not a theorem. `H3SeedSeventeenth.seventeenth_attainment_refuted` names `owe41_as_worded_false`. |
| eighteenth | 21 | partial | DER-95 | Letter supply, and named-round cost as a theorem. |
| nineteenth | 21 | partial | | `H3AccountNineteenth` keeps three terms under the one-pair rewrite. The 68-result census has no live home. |
| twentieth | 20 | partial | DER-95 | The order-invariance census. |
| twentyfirst | 20 | partial | DER-95 | `Refusal.lean`, and the refusing closure against the base exploration. |
| twentysecond | 69 | partial | DER-88 | `Merge.lean`, `Undo.lean`, `Record.lean`, and `Seventh.lean`. |
| twentythird | 63 | partial | DER-97, OWE-37 | `Map.lean`, and equality with Phi_1. |
| twentyfourth | 67 | partial | DER-148 | `Map.lean`, `Record.lean`, `Rename.lean`, `Swap.lean`, and reading C-I3. |
| twentyfifth | 74 | partial | DER-98, DER-148 | `Map.lean`, `Record.lean`, `Rename.lean`, and the rank `C(n-1, 2)`. |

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
