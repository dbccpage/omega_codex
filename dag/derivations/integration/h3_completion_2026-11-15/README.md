# H3V7N5QF completion map (2026-11-15)

**Frozen on 16 November 2026.** H3V7N5QF stays frozen at the pin until Jeremy unfreezes it. See [FROZEN.md](FROZEN.md).

Source pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` (GitHub `main`, committed 2026-10-24, message "Merge pull request #60"). The same pin is the one named by the November integration ledger and by the live `WitnessedDifference` modules below. This file adds no DAG node and changes no theorem.

Goal of this slice: put Ongoing Genesis on the Omega Codex DAG homes so the GitHub repository can be deleted, while the historical archive stays as it is and live Lean stays core-only.

## Destination

| Omega home | Genesis path | What landed |
|---|---|---|
| Atlas archive | `paper/`, `research/`, `prompt/`, `meta/`, and the rest of the tree already stored at `atlas/archive/000_genesis/004_genesis_ongoing/` | Byte custody. A claim there is archive text. |
| Atlas pin delta | Files whose pin text differs, at `atlas/archive/000_genesis/004_genesis_ongoing/pins/e38945d/` | 123 files with the line endings recorded in `SHA256SUMS.txt`. |
| Lean | `lean4/`, `lean4_core/` | Live core-only reconstructions listed below. The legacy packages require Mathlib and are not Lake targets of Omega. |
| Rust | `code/`, `tests/` | Witnessed where a DAG node names a Rust check. The legacy tree is Python and stays archive evidence. |

## Custody against the historical archive

The historical snapshot in `atlas/archive/000_genesis/004_genesis_ongoing/` has 1897 files, excluding the nested pin delta. The original comparison accounted for line-ending differences between checkouts.

- 1779 paths match the pin.
- 113 paths differ. Their pin bytes are in the pin-delta directory.
- 5 archive paths are absent from the pin: `run_contract.md`, `tests/test_live_round_axiom_policy.py`, and `meta/next_ten/02-relation-cross-guard/derivation/` `cost.py`, `evidence/cost_checks.json`, `evidence/formal_status.json`.
- 10 pin paths were absent from the archive and are now in the pin delta: `README.md`, `LICENSE`, `.gitattributes`, `.gitignore`, `.github/FUNDING.yml`, `.claude/settings.json`, `meta/.gitignore`, `meta/next_ten/test_prompt_template.py`, `meta/review/README.md`, `meta/review/test_run_full_suite.py`.

The historical archive was not edited. Its root toolchain reads `leanprover/lean4:v4.35.0`. The pin toolchain reads `leanprover/lean4:v4.33.1`. Omega's live toolchain stays the pin in `lean-toolchain` at the repository root (`v4.33.0`).

The usual text difference is the plan-file name: the pin says `CLAUDE.md`, the archive says `run_contract.md`. That covers the paper change logs and the per-seed `prompt/*/prompt.md` files. Larger differences, checked by opening both sides or by the meta inventory:

- `lean4/lakefile.toml` mathlib revision: pin `0df444a360eaa60ab8c11dca51a86af692955474`, archive `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- `lean4/Second/Rename.lean`: pin 265 lines, archive 523 lines. The archive adds an O3 rewriting-commutation section the pin does not contain.
- `meta/next_ten/04-written-refusal/derivation/Derivation.lean`: the archive continues past the pin with stutter-closure declarations. Neither text is a live Omega module.
- `meta/next_ten/02-relation-cross-guard/` prose, `model.py`, and `MANIFEST.sha256` differ. Its `Derivation.lean` matches after newline normalization. DER-96 reconstructs part of that derivation on another carrier.
- `meta/immune_system/genesis_correspondence.md`, `meta/review_log.md`, `research/ninth/reading_the_seed.md`, and several climbing notes differ. The correspondence file is outside the derivation seal. The fence inventory opened it: the four local change kinds against the thirteen presentation classes, and the refuted alphabet isomorphism, are in the archive copy and are not a `DER-`, `OWE-`, or `TFQ-` node. Three climbing files differ by a model id or a `file:///` clone URL (`meta/climbing/launch.md`, `meta/climbing/h1_cancellation/packet.md`, `meta/climbing/h3_twin_fills/packet.md`). Their pin bytes are in the pin delta.

`meta/README.md` on the pin fences `meta/`: its vocabulary is not an input to a derivation, and a claim there is not an inherited theorem. The pin delta keeps that fence.

## Live DAG carriers

These modules were opened. Each statement in `dag/derivation_dag.json` names the legacy paths. They are core-only reconstructions on Lean 4.33, not byte copies of the Mathlib sources.

| Node | Live module | Legacy paths named in the module header |
|---|---|---|
| DER-87 | `fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean` | `lean4/H3V7N5QF/Basic.lean` |
| DER-88 | `fm/lean/WitnessedDifference/PairExcessCost.lean` | `lean4_core/Twentysecond/` (`State`, `Plain`, `Same`, `Cost`, `Reach`) |
| DER-95 | `fm/lean/WitnessedDifference/ObstructionReadings.lean` | `lean4/Seventeenth/`, `lean4/Twentieth/Order.lean`, and the base `Finite`, `Cost`, `Paths`, `Answers` used there |
| DER-96 | `fm/lean/WitnessedDifference/ObstructionProtocolWitnesses.lean` | `meta/next_ten/05-refusal-memory` and `02-relation-cross-guard` `Derivation.lean` |
| DER-97 | `fm/lean/WitnessedDifference/GaugeCostDistance.lean` | `lean4_core/Twentythird/` and seed-22 exchange and rewriting |
| DER-98 | `fm/lean/Math/WitnessedDifference/TriangleBlindness.lean` | `lean4_core/Twentyfifth/Blind.lean`, `Balance.lean` |
| DER-99 | `fm/lean/WitnessedDifference/TwoRelationChangeCost.lean` | `lean4/Ninth/`, with the additivity shape of `lean4/Eighth/` |
| DER-144 | `fm/lean/WitnessedDifference/FeedbackRecordCost.lean` | `lean4/Sixteenth/` |
| DER-145 | `fm/lean/WitnessedDifference/FeedbackRecordReach.lean` | `lean4/Sixteenth/Reach.lean`, `State.lean` |
| DER-146 | `fm/lean/WitnessedDifference/IdentificationUndo.lean` | `lean4/Tenth/`, `paper/tenth` D8, `lean4/Twelfth/Step.lean` |
| DER-147 | `fm/lean/WitnessedDifference/CarryingMapObstruction.lean` | `lean4/Second/Carry.lean`, `Step.lean`, `Answers.lean` |
| DER-148 | `fm/lean/WitnessedDifference/FilledMarkCost.lean` | `lean4_core/Twentyfourth/`, `lean4_core/Twentyfifth/Fill.lean`, `Cost.lean`, `Reach.lean` |
| DER-149 | `fm/lean/Math/WitnessedDifference/AdditiveReachContainment.lean` | `lean4/Third/`, `lean4/Fourth/` |

Finite censuses already on the DAG: DER-165 (obstruction-readings census) and DER-172 (identification-undo census).

Owed nodes that name this pin and are still open: OWE-26 (sixteenth carrying-criterion sufficiency), OWE-35 (record state to aggregate totals), OWE-36 (leftover-classification totality), OWE-37 (shift-sum to phi1), OWE-38 (split-number clique bound), OWE-41 (cost-bound attainment on every seventeenth-seed target), OWE-42 (eighth-seed cost additivity with the given names). DER-503 records the refutation of OWE-41 as worded. Archiving the papers does not discharge these nodes.

## Reconstruction still open after custody

Paper and ledger files for seeds 2–25 match the historical archive after newline normalization (paper inventories, 75 markdown files: 36 in the base-through-twelfth slice, 39 in the thirteenth-through-twentyfifth slice). Their change logs are the `CLAUDE.md` / `run_contract.md` wording and are in the pin delta. The prose being in the archive is not a Lean proof. Gaps the paper inventories found by opening the live modules:

- Base ledger D9 / O3: reach of every legal state with a term, names anywhere, and rewriting commutation. DER-87 is the loop criterion.
- Second D12 if-direction when a carrying map merges terms. DER-147 has the only-if half.
- Fourth D17–D18: two-term closed form and the `bra`-once bijection. DER-149 has counted containment.
- Fifth and sixth: the max reading of identification. No live module cites those papers.
- Eighth D4: OWE-42.
- Ninth: DER-99 carries fewest-changes-equals-size. The two-term closed form, the max reading, and exchange symmetry stay out.
- Tenth C-L2 tagged cost, and twelfth C-M2 recorded-tag cost. DER-146 is the one-step bare criterion (C-L1).
- Eleventh: no live module cites `Eleventh`. `Descent.lean` (`TFQ-0593`) is a generic fiber-constancy theorem and is not that seed.
- Thirteenth, fourteenth, fifteenth, and nineteenth: no live Lean home.
- Sixteenth O3 is OWE-26. O4, O6, and the unchosen C-R2 / C-R3 readings stay out.
- Seventeenth attainment for every listed target is OWE-41. The lower bound and two targets are in DER-95.
- Eighteenth D2 writings, and twentieth equality of recorded round with base cost, are out. `additions_diverge` is in DER-95.
- Twenty-second through twenty-fifth: DER-88, DER-97, DER-98, and DER-148 carry the cost theorems named in those modules. The paper inventories list the orbit formulas, unchosen readings, and the four-term converse of blindness as still on paper.

`meta/next_ten` has ten packages. DER-96 is a partial reconstruction of packages 02 and 05 on carriers Omega already had (`StepRM` is a `Prop` in Omega and a `Type` in the pin; `blocked_pair_cannot_add`, `refusal_preserves_state`, and `refusal_accumulates_record` are not restated). Eight pin derivations have no live module: `01-remove-bare-term`, `03-given-first-change`, `04-written-refusal`, `06-written-budget`, `07-two-term-readings`, `08-record-order`, `09-two-step-leftover`, `10-swap-as-change`. The fence keeps them from being inherited theorems. Promoting one is a separate slice.

## Archive gate

The exact list is [ARCHIVE_GATE.md](ARCHIVE_GATE.md). [pin_files.tsv](pin_files.tsv) is every file at the pin (1902 paths). [derivations.tsv](derivations.tsv) is every derivation. Ten blocking seeds are `recovery=full`, including seventeenth by the DER-503 refutation. Fifteen stay `partial`: base, second, third, fourth, fifth, sixth, seventh, eighth, ninth, tenth, sixteenth, twentysecond, twentythird, twentyfourth, and twentyfifth. [open_seed_files.tsv](open_seed_files.tsv) lists the pin paths of those fifteen (1130 paths).

Every pin file already has a byte home in this tree: 1779 match the historical archive after newline normalization, and 123 are the pin delta. Zero pin paths are missing. The five archive-only paths are not on GitHub. Archiving GitHub after those bytes are on `main` drops no pin byte. Condition 2 of the archive gate is not met, because fifteen blocking rows are still partial. The source repository was not archived.

## Checks

Newline-normalized SHA-256 comparison of all 1897 tracked archive paths against a fresh shallow clone of `e38945d`. Sampled files opened for the toolchain, `lakefile.toml`, `lean4/Second/Rename.lean`, `paper/second/change_log.md`, `prompt/second/prompt.md`, and `research/ninth/reading_the_seed.md`. Live module headers opened for the thirteen carriers. DAG ids taken from `derivation_dag.json`. Paper inventories and the `meta/next_ten` inventory are the session reports summarized above. Lake and Cargo were not run. This slice adds no Lean and no Rust.

## Filed inventories

| Report | Scope | Result used above |
|---|---|---|
| [inventories/03-research.md](inventories/03-research.md) | 56 files | 0 carried, 8 partial, 5 absent, 18 reference-only, 25 Python explorers marked do-not-import. 55 files match the historical archive. The ninth note's pin wording is in the pin delta. |
| [inventories/04-prompt.md](inventories/04-prompt.md) | 50 files | All 25 `seed_prompt.md` files match the archive by SHA-256. All 25 `prompt.md` files differ only by `CLAUDE.md` versus `run_contract.md`, and those pin bytes are in the pin delta. Eleven seeds have no live reconstruction of the changed sentence: fifth, sixth, seventh, eighth, eleventh, thirteenth, fourteenth, fifteenth, eighteenth, nineteenth, twenty-first. |
| [inventories/01-paper-base-through-twelfth.md](inventories/01-paper-base-through-twelfth.md) | 36 files | 24 papers and ledgers match the archive. 12 change logs are the plan-file wording. |
| [inventories/02-paper-thirteenth-through-twentyfifth.md](inventories/02-paper-thirteenth-through-twentyfifth.md) | 39 files | 26 papers and ledgers match the archive. 13 change logs are the plan-file wording. |
| [inventories/05-meta-fence-climbing-immune.md](inventories/05-meta-fence-climbing-immune.md) | 39 files | Fence holds. Correspondence is archived and is not a DAG node. Three climbing command files are pin-delta blockers. |
| [inventories/06-meta-next-ten-review.md](inventories/06-meta-next-ten-review.md) | 348 files | 0 carried, 2 partial (`02`, `05` via DER-96), 8 Lean derivations with no live module. |
| [inventories/07-code-base-through-tenth.md](inventories/07-code-base-through-tenth.md) | 137 Python files, base through tenth | 0 carried, 31 partial, 42 absent. Unwitnessed: first-seed orbit and cost censuses, the second-seed carrying-map converse, the fifth and sixth seeds entirely, the seventh orbit census, the eighth named cost and reach (OWE-42), ninth counts past the Rust bound, and the tenth tagged-cost reading. |
| [inventories/08-code-eleventh-through-twentyfifth-and-tests.md](inventories/08-code-eleventh-through-twentyfifth-and-tests.md) | 151 package files, 30 launchers, 167 tests | 0 packages fully carried, 10 partial, 5 absent (eleventh, thirteenth, fourteenth, fifteenth, nineteenth). |
| [inventories/09-lean4.md](inventories/09-lean4.md) | 134 Lean files, 1744 declarations | Path-named score: 2 files fully carried (`Seventeenth/Answers.lean`, `Seventeenth/Rename.lean`), 39 partial (819 declarations), 51 absent (908 declarations). Whole packages with no reconstruction citation: Fifth, Sixth, Seventh, Thirteenth, Nineteenth, and Twentyfirst, apart from import roots and axiom printers. |
| [inventories/10-lean4core-evidence-root.md](inventories/10-lean4core-evidence-root.md) | 45 Lean files, 646 evidence files, root leftovers | Evidence matches the historical archive (digest recorded in that inventory). No evidence directory is a deletion blocker. Twelve `lean4_core` modules have no live home: `Twentysecond/{Merge,Undo,Record,Seventh}`, `Twentythird/Map`, `Twentyfourth/{Map,Record,Rename,Swap}`, `Twentyfifth/{Map,Record,Rename}`. The pin `README.md` is in the pin delta. |

## Unresolved

The historical archive is not one ancestor of `e38945d`. Some of its files are longer than the pin (second `Rename.lean`, written-refusal `Derivation.lean`, cross-guard prose). Which commit those extra lines came from was not identified. The `lean4/` inventory scores a file carried only when an opened Omega file names that source path and accounts for every declaration. By that score, `Seventeenth/Answers.lean` and `Seventeenth/Rename.lean` are the only fully carried files. Thirty-nine files are partial. Fifty-one files, 908 declarations, are not named by a live module. That score is a reconstruction gap. The pin bytes of those files already match the historical archive after newline normalization, except `lean4/Second/Rename.lean`, which is in the pin delta. The legacy package requires Mathlib at rev `0df444a360eaa60ab8c11dca51a86af692955474` and toolchain `v4.33.1`.

The `code/` inventory from the eleventh seed through `tests/` is filed. Fifteen derivation packages, 151 Python files, 30 launchers, and 167 tests. No package is fully carried. Ten are partial, on the live modules already listed. Five have no Lean theorem and no Rust check: eleventh (colliding writings), thirteenth (coarser sum), fourteenth (leftover writing), fifteenth (admission not set by reaching), and nineteenth (one-pair rewrite). The sixteenth finite search is the shipped census on DER-9318, and the carrying criterion for every well-formed state stays OWE-26. The twenty-first refused image stays outside the discharge closure on DER-9322. The eighteenth letter-supply count and the twentieth order-invariance census are the shipped calls on their full rows. Seeds 22–25 have the cost and blindness theorems named above, plus bounded Rust mirrors (`change_cost.rs`, `pair_excess_counts.rs`, `record_and_fill_cost.rs`, `triangle_blindness.rs`). Their embeds, unchosen readings, and the twenty-fifth rank claim `C(n−1, 2)` do not. Python stays archive evidence. The launchers and the legacy CI tests are not Omega checks.

The `code/` inventory from `xry` through the tenth is filed. 137 Python files: 0 carried, 31 partial, 42 absent, the rest generators. The opened Lean theorems restate criteria. They do not rerun the seed censuses. Unwitnessed finite checks: the first-seed orbit and cost censuses, the second-seed carrying-map converse and pair search, the fifth and sixth seeds entirely, the seventh orbit census, the eighth named two-relation cost and reach (OWE-42), ninth counts past the bound in `two_relation_counts.rs`, and the tenth tagged-cost reading (C-L2).

The research inventory is filed. Fifty-six files: 21 reading notes, one side-note file, 8 censuses, 26 explorers. `research/notes.md` titles itself "Side notes (not cited as evidence)". Each per-derivation note except the twelfth and the thirteenth says the same about itself. Those two state the unchosen readings C-M2 and C-C2, which DER-146 does not state. The identification-only colouring, 238 of 238 legal states with at most 4 terms, is in `identification_only.py` and `notes.md` and has no Rust or Lean check. Seed-22 through seed-25 exploration scripts are not rerun by the live censuses. The seed-22 note lists `1, 4, 18, 44, 92, 170`; the opened Rust test asserts `[1, 4, 18, 44, 100, 180]`.

All ten inventories are filed in this directory. Byte custody of the pin against the historical archive is the slice above. The reconstruction queue is the owed nodes and the seeds and censuses these inventories mark absent or partial. No inventory was run through `lake` or `cargo`.
