# What can a table of interpreters describe?

Imagine a table with three rows. Each row names a program. Across the top are three starting sheets. Run the same event, “write a note”, in every box and count the notes on the resulting sheet.

| Program | Sheet 0 | Sheet 1 | Sheet 2 |
| --- | ---: | ---: | ---: |
| A | **0** | 0 | 0 |
| B | 1 | **1** | 1 |
| C | 0 | 1 | **2** |
| Your new rule | **1** | **2** | **3** |

Make the last row by adding **one** to each diagonal entry. It differs from A on sheet 0, from B on sheet 1, and from C on sheet 2. No row can be the new rule on every sheet. The archived proof performs the same test for any finite list of codes by building indexed worlds, evaluating the selected program, then appending a note to its result.

### Which actions were supplied?

The archived constitution has six Boolean switches: deduplicate new tokens, guard requirements, guard acceptance, check budget, check license, and require a refusal certificate. This gives 64 descriptions. `Initiality` applies six behavioural probes with the stipulated rules. Exactly the all-on kernel passes all six. The comparison class and tests are supplied. It is possible to agree with every coded behaviour and still leave the meaning of an extra code open.

| Input to the interpreter | Refusal-aware evaluator | Total extension I | Total extension J |
| --- | --- | --- | --- |
| Any of the 64 codes | Returns its interpreted event result | Same coded result | Same coded result |
| The extra code `none` | Returns `none` | Performs the ordinary kernel step | Performs a rule missed by all 64 |

Lean constructs both total extensions and proves they differ on the extra code. Here `none` in the output is the typed result of the supplied partial evaluator. It places no constraint on what a separately defined total evaluator must do there.

### Replaying, selecting, growing

- **Replay.** Supply an initial world and an event list. Running the all-on description through the list reproduces the ordinary operational replay exactly. Repeating the same token acceptance three times can produce the same endpoint as doing it once.
- **Selection.** `Completion` provides either an available repair or, under its hypotheses, an obstructed case with endpoint extensions. Recording a certified refusal preserves its named operational tests. A menu and a record still leave the executed branch to be specified.
- **Growth.** The represented tower explicitly supplies a policy. At each generated stage its offered family has one block. After *k* stages its data list has *k+1* entries. That is a theorem about this driver on its own starting world.
- **Reachability.** `ControllerCategory` exhibits distinct strict simulations that give the same result on all states reachable by replay from genesis. Agreement on runs from the seed leaves other input states open.
- **Locality.** At fixed radius and with one finite colour bound across all chain lengths, the local strategy class eventually faces an obstructed pair and cannot clear every chain. `Fires` refers to base obstruction in sufficiently long chains. A strategy with richer information can both face an obstruction and clear it. The finite interpreter diagonal and this finite-window counting argument use different terms.

There is already a pregenesis diagonal result in `InternalMetatheory`. Its finite-list witness uses a common test at genesis. The archived interpreter proof here uses one indexed world per listed code. Both give a behaviour a supplied finite evaluator family misses. Neither construction requires a physical observer outside a universe.

Lean bridge (`../../../../lean4/OmegaCodexEschaton/InterpreterLimits.lean`, historical path, not in current tree) · Compiler receipt (`primitives__omega_codex_eschaton__verification__interpreter_limits.json`, historical path, not in current tree) · Previous lesson (`primitives__omega_codex_eschaton__boundary_weights.md`, historical path, not in current tree)
