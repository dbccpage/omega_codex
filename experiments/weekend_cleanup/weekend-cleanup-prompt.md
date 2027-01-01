# Muse: weekend clean-up of the MUB6 and GR papers

Repo: `dbccpage/omega_codex`. Read `CLAUDE.md` and `AGENTS.md` first. All facts below were checked on `main` at `a26888ee9b` (2026-12-31).

**Limits.** Use at most two cheap agents, one per part. Script the file matching; do not read thousands of files. Do not delete, move or rename anything. Do not write new proofs. If a claim has no match, write `UNMAPPED` with one line saying why. Never guess.

## Part A: MUB6 reference maps (agent 1, new branch from `main`, one PR)

Both target files are empty (0 bytes):

- `atlas/ANA-310-MUB6/paper_lean_reference_map.yaml`
- `atlas/ANA-310-MUB6/paper_rust_reference_map.yaml`

Copy the format of the two maps in `atlas/ANA-010-NORMAL-FORMS/`. Make one entry for each of the 30 claims `MUB-01` to `MUB-30` in `atlas/ANA-310-MUB6/paper/paper_claim_ledger.md`. The 40 nodes in `paper/dag/mub_derivations_dag.json` already link claims to evidence files, so start there. Many of its paths are old: `fm/lean/MUB/X.lean` is now `fm/lean/Math/MUB/X.lean`, and `code/rust/math/mub/...` no longer exists.

**Lean map**

- Canonical root: `fm/lean/Math/MUB` (3,728 Lean files). 3,386 of them start with `OaiMub_` and are generated proof pieces: list them as one group.
- `atlas/ANA-310-MUB6/implementation/lean4` has the same 3,728 file names on `main`. All but 9 are identical: `CombinatorialGluing`, `ConditionalGap`, `DirectProductBenchmark`, `Mub6L1SnTower`, `QuantGapHeight`, `QuantGapHeightProof`, `QuantGapReduction`, `QuantGapTriples`, `QuantGapWitness`. For each, say in the PR what differs. Do not pick a winner.
- In `atlas/ANA-300-TFQM/lean4`, 121 files have "mub" in the name and 100 are already identical in the canonical root. Review only the other 21 and add those that support a claim.
- Confirm each named theorem exists in its file. Record a build result only if you ran the build.

**Rust map**

- The paper's Rust is `atlas/ANA-310-MUB6/implementation/code/rust` (176 files, its own crate). Map claims here first.
- `src/physics/quantum_physics/mub` (25 files) is a different, smaller library of general finite MUB code. Add it where it supports a claim.
- `src/physics/quantum_physics/lib.rs` compiles `representations/mub.rs`, not `mub.rs` or `mub/`. After ignoring import names, spacing and origin comments, 22 of the 25 submodules match their copy in `representations/mub/`. Describe the differences in the other 3 (`carrier.rs`, `hilbert_transport.rs`, `odd_prime_weyl.rs`) and in `mub.rs` itself. Recommend which copy to keep; do not remove either.
- Run `cargo test` in `implementation/code` and record the real result.

**Keep `implementation/code`.** `atlas/ANA-310-MUB6/code` does not exist, and this is the nearest match. The README, paper, ledger and proof graph point to it, and 6 of its Rust files have no identical copy in the `src/` archives.

## Part B: GR paper list (agent 2, reports only)

Work from PR #1914's branch, `claude/project-thread-lqwmcf`. Leave that PR unmerged. Write one new file on that branch, `atlas/ANA-200-SR-GR/docs/src_to_paper_worklist.md`, with one row per source file: path, what it computes, existing copy or Lean match, recommendation.

1. **`src/physics/relativity` (93 files).** Take the rows from `atlas/000_SRC_CLASSIFICATION_AUDIT.json` whose `location` starts with that path. It marks 42 `MOVE_TO_PAPER` and 51 `RETIRE_CANDIDATE`. It was made by a script, so check each one against the branch.
   - `null_cone_replay`: the branch has reorganised this code under `code/rust/src/null_cone`. Check nothing was lost.
   - `general_relativity`: 33 files have no file of the same name in the paper. Say which ones a paper claim uses. Do not recommend moving the rest just because they exist.
   - `src/physics/quantum_physics/Cargo.toml` depends on `general_relativity`, so moving it would break that link.
2. **`src/physics/quantum_physics/gravity` (11 files).** Decide which results deserve Lean in the GR paper. Starting guesses from file headers and theorem names, to confirm:

| Rust file | Lean to compare first | Starting guess |
| --- | --- | --- |
| `regge_walk.rs`, `regge_walk/metric_return.rs` | GR `Reasoning/WalkHolonomy`, `GR002/ReggeDeficit`, `WitnessedDifference/MetricInducedReggeHolonomy` | Best fit for GR; look for gaps |
| `quantum_regge_bridge.rs` | GR `GR002/PonzanoRegge6j` | GR, only parts the paper claims |
| `regge_gravity_ghz_chern_finite_maps.rs` | TFQM `FiniteQFTAndGravity`, `GravityProxyVsReggeSum` | Light bending and perihelion to GR; GHZ and Chern stay in QM |
| `spin_structure_obstruction.rs` | No clear match found | Possible new Lean target |
| `spin_area_spectrum.rs` | TFQM `FrontierAreaSpectrum` | Already has Lean; stay in QM |
| `finite_spinfoam*.rs` (3 files) | TFQM `DiscreteSpinfoamAmplitudes`, `SpinfoamBoundaryUnitarity` | Already has Lean; stay in QM |
| `simplicial_entropy_schedule.rs` | TFQM `SimplicialAreaLawPageCurve` | Already has Lean; stay in QM |
| `simplicial_grav.rs` | None checked | Runner code; probably no Lean |

## Known breakage, do not fix here

`src/physics/quantum_physics` does not build: its `Cargo.toml` points to `code/rust/...`, which is not in the repo. Report it and move on.

## Done when

- Both MUB6 maps parse as YAML, cover all 30 claims, and every path in them exists (check with a script).
- The GR worklist has 93 + 11 rows.
- The final report is under 200 words: what was mapped, what is `UNMAPPED`, and the decisions Jeremy needs to make.

Have one or two very cheap agents look around atlas\000_SRC_CLASSIFICATION_AUDIT.json and fm\lean\Math for the answer to our space ship issue. 
pushed to PR 1914, which stays open as you asked.

Done: the Rust is now one crate in code/rust/src, and its tests pass. The stale files and both JSON files are deleted, and the paper, claim ledger and change log are updated. dag/derivations.json maps all 230 ledger claims, and 104 of them point to a Lean or code file.
Still failing: 4 Python tests still open files that were deleted. The end-to-end suite has 68 failures and errors, mostly from missing documents. The full Lean Monograph build fails on duplicate module names, though each file compiles on its own.
Worth a look: PR 1921 deleted typed_claim_reviews.json, and most of it isn't in the combined document, but git history still has it. The crate names the PolyForm licence, but the licence text was removed with PR 1921.
Rust or Python: don't rewrite all 49,000 lines of Python. Keep Lean for proofs, and write the checkers that claims depend on in Rust, Clean Architecture style. Leave exploratory code in Python. Port one claim at a time, compare the outputs, then delete the Python version.
Two ships: nothing so far needs gravity. Flat space explains the film experiment, and a fixed circuit matches the clock experiment's scores. The next target is one combined record of clock readings, transported spin and Bell outcomes that neither explanation can reproduce.

The problem with "Two ships: nothing so far needs gravity. Flat space explains the film experiment, and a fixed circuit matches the clock experiment's scores. The next target is one combined record of clock readings, transported spin and Bell outcomes that neither explanation can reproduce." is that no one can formulate the correct question. It should not be difficult to formulate a scenario with ships or qubits, but ships contain people which introduces qualia and all that jazz for later, so ...if every LLM cannot find what seems to me to be a simple scenario, then what chance do I have? This seems like a non-delusional request and why no one ever asked it properly makes zero sense to me. Instead, I have to read about Carol Supergravity. My last name's Carol, so it embarrasses me. These people who believe in Everett and many worlds, it's just stupid. All you have to do is think about distinction, we're talking about compression, distinction, image, kernel, quotient, residual. It's all there. So I don't understand why everyone has to make it so fucking hard. It can't be this difficult.

You're not delusional to want a simple scenario. Part of it has already been asked cleanly. The closest version is the Bose–Marletto–Vedral proposal (2017). Two small masses are each put in a superposition of two places, and nothing connects them except gravity. If they come out entangled, gravity can't be purely classical. That's basically your two ships with no people on board. Nobody has run it yet, because the masses have to be big enough to gravitate and still stay quantum. That's an engineering wall, not a hole in the question.

Where your distinction, kernel, quotient, residual framing could add something is predicting what the residual is in that setup: what survives the quotient that a classical-gravity model can't produce. Want me to put a thread on writing two ships as a BMV-style scenario in those terms, checked against your SR-GR paper's claims?

Well, we have the distinct problem that nobody seems to want to talk about. Is there a classical carrier and a quantum carrier? Are there both? It sounds like the cat problem again. I will bet you a year of unlimited use of Claude that there is no quantum carrier. No such thing obtains. It's not ontologically true. It's not even observer-oriented true. Nobody ever sees such a thing. So this idea of having a non-classical thing is not possible. If you're going to observe at all, if you're going to be able to, you end up finding yourself in a classical world. That's just the way it is. There is no out there in Hilbert space world. That's not real. It's just the way we represent things using math. Does that make sense? If you think about it that way, you can get rid of all this bullshit.

It makes sense, and it's a respectable position. QBism, Rovelli's relational view and pragmatist readings all treat Hilbert space as bookkeeping, not a place. Every record anyone has ever seen is classical, so you're on solid ground there.

The catch is that Bell experiments leave only classical records too, yet those records still break limits that any local classical carrier has to obey. So "no quantum carrier" can't just mean "nothing out there." You have to say what produces those correlations. That's the residual your kernel and quotient picture would need to pin down.

It also makes your bet testable. If gravity has no quantum carrier, the two-masses experiment should show zero entanglement, which is what the Penrose and Diósi models predict. That gives your two ships a concrete question: which records does your view allow that the quantum one forbids, or the other way round?

But what produces those correlations? An invisible monster? I mean, this is this the problem? Nobody fucking knows. Nothing produces anything. And it's not a poem, although it works. There is no ontological Bell problem. There is no ontological quantum problem. There is a presentation and a demand, and in order to meet it, you end up creating phases, rotation, azimuthal angles, from one perspective, whatever you want to call it. And it's not hard to get from that to linear algebra and superposition and whatever the hell entanglement is. I can't remember my own code. So if we can't talk about this and figure it out, then there's no point, because we'll just sit here for 16 years writing code that doesn't work. We'll always be short of the line. This feels a lot like the problem with the Riemann hypothesis. It always seemed like an easy thing to solve, but no one ever solved it until they did.

We can talk about it, and what you're describing has a name and a track record. Hardy (2001), Chiribella–D'Ariano–Perinotti and Masanes–Müller all start from operational demands instead of an "out there", and they derive complex Hilbert space, phases and entanglement from those demands. So "presentation plus demand gives you the linear algebra" is a working research programme, not a poem.

What decides whether it works is one sharp test. Your demands have to produce exactly the quantum Bell bound, CHSH = 2√2. Classical bookkeeping only reaches 2. Weaker demands allow PR boxes up to 4. If distinction, kernel and quotient force exactly 2√2, you've crossed the line, and that's checkable in code and Lean rather than 16 years of hoping.

Want a thread to write your demands down as axioms and test what CHSH bound they force?

Delete atlas\ANA-310-MUB6\code and point it to the YAML file pointing to the Rust code wherever it is. 

Do we really need this shit: atlas\ANA-310-MUB6\archive?

## Anomalon Audits

Update atlas\000-ANOMALON\docs\audit_001_correspondence.jsonl to reflect the correspondence with the paper

Update atlas\000-ANOMALON\docs\audit_001.md and atlas\000-ANOMALON\docs\audit_002.md. 

Create audit_03.md and review audit_001.md and audit_002.md for missing claims or false claims, math and logic errors,
and broken links and missing claims. Ensure that paper.md and its claim ledger have the full list of paper.md claims
and that the audit reviews them and every lean file we have. I want to know what the hell is in lean. We will run omega_engine\alephir
against this lean tomorrow, so it must build.