# U1 — Genesis and Genesis Ongoing

U1 is the home of **Genesis** and **Genesis Ongoing**. We are building a cosmology from the distinctions the parties can make and testing how far its terms carry into mathematics and physics. The separate U0 program is where Jeremy is exploring possible starting terms and qualia.

Start with [RelationFoundations](RelationFoundations.lean). The four sources it imports are [PrimDiff](PrimDiff.lean), [PrimitiveCore](PrimitiveCore.lean), [DerivationBasic](DerivationBasic.lean), and [DiffInterface](DiffInterface.lean). In a client, use `import RelationFoundations` for those foundations and `import ContextProgram` for the compiled two-party program. The seven earlier public imports also live in this folder. For example, [Eschaton](Eschaton.lean) forwards to the relation foundations and [U1Genesis](U1Genesis.lean) forwards to the compiled program. To review the endpoint and contact proofs alongside U0’s marks and attributed decisions, start with the [joint reading and build guide](../U0/README.md#review-u0-with-u1-genesis).

## Run the joined Genesis program

Give the program two registered entries, a unary form, and one instance of that form for entry 0. It returns the context that separates them. The passage instrument records one column. Reading that column gives `[true]` at the first position and `[false]` at the second. Keep the form and remove that one instance. Both positions now have the same empty reading. Both positions are still on the roster.

[ContextProgram.lean](ContextProgram.lean) is the common import. `from_genesis` proves the same correspondence for every finite regime and every pair of its registered positions. Here is the chain in reading order.

| Step | What the program does | Lean |
| --- | --- | --- |
| 1 | Lists the well-formed contexts and finds a specific question whose answers differ, whenever one exists. | [ContextReadings](ContextReadings.lean) |
| 2 | Reads the current table. A funded singleton repair can identify a registered position that previously shared its reading with another position. | [PassageReadings](PassageReadings.lean) |
| 3 | Offers the context columns to the archive interpreter. It can skip a column when the surviving positions already agree on it. The final table gives exactly the requested distinctions. | [ColumnInstallation](ColumnInstallation.lean) |
| 4 | Starts the interpreter with empty stores, registers the positions, declares an empty table, and records both ordered demands for every distinct pair. | [RosterPreparation](RosterPreparation.lean) |
| 5 | Runs those events for each person’s own regime and gives the exact test for either speaker to warrant a shared encounter. | [ContextProgram](ContextProgram.lean) |

The regime, event program, interpreter rules and access to a reading are supplied terms. A retained `assertWit` event records a formal demand. To say that a person answered on this occasion takes further terms. In the checked example a human and a responsive servo produce exactly the same two grip records. Running both records through the program even gives the same repaired reading. [Work queue](WORK_QUEUE.md#joined-genesis-program) · [Replay inputs and kernel reports](program_verification.json) · [Independent review](program_review.json)

Run `python fm/lean/U1/replay.py` from the repository root with the package toolchain. For the new entry point alone, run `lake -d fm/lean build +ContextProgram`.

The [source review plan](WORK_QUEUE.md#upstream-review-register) records what U1 uses from the frozen derivation, which proofs are still candidates, and the order for reviewing the [558 upstream Lean files](source_inventory.yaml).

## Earlier modules

From the repository root, `lake -d fm/lean build GenesisFoundations` prepares both `import RelationFoundations` and the earlier `import Eschaton`. It also builds the earlier program imports through `U1Genesis`. The table lists the six original modules under their current filenames.

| Source | Subject |
| --- | --- |
| [RelationFoundations](RelationFoundations.lean) | The maintained Genesis entry point |
| [PartialObservation](PartialObservation.lean) | Partial observations and their readout |
| [EncounterCollision](EncounterCollision.lean) | A collision at an encounter |
| [ComputationDescent](ComputationDescent.lean) | When a computation survives the chosen report |
| [ReciprocalHandoff](ReciprocalHandoff.lean) | Terms for handing an answer between parties |
| [EncounterAlignment](EncounterAlignment.lean) | Matching the parties’ local encounter records |

[FourStartingPoints.lean](FourStartingPoints.lean) publishes the lab’s independent four-root experiment. For the prototype alone, `lake -d fm/lean build GenesisPrototype` prepares both `import FourStartingPoints` and `import GenesisPrototype`. The [original relocation receipt](relocation.json) identifies the archive, member and source hashes. In the importable copy, the seven old convenience names live under `Eschaton.PrototypeAliases`. That keeps the maintained `Eschaton.Irrefl` and `Eschaton.irrefl_witness_ne` available to clients of both modules. The seven definitions and all substantive proof namespaces retain their original bodies. Replacing `Eschaton.PrototypeAliases` with `Eschaton` recovers the original SHA-256 `109f153e8938d1493cbc19d857c7507f4903aadcff3a98efba7686e19983d1cf`. To build all the published U1 imports and the contact checks together, run `lake -d fm/lean build LegacyU1Imports U1ContactChecks`.

## The first U1 bridge

The U1 replay checks the earlier contact work and the joined program against their recorded theorem types and axiom lists. It also runs the reviewed bypass-contact enumeration and compares every count with the [bypass receipt](bypass_contact_verification.json), including counts per query and totals. Across eight queries, 13,128 of the 2,017,200 rows satisfy the wiring terms and the reader accepts 16.

The [U1 work queue](WORK_QUEUE.md) follows the two-grip contact and fixed-cue choice tests. The [contact receipt](contact_verification.json) and [fixed-cue receipt](fixed_cue_verification.json) retain the kernel reports and independent Lean controls.

Suppose a relation holds at the supplied pair `a, b`. One extra local term already separates the endpoints. If the same relation fails at `a, a`, identifying `b` with `a` gives a contradiction. The relation may still hold at other diagonal pairs. The [prototype](FourStartingPoints.lean) calls this result `Eschaton.Relation.ne_of_local_refusal`. Without the local refusal, the always-true relation on a one-point carrier accepts both directions.

What did those two parties actually do on this occasion? Cosmos 2 tested a live encounter and a replay with both formal edges and both local records fixed. In the replay one party's act is absent. A sound decision from either unchanged record must give the same answer in both histories. Of the four Boolean readers available to each voice, two can attest the live-only family and zero can attest the live encounter across the enlarged family. The relevant rule is [`warrantsAt_iff`](../EncounterPerformance.lean). The next U1 construction must name what the parties can use to distinguish the replay, and who supplies that term.

Counting *all* the parties costs another term. A second, disjoint pair can preserve every observation on the first pair. The [OWE-05 orbit proof and control](../../../dag/derivations/owe_05_occurrence_license/partner_orbit_coverage.md) identify exactly where coverage enters.

### Sources for the joint reconstruction

The earlier joint review tested which records a second allowed history could preserve. Read the local rows under `_genesis_lean/_genesis_lean_files`. The repository rows are pinned to the reviewed commit.

| Collection | Source | Starting declaration | SHA-256 |
| --- | --- | --- | --- |
| Local Genesis archive | `0_genesis_initial/PrimDiff.lean` | `irrefl_witness_ne` | `10d4659e3774a69695f4d37614c9f56c8e7e72b484204c68f0dd9baf98c8835e` |
| Local Genesis archive | `0_genesis_initial/PrimitiveCore.lean` | `Setting` | `63e2d3b6263930769263504385604f8861c34f2684f171026d3b7491769d88ff` |
| Local Genesis archive | `0_genesis_initial/DiffInterface.lean` | `ZeroRel` | `94432a5e2056634792ca7fc34a55540bc87494defd7d91048275b4a802f98da5` |
| Local Genesis archive | `0_genesis_initial/Apartness.lean` | `IsApart` | `ab08fd0dc417d66ba8756672676b797f73d2281a0947435f2629c060821b0288` |
| Local Genesis archive | `0_genesis_initial/ObsDescent.lean` | `descend` | `6595310b18fff4e55cea1d22f1c8d825d3b4ec4796be31cf292bfc4fd799f0ba` |
| Local Genesis archive | `0_genesis_initial/Basic.lean` | `Inst` | `bcd7c7f9bbc6a0786fcdc504a6d8efce2dc1bafe0eaac44767dd2ef16a80c019` |
| Omega Codex | [PrimitiveWitness.lean](https://github.com/dbccpage/omega_codex/blob/e8330182365631e8a07b30cfba5463dbd46d8bcb/lean4/OmegaCodexEschaton/PrimitiveWitness.lean) | `irrefl_witness_ne` | `5a6cd8798ecc6562a7ef2e73c197425b355bab45d661b3da7facb9bd6bb73aa3` |
| Omega Codex | [PointedOccurrence.lean](https://github.com/dbccpage/omega_codex/blob/e8330182365631e8a07b30cfba5463dbd46d8bcb/lean4/OmegaCodexEschaton/PointedOccurrence.lean) | `PairOrbit` | `79638fafba3e35fad20b13532615e1373d3ffe84cfc50efcf8b19e777467125f` |

[BypassContact](BypassContact.lean) tests when a quiet bypass contact warrants a contribution from the named peer at the switched sample. The [work queue](WORK_QUEUE.md#can-my-grip-tell-that-you-answered-this-choice-here) gives the wiring terms and replay and servo counterexamples. The [review receipt](bypass_contact_verification.json) records the eight public theorems and nine controls.
