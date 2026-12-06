# G38 — empty executor

AuthorityEffect: None. Side draft. Kill. No function in this packet executes CODA, Prime, or DDC.

## Five fields

1. **Source.** `GEN-WDP-O05` states an open governance row: jurisdiction, appeal, facts, agreement, and CODA/Prime/DDC execution are not recovered from a typed decision, a replay receipt, or a source hash (`atlas/archive/001_witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`, line 91). The charter kills those execution mandates as readings of this draft (`grok/CHARTER.md`, lines 39–46). The saved replay object sets `authority_effect` to `None` and lists coda-path strings under `unresolved_evidence`, not under a function that ran (`auth_incompleteness_formal_replay.json`, lines 1–20 and 43–49).
2. **Assumptions.** The parties share one packet with an executor slot. The slot is empty. The three names may be written as labels beside the slot. A label is not an element of a function type. Terms are: empty slot, three names, no application. There is no outside viewer who could treat a name as a run.
3. **Intended result.** The kill is the empty slot. Python asserts that the executor component is absent. It does not call a function under any of the three names.
4. **Checks.** A presence test on the slot, and a refusal to treat `authority_effect: None` as a successful call. No Lake build, no Cargo run, no archived `coda_application` or `pfp_calculus` execution. Those trees stay untouched (`grok_passes_5_plus_results.md`, lines 111 and 145–147).
5. **Unresolved.** `GEN-WDP-O05` stays open at the register’s own wording. Specifying an enforcement map would be a different packet with a non-empty function and a separate check. This packet does not contain that map.

## What the parties can check

They can check the shape

| slot | shared value |
| --- | --- |
| `executor` | empty |
| name `CODA` | label only |
| name `Prime` | label only |
| name `DDC` | label only |
| `authority_effect` on the opened replay JSON | `None` |

Emptiness is the exhibit. The three names sit in the killed-readings list so that a later reader cannot smuggle a call by renaming the empty slot.

The replay JSON’s `unresolved_evidence` array (lines 11–17) contains path strings that mention projection-obstruction notes and a `lakefile.lean`. A path string is not an application. The same object’s packet block still ends at `terminal: open` with `authority_effect: None`.

## What the check does not support

- It does not say CODA, Prime, or DDC are impossible programs in some other repository. It says this packet has no function that runs them.
- It does not discharge `OWE-4264` by leaving the executor empty. Emptiness is not the discharge edge of G36.
- It does not set a standing bit. An empty function slot is not a role, a jurisdiction, a permission, a procedure, or an appeal (`G35` keeps those as data; this packet does not even store them as an executor).
- It does not identify the frozen demonstration packages with a native implementation. The pass note says PFP in the register is a fence: one archived episode is not a native implementation (`grok_passes_5_plus_results.md`, lines 145–146).
- It does not convert `guardedEnforcement` in `fm/lean/WitnessedDifference/WdpBatch13.lean`, lines 47–58, into a call of CODA, Prime, or DDC. That definition is a Boolean combination of three fields on `GovernancePacket`. It is not an element of this packet’s executor slot.

The killed reading is: “the packet names the programmes, therefore some function in the packet executes them.” The name without an inhabitant is the countermodel.
