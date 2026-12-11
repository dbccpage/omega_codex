# Teamwork sources digested for the Woland upgrade

AuthorityEffect: None.

Reviewed at `cd6205a801c4fa2e640e805ac556e704b6b51054`, the merge of PR #782.
These are source-review notes, not freshly reproduced test or mathematical
results. The [new epic](https://github.com/dbccpage/the_symbol_game/blob/9bb95a38a10951f28ddc432a2808a7277c8652d0/omega_engine_product_planning_office/plans/epics/oewoland/epic_oe_woland_002_shared_teamwork_backend_plan.md)
is awaiting mutual review before implementation.

The user specified that local execution means **the current IDE assistant
session**, with its actual advertised tools and subagents. It does not mean a
local inference server. Both the skill and Python entry point should use the
same Woland backend; OpenRouter is an explicit alternative executor, never a
fallback from local mode.

## Source coverage and retained lessons

All 102 files in the five requested source groups were read by the Woland team.
Narratives and scripts were read directly; large JSON inventories were parsed
across all records. Six byte-identical generated teamwork-preview mirror files
were also inventoried for parity cleanup. The [source inventory](../receipts/teamwork_upgrade_plan_20261011/source_inventory.json)
records Git blob IDs, byte lengths and SHA-256, with a pinned recovery revision.
No bulk source copy or new archive is added to the repository.

| Historical source | Coverage and useful result |
| --- | --- |
| [Strategy falsifier](https://github.com/dbccpage/the_symbol_game/tree/cd6205a801c4fa2e640e805ac556e704b6b51054/Agents/teamwork/strategy_L00_N00_falser) | One Python scaling probe. A concrete adversary can expose a bad solver assumption and preserve the counterexample. Heuristic calculations and tolerances are not a general certificate or a reason to require a formal solver for ordinary code work. The separately named `.agents/teamwork` estate is outside this deletion request. |
| [PO-000 teamwork packet](https://github.com/dbccpage/the_symbol_game/tree/cd6205a801c4fa2e640e805ac556e704b6b51054/OEWOLAND/teamwork_preview) | 80 files including all worker briefs, dispatches, progress/handoffs, analyses, replay data and source manifest. Transfer compact scoped briefs, artifact ownership, a reviewer able to return a concrete defect and a short repair loop. Do not transfer a fixed 14-agent roster, dispatch-only coordinator, mandatory independent test track or a file per ceremonial phase. |
| [PFP pilot audit](https://github.com/dbccpage/the_symbol_game/tree/cd6205a801c4fa2e640e805ac556e704b6b51054/_docs/audits/pfp_pilots_2026-10-10) | All 11 files, including scripts and machine inventories. Review 338 registered/related units, 1,718 Python inventory entries, 237 duplication groups, 168 external path rows and 9,024 manifest entries as historical audit data. Shared transport/storage/accounting belongs in existing infrastructure; independent arithmetic judges and frozen paper snapshots must not be merged to manufacture agreement. |
| [Primitive-QM research record](https://github.com/dbccpage/the_symbol_game/tree/cd6205a801c4fa2e640e805ac556e704b6b51054/_intelligence/primitive_qm_eight_hour) | All eight JSON files including progress and the seven research blocks. Read actual outputs and decoded stored compressed logs without rerunning them. Transfer exact task/source/command scope, finite counterexamples, explicit missing assumptions, tractable next actions and respect for a user stop. Do not import its mathematical claims as Woland correctness evidence. |
| [Former teamwork-preview skill](https://github.com/dbccpage/the_symbol_game/tree/cd6205a801c4fa2e640e805ac556e704b6b51054/.agents/skills/teamwork-preview) | Skill and prompt-crafting reference. Keep the compact goal/constraints/acceptance brief and ask only about consequential ambiguity. Use actually available delegation tools. Discard stale paths, invented capability assumptions and the old persistence recipe; Woland already owns practical host work and five-file custody. |

## Concrete defects that inform the plan

1. **Passing tests did not close the source packet.** The PO-000 report records
   218 claimed tests, but `GATE_STATUS.md` lines 13–17 and the report's closing
   review record retain an integrity veto: closed test inventory intrusion,
   stale replay, package hash drift and claims beyond observed scope. Work
   completion must include the actual requested artifact, not a test count.
2. **Worker state can be stale.** `supporting/challenger_1/BRIEFING.md` names
   PO-000 R1–R4, while its handoff contains an older Rust/FFI mission and its
   progress remains initialized. Bind each handoff to the current task, artifact
   and next action rather than trusting the filename or worker role.
3. **Samples do not settle an unrestricted claim.** The second challenger
   reports sampled states but generalizes beyond them. Retain the finite sample
   scope and separate a checker receipt from an opinion or source title.
4. **The old skill overstates capability and canonicalization.** It assumes
   `invoke_subagent`, then treats one assistant's role decomposition as an
   alternative independent team. It equates sorted-key JSON with RFC 8785,
   refers to `_intelligence`, promises atomic four-host propagation and uses
   an obsolete four-file bundle. Use actual host capabilities and existing
   catalog, selected-package mirroring and native run writer instead.
5. **PFP provides adversarial execution lessons.** Keep private answers out of
   dispatched prompts, use strict finite checkers, bind request/spec/checker and
   response bytes, retain unknown cost, distinguish cached replay from a fresh
   provider call and avoid counting checker permutations as independent model
   trials. These historical audit findings require current checks before being
   described as current defects.
6. **Long research work needs honest stopping conditions.** The research record
   separates written proofs, native finite checks, imported assumptions and
   missing foundational bridges. A useful partial result can be delivered
   without claiming the whole research program closed. An explicit user stop
   supersedes a previous deadline or continuation instruction.
7. **Two entry points currently mean two workflows.** The skill performs IDE
   work; the CLI runs a separate OpenRouter-only signed seven-act circuit.
   Existing injected host-turn and scheduling seams can help, but neither CLI
   currently exposes a generic next-action/submit-result loop. A child Python
   process cannot discover the current IDE conversation. This is a real gap
   to solve in the first approved slice, not a hidden assumption in the plan.

## Cleanup and evidence boundaries

The requested source directories are removed after digestion. Their exact Git
blobs remain in the pinned merged ancestor, recoverable with
`git show cd6205a801c4fa2e640e805ac556e704b6b51054:<path>`.
Active documentation links are changed to pinned historical URLs. Historical
receipt interiors, snapshots and the separate saga/sprint plans remain untouched.
The three identical generated teamwork-preview skill mirrors are removed along
with their canonical package; catalog projections are refreshed using the
existing compiler, not replaced with another catalog.

The current review used actual collaborators: the coordinator, Koroviev/Yaroslava
for the teamwork packet, Jeremy/Begemot for code seams, and Hella for audit and
research-record coverage. Role names describe those real workers' review scopes;
they do not certify proof or execution. No paid provider call, upgrade
implementation, whole-suite test, native rebuild or mathematical replay is
claimed by these notes.
