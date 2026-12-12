# Finite-QM protocol preflight, 2026-11-09

AuthorityEffect: None. Status: **NOT ADMITTED FOR A PAID 80-ITEM STUDY**.

The supplied review correctly distinguishes protocol execution from a prompt
rewrite. V6 and V7 do not establish the proposed finite-QM protocol claim. V7
measured a host-assisted procurement system, including host-computed task values
and concrete-value repair feedback. Those inputs are ineligible under finite-QM
H1/H5. Preserve the original results as evidence for that different experiment;
do not reinterpret them as answer-isolated PFP results or erase them.

The supplied main review was read. The four `review_findings/` notes were not
available in this checkout, so this audit does not claim to corroborate every
reviewer finding. The unrelated Lean, PCIV, grammar and numbered-mode findings
remain unaudited here.

## Actual owners and checks

| Obligation | Owner inspected | Finding |
| --- | --- | --- |
| G1 schema and binding | `use_cases/pfp_proposal.py`, `infrastructure/task_turn.py`, native `pfp_task_turn.rs` | Executable strict JSON/schema and task/attempt/input checks exist. Native string-profile ingress alone does not judge mathematics. |
| G2 cochain | `omega_symbol_game_runtime/src/cochain.rs` | Checks dimensions and exact chain equations, including `d1*d0=0`, on the supplied complex. Applicable cochain tasks only. |
| G3 witness | Same native evaluator, `omega_functional` certificates, `infrastructure/finite_qm_cochain_judge.py` | Checks primal/dual feasibility and matching objectives, computes Phi1/Gamma2, and compares the candidate's declarations with those values. A declaration of zero is insufficient. |
| G4 countermodel | `infrastructure/yaml/prompts/finite_qm/workflow.yaml` | A workflow obligation and feedback class. No general countermodel/underdetermination checker or 20-item refusal corpus is bound to this reference profile. |
| G5 scope | Same profile, `infrastructure/finite_qm_prompt.py`, CLI source-pin verification | Mission declarations and source bindings exist. They do not execute Lean proofs, establish a cross-language theorem, or prove an arbitrary scope claim. A task-specific predicate is still required. |
| Other Woland gates | `omega_woland/src/primary_gates.rs`, `intergates.rs`, `checker_ports.rs` | Executable retinue/intergate predicates exist. Their IDs are not G1–G5; no universal mapping follows from their presence. An unbound candidate checker returns NOT_MEASURED. |
| Existing stage/accounting lifecycle | `use_cases/pfp_stages.py`, `infrastructure/adapters/pfp_campaign.py`, `infrastructure/estimated_gateway.py` | Reuse these owners. Missing cost and ambiguous transport must stop, retaining raw bytes and outstanding holds. |
| Generic turn driver and consumers | `omega_symbol_game_runtime/src/driver.rs`, native `invoke/workflow.rs`, Python `use_cases/drive_turn.py` and `controllers/turn_driver_controller.py` | The JSON route previously advanced on candidate-declared metrics, inferred defects from their sum, and cleared obligations on declared zeroes. This was a real defect. |

G1–G5 are named obligations, not five interchangeable universal checker
functions. A rejected cochain certificate is a failed proposal, not automatically
a correct terminal refusal of the mathematical task.

## Changes in this slice

The generic two-argument `step` now returns `HOST_REPLAY_REQUIRED` for nonempty
diffs. It cannot infer mathematical effects from arbitrary source text. Empty
diffs retain their malformed rejection. The Python consumer records the new
typed rejection and increments its cemetery count without advancing the round
or clearing obligations. It also refuses legacy host acceptance records lacking
the complete before/after/candidate replay binding, including a candidate
summary disguised as a replay record. Accepted host state uses exact types;
booleans, fractional values and numeric strings are not coerced into integers.

`step_with_replay` is a trusted-host integration API. Its adapter must apply the
exact diff and recompute both before and after measurements. The driver checks
the before-state binding, host provenance, declared-versus-replayed agreement,
componentwise descent including defects, obligation consistency and sequence
overflow. Accepted receipts bind the full before/after states, actual diff and
host receipt. Replay results have no JSON deserializer. Unknown after-values in
rejection records are explicitly marked unverified.

**Limitation:** no generic source-code replay adapter is supplied. The JSON
endpoint therefore refuses all such transitions until one is registered on the
host. This closes the unsafe acceptance path; it does not pretend to solve the
missing domain integration. Its existing integer state metrics must not be
substituted for the separate exact rational cochain evaluator.

`RunFiniteQmWorkflowUseCase` now supplies a bounded stage policy using the shared
single-attempt lifecycle: derive, at most two repairs, then challenge, within
four calls and a declared output ceiling of 3,000 tokens. A checked terminal
refusal stops at P2 as the YAML specifies. An accepted candidate without a
completed challenge remains residual. A challenge needs a bound candidate,
replayed attack and valid control. Repair configuration receives enumerated
G1–G5 failure classes, never raw judge diagnostics or expected values.

The mode is now v3: three candidate attempts means one initial attempt plus two
repairs. Previously the YAML allowed only two attempts total, contrary to the
review's proposed limit. The generic two-attempt PFP policy is unchanged.

**Limitation:** the new workflow policy requires an injected independently
grading host port. There is no live finite-QM CLI/app adapter, plain-agent
checker tool, ablation adapter, or frozen 80-item corpus in this slice. A host
port is trusted code: a field named `valid_control` or `refusal_predicate_checked`
is not evidence if the port did not perform that check. These are never model
verdict fields.

The native NO_LLM control exercises an actual cochain rejection, a fresh-context
repair, a valid control and a rejected dual-witness mutation through the workflow
and the existing reservation/raw-capture/settlement lifecycle. Provider replies
and their zero-cost usage records in this test are synthetic fixtures. They are
not model trials or observed billing. The arithmetic checks invoke the native
host; this is useful integration evidence only.

The initial validation also found catalog pins stale against main, independently
of these driver changes. The catalog was regenerated from local committed source
`39ffdbb2709001c6607b3f0d94f0af3236dfb905`, retaining companion commit
`b72fad2cb34e183ef0c58aba4f252424cd3c18c9`. The companion currently has uncommitted
DAG edits. The builder's new explicit `--companion-revision` mode reads that
historical commit's Git blobs without changing its files or index; default
working-tree integrity checks remain strict. Tests cover dirty/staged source
preservation and refusal of mutable or malformed revision names. Only catalog
provenance fields changed; operation entries and old source snapshots did not.

Final validation: 151 Python cases passed, including the native controls and
controller against a freshly built host; 14 native cases passed, including the
shared driver contract in the consuming host's feature graph and its JSON route.
The republication gate passed. The legacy release checker still fails because
the baseline lacks `omega_engine_atlas`; no release certification is claimed.
Earlier disk-exhaustion/linker failures are retained in the validation log
capsule. Cache compression preserved library hashes, and the corrupt debug
symbol file was preserved under a backup name before a successful relink.

## Study admission still required

1. Bind concrete, independent predicates for all required G1–G5 obligations in
   every selected task family. For underdetermination, verify a constructive
   ambiguity witness or a genuinely missing implication; a model's UNKNOWN
   declaration must not suffice. Keep unavailable checks distinct from failure.
2. Freeze 60 specified and 20 underdetermined fresh items with independent
   correctness labels and source provenance. Keep answer instances, solutions,
   expected values and raw judge diagnostics off all model request paths.
   Calibrate near misses and valid controls before freezing; do not tune after
   seeing held-out model answers.
3. Give the plain agent the same checker as an actual callable tool, with the
   same feedback granularity and query limits. A plain prompt denied checker
   access is not this baseline. Use the same model, decoding and per-item/arm
   four-call and 3,000-token ceilings. Count challenge and tool-followup model
   calls. Report actual calls as well as ceilings.
4. Specify B-minus as a combined no-refusal/no-challenge ablation. It cannot
   identify the individual contribution of either feature; forced answers on
   underdetermined items also need separate interpretation. Do not accidentally
   change the primary correctness target between arms.
5. Freeze the review's win rule before dispatch: at least six additional correct
   specified items out of 60 and no additional false accepts; or exactly tied
   specified accuracy with at least five additional correct refusals out of 20
   and no more than three additional over-refusals out of 60. Report exact paired
   McNemar p-values. The review does not prescribe a p-value decision threshold;
   decide and record its role before collecting replies, not afterwards.
6. Score final host acceptance and independent correctness separately. Otherwise
   “false accepts” could be zero by definition. Report first-attempt/final
   results, correct refusals, over-refusals, all attempts, unresolved cases and
   costs with fixed denominators. Publish losses and incomplete runs too.
7. Snapshot current provider pricing and reserve the campaign against the
   remaining authorized budget. The 960 figure is a call ceiling, not a bill.
   V7's mean cost is not a bound for longer maths prompts, certificates,
   checker interactions or challenges. Stop on unknown usage/cost, checker
   disagreement, transport ambiguity or exhausted reservations.

The original v6/v7 results and archives were not rewritten. V7 remains on its
separate branch/PR; these fixes are based directly on main. Existing expanded
v7 evidence in the working directory is retained and excluded from this
changeset. The two named Claude input archives were already absent when checked;
this task did not delete them.

Paid calls in this preflight: **0**. General protocol efficacy: **UNMEASURED**.
See `finite_qm_preflight_validation_20261109.json` for checks and limitations.
