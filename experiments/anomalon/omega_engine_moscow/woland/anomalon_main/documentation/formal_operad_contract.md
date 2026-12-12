# Woland operad and repair: formal scope

AuthorityEffect: None.

The user's 2026-10-15 direction reinstates formal work after correcting
unsupported claims. **The user removed HoTT goals on 2026-10-16.**
The earlier experimental-engineering decision remains historical context.
The practical 22-role Retinue and PFP preparation/checking boundary remain the
runtime contract; formal results must identify their implementation bridge.

## Owners and remaining obligations

| Mission item | Existing owner and precise obligation |
| --- | --- |
| A1, colours | OEWAS retains its ten coarse colours. `infrastructure/operad_contracts.py` supplies concrete mission wires and RawSpan/GateWitness/CochainDefect/TerminalStatus refinements. `wire_colour_ports()` binds their schemas and validators through the existing typed catalog model; `validate_wire_colour()` executes those validators. These declarations do not confer held `Terms`. |
| A2, operations | `infrastructure/typed_operad.py` executes the four stronger mission signatures through injected PFP/checker ports and the existing native plan. The full Retinue's historical State-to-State bindings remain readable and unchanged. Persona, operation, skill, verifier and authority remain distinct. |
| A3, composition | `omega_operad_theory::kernel::terms` owns planar substitution and revalidates public trees on held `Terms`. `kernel::reindex` adds a checked explicit input action over those trees. The workflow host routes external values and plan references through that action. `ExplicitInputAction.lean` proves action/graft equivariance; `ExplicitGraftLaws.lean` proves complete tree/order units and nested/disjoint laws. The checked runtime/wire-to-model mapping remains open. The eight-stage adapter retains ordered prefix frames. No automatic permutation expansion is performed. |
| A4, rejection | `omega_codex_1/fm/lean/OmegaEngine/Moscow/Operads/` (replacing retired `lean4/research_programs/woland/`) supplies the Lean 4 Moscow operads formalization (`Colours.lean`, `Planar.lean`, `Subcolours.lean`, `Polarized.lean`, `WolandSwarm.lean`, `AxiomAudit.lean`). `gate_occurrences.py` binds four specific native negative predicates to actual invocation values and stops a parent before dispatch. The general runtime/canonical-wire-to-model correspondence remains an explicit obligation. |
| B, repair | PFP `domain/rewriting/finite_dpo.py` owns bounded graph rewriting; Woland `use_cases/checked_ddc_reuse.py` consumes it. `infrastructure/session_acset.py` retains complete sessions for one checked hint rule. `ConcretePromptRewrite.lean` proves its finite model's decoder and rule-specific preservation/confluence. `ConcreteHintDPO.lean` proves both selected pushout properties in a fixed document fibre; runtime occurrence readback and an original-task callback connect that construction. A proof of the Python JSON/chunk interpreter remains open. |
| D1, Rust | Reuse `omega_operad_theory` and `omega_woland`. `primary_gates::typed` provides 22 sealed compile-time validator selectors and a dynamic adapter. These select existing predicates; runtime bytes, signatures, resource measurements and external proof results still require execution. No new crate is needed. |
| D2, Python | `domain/contracts/gate_contracts.py` adds opt-in discriminated requests and witness receipts for all 22 primary gates. Missing evidence stays missing; supplied known fields are strict. Existing raw/historical readers remain unchanged. Request/profile/digest bindings supplement native predicates; schemas do not authenticate observations or establish a mathematical verdict. |
| D3, Lean | Formal Moscow operads mechanization lives in `omega_codex_1/fm/lean/OmegaEngine/Moscow/Operads/` under its pinned toolchain (retired `lean4/research_programs/woland/` is superseded). Kernel-checked conditional results must not be relabelled as an unconditional proof about the whole runtime. |

## Concrete runtime operations and the eight-stage pipeline

`TypedWolandOperad` supplies four opt-in operations, checked by the existing
native OEWAS plan before their injected ports run:

| Operation | Ordered input and output | Executed boundary |
| --- | --- | --- |
| `woland.hella.sanitize.v1` | `RawPacket -> SanitizedPacket` | Strict UTF-8 JSON and the declared schema, retaining the original bytes. This checks syntax, not semantic safety. |
| `woland.begemot.propose.v1` | `(Contract, Context) -> CandidateProposal` | Existing PFP preparation, the injected provider, checked envelope and retained raw capture. The candidate remains UNVERIFIED. |
| `woland.koroviev.audit.v1` | `(CandidateProposal, GroundTruth) -> FlawAudit` | Replay against the current contract/context, then the host-selected candidate checker and its candidate-bound result. Unavailable checking cannot become PASS. |
| `woland.margarita.verify-duality.v1` | `(PrimalResidual, DualMultiplier) -> DualityReceipt` | Existing native exact unweighted L1 verification, with ordered bases, exact residuals, dual feasibility and zero gap. This does not prove Gate06's tie-break or general closure. |

The operation declarations reuse `OperationV3` and its schema/validator digests.
They remain `Unchecked`/`Unheld` (`TermsFacet.UNHELD`, legacy `Unadmitted` alias
retained where callers read `.admission`) in the estate; executing these
host-selected adapters does not hold `Terms` or promote authority. Receipts
record `holds_on`, `supplies_terms`, and `authority_effect: "None"`. Standalone
Pydantic values describe bound data, not authenticated provider or checker
execution. The returned existing `RunReceipt` records the actual plan, inputs
and operation declaration. On a malformed proposal, retain `last_pfp_record` as
well as the refusal. IDE transport billing is unobserved; these adapters do not
invent a zero usage measurement.

```python
from omega_engine_woland.infrastructure.typed_operad import TypedWolandOperad

operations = TypedWolandOperad(
    native_host=native_host,
    provider=provider,
    candidate_checker=checker,
    ground_truth=host_selected_truth,
    exact_host=exact_host,
)
receipt = operations.execute("woland.begemot.propose.v1", [contract, context])
```

The native staged adapter is injected at Woland's composition boundary. PFP
continues to depend on its domain runner port. This opt-in path requires the
current canonical `pfp-staged.0.3` controller and stage specifications:

```python
from omega_engine_pfp.use_cases.execute_stage_pipeline import ExecuteStagePipelineUseCase
from omega_engine_woland.infrastructure.pfp_staged_operad import RunNativeStagedPfpUseCase

pipeline = ExecuteStagePipelineUseCase(
    storage, provider, catalog=storage, host_verifier=host_verifier,
    pipeline_runner=RunNativeStagedPfpUseCase(host=native_host),
)
result = pipeline.run_pipeline("demo_000", seed, native_staged_operad=True)
```

The explicit unary tree carries `StageFrame0` through `StageFrame11`; frame
colour k is the state after the k-th requested stage, so any subset closed under
the controller's `requires` lists runs natively, not only a prefix. Native
validation checks operation order, arity and frame colours; Python refines
payloads through the existing stage checks. Every frame retains the seed, the
requested stage subset and the complete ordered results so far, including
Stage 2 candidates, the Stage 4 candidate and Stage 5 host evidence. The source
manifest and results are checked around dispatch. Existing stop decisions
prevent later calls. Host stages (1, 5, 7, 8, 9, 10) never reach a model. The
Stage 9 receipt derives the terminal from host facts; a receipt with remaining
obligations reports `VERIFIED_WITH_RESIDUALS`, and the boolean
`all_stages_passed` concerns stage checks, not closure of those obligations.

These operations do not silently replace the historical full22 State route or
legacy stage behavior. Current `/woland` runs retain all 22 roles and the shared
PFP prepare/submit protocol. No paid provider, new registry or new scheduler is
needed to exercise the integration with an IDE session or deterministic fixtures.

## Concrete ordered-tree proofs

`PlanarTree.lean` models labelled ordered trees, external input occurrences,
one-hole contexts and two disjoint holes. It proves typing preservation, identity,
nested substitution at `i+j`, disjoint reindexing at `k+arity(g)-1`, and preservation
of rejected bound node occurrences. Repeated colours do not merge input slots;
nullary insertion is included.

`SlotSelection.lean` implements numeric external-leaf selection and proves
reconstruction, correct index, uniqueness, completeness and exact out-of-range
refusal. Its concrete `TypedTree` instantiates the existing `PartialSystem` and
rejection ideal, including quotient substitution and surviving identities. It
does not assume the ordered-tree laws as fields of an abstract structure.

The Rust normalizer now revalidates public admitted trees before substitution:
constructor invariants, recursive child arity, and colour/schema compatibility.
It refuses malformed trees instead of allowing a substitution to conceal their
invalid original boundary. Valid occurrence names and canonical bytes stay
unchanged. Finite Rust law controls cover 144 nested and 64 disjoint substitutions
with arities zero through three; these controls do not verify arbitrary compiled
execution. A checked translation of Rust metadata, port provenance, hashes and
serialization to the Lean model remains open.

## Explicit input action and concrete wire refinements

The existing kernel now pairs a checked planar tree with a private bijection
`external_to_planar`. For `[2, 0, 1]`, external values `[a, b, c]` reach the
planar leaves as `[b, c, a]`. Operation children and guarded argument slots do
not move. Repeated colours are separate occurrences. Substitution at external
slot `i` grafts at planar slot `p[i]`; the new external boundary is the outer
prefix, the inner boundary, and the outer suffix, including nullary insertion.

```python
from omega_engine_operads.skill_operad.resolver.native_runtime import run_native

receipt = run_native(inventory, wire, [a, b, c], executors, detectors,
                     host=native_host, input_order=(2, 0, 1))
```

Omitting `input_order` keeps the previous planar response and v2 receipt
serialization. Supplying it selects the distinct
`omega.oewas.operation-term.reindexed.v1` identity and a v3 execution receipt
that retains the requested order. The Python differential interpreter accepts
the same option. Invalid bijections refuse before any registered executor or
detector runs. Search does not enumerate permutations.

`ExplicitInputAction.lean` constructs finite bijections and actual ordered
tree grafts. It proves input-action identity, composition, inverse, external colour lookup,
outer/inner graft equivariance, and typed output preservation. These are
concrete Lean results; finite Rust vectors provide differential controls, not
a proof about compiled machine code or every symmetric quotient obligation.
`ExplicitGraftLaws.lean` now proves the complete `ExplicitTree.graft` pair laws,
including its permutation and explicit arity transports: both units, nested
`i+j`, and arbitrary disjoint interchange. It constructs a Fork for any two
ordered leaf occurrences and splits both physical orders under arbitrary input
permutations. The `i < k` specialization uses `k+arity(g)-1` and leaves `i`
unchanged, including nullary inserted trees. These are universal declarations
over this model, not bounded enumeration of examples.

`SymmetricGateQuotient.lean` constructs exact external-profile carriers over
those trees and proves rejected-occurrence invariance. Its input bijections
carry checked colour/output compatibility between actual profiles. The induced
Rees quotient action preserves projection, transports bottom to the correct
target profile, and satisfies identity, composition and both inverse laws.
Its composition/action naturality is determined by slots and profile actions,
independently of quotient representatives.
Both units and nested/disjoint composition laws are also proved for the actual
typed operations and lifted by quotient induction, including all bottom cases.
The disjoint typed law uses explicit before/between/after occurrence boundaries,
derives the later `k+arity(g)-1` slot and the unchanged earlier slot, and permits
either inserted boundary to be empty. Its law is not a `PartialSystem` premise.
`GateIdeal.Generated` currently generates substitution closure; it is not
automatically a symmetric ideal. The concrete action lift uses rejected
occurrences, while generic seeds need their own action-closure argument.

The four additional wire names have these concrete interpretations:

| Wire | Retained owner and validation |
| --- | --- |
| `RawSpan` | Existing PFP `SourceDocument` and `SourceByteSpan`; original UTF-8 bytes, source/span hashes and both byte boundaries. |
| `GateWitness` | Existing `NativePrimaryGateReceipt` and captured process/request/response bindings. PASS, HOLD and REFUSE stay distinct. Raw capture validation is not process authentication. |
| `CochainDefect` | Existing exact `PrimalResidual`, ordered basis and content digest; exposes a degree-one `Cochain`. The scope is the unweighted L1 residual, not optimality or general cohomology. |
| `TerminalStatus` | Existing PFP terminal vocabulary projected from a bound `FlawAudit`. A measured defect must be named by that candidate's checker receipt. Missing residual measurement stays `NOT_MEASURED`, even when the finite candidate check is accepted. |

The port registry refines `State`/`Receipt` through schema and validator digests,
preserving the ten coarse colours and old catalogs. It does not replace existing
held-`Terms` gating or silently retype historical execution records.

## A4: hereditary rejection of bound execution attempts

An ordinary output predicate does not generally define an operadic ideal.
For the gate "result is nonnegative", the unary operation `f(x) = -1` fails,
while `r(f(x))`, with `r(x) = abs(x)`, passes. The failed output set is not closed
under substitution. Filtering forbidden words from an intermediate string has
the same issue.

Instead fix the task, attempt, candidate bytes, inventory, checker version and
policy scope. Let each gate supply validated rejected **execution occurrences**.
Take their generated hereditary closure under well-typed substitution on both
sides. For every ordered boundary profile `(inputs; output)`, collapse this
family to a bottom of that same profile. This is a profile-wise Rees relation,
with a pointed completion where no rejected term already exists.

The relevant ideal condition is two-sided: if either substituted operand is
in the ideal, their composite is in it. This is the closure condition behind
operadic quotients; see [Fresse, section 1.1.10](https://pro.univ-lille.fr/fileadmin/user_upload/pages_pros/benoit_fresse/Manuscripts/PartitionHomology.pdf).
In this set-valued model use the ideal generated by the **union** of rejected
occurrences. Linear addition of ideals would require a separate linearization.

This contract does not infer that receipt validity survives arbitrary syntax
changes. A changed candidate or substituted input requires a fresh gate check.
The generated ideal preserves already-bound rejection occurrences; receipt
soundness and the concrete term realization are explicit assumptions.

The new concrete `GateFamily22 := Fin 22 -> Label -> Prop` specializes that
construction to fixed primary-gate predicates. Any checked occurrence rejected
by one member projects to bottom at its own exact input/output profile. A HOLD,
unavailable observation or arbitrary REFUSE payload does not establish that
predicate. The mathematical constructors do not extract checked labels from
native receipt JSON; that implementation bridge remains open.

Structural identities have no failed invocation. The concrete Lean tree model
proves that its identities remain outside this ideal; connecting that model to
bound runtime invocations remains a separate obligation. A rejected
identity would collapse every compatible operation through that colour.
For zero-based nested external slots, the law to realize is
`(f compose_i g) compose_(i+j) h = f compose_i (g compose_j h)`;
disjoint substitution has a different reindexing law.

A repair creates a new active candidate with a provenance link to the old
attempt. That historical link is not an active operadic child: otherwise every
repair of a failure would itself be absorbing. The old rejection remains
unchanged, and the new attempt is checked against the original task.

`HOLD`, unavailable evidence, unheld `Terms` and mathematical rejection
remain different outcomes. Diagnostic gates do not become mandatory merely
because the formal model has an ideal. A host-selected `require_pass` policy
can stop on a non-PASS result without claiming a mathematical counterexample.

## B: what the rewrite theorem must assume

The existing executor supports one bounded attributed directed-graph schema,
explicit injective matches and identity-key monic interfaces. Its finite resource
limits do not themselves define a category closed under arbitrary pushouts.
An encoding of the entire session as an ACSet needs a declared schema, attribute
carriers, morphisms and a verified correspondence to the implementation.

Adhesivity supports DPO construction and commuting parallel-independent steps;
it does not make arbitrary rewrite rules confluent. See
[Lack and Sobocinski, Adhesive Categories](https://www.brics.dk/RS/03/31/BRICS-RS-03-31.pdf).
The rules `a -> b` and `a -> c`, with `b` and `c` irreducible, are terminating
and nonconfluent. Both can preserve an unrelated protected contract vertex.

For a fixed admitted step relation, a strictly decreasing natural-number rank
and local joining paths suffice for confluence. These are premises to discharge
for the selected rules, not properties supplied by naming DPO or setting fuel.
A fuel cutoff is an execution terminal, not proof of an irreducible normal form.
If graph critical pairs are used to establish local joins, their coverage and
persistent-node tracks must satisfy the applicable strong-joinability result;
see [Plump, Checking Graph-Transformation Systems for Confluence](https://eprints.whiterose.ac.uk/195071/1/Plump.ECEASST.10.pdf).

The protected prompt query comprises ordered source-slot IDs, roles, UTF-8
bytes and source identity. Equality of that **whole query** must hold for every
admitted step. Protecting existing vertices alone does not prohibit adding a
new protected-role vertex. The independent query check therefore remains.
Preservation along a sequence follows from per-step preservation; the proof
does not establish that an arbitrary executor satisfies the per-step premise.

Generated graph IDs are not canonical under graph isomorphism. Apply an
equality-based normal-form result only after choosing an appropriate concrete
representation, or separately prove a boundary-fixing isomorphism result.
Cochain BQNF has a different carrier and repair law (`omega - d0(alpha)`).
Transporting its results through graph changes requires checked chain maps and
an actual repair potential. A branch labelled `RepairExact` is not that witness.

### Complete retained session and a fixed hint rule

`infrastructure/session_acset.py` projects a complete existing `TeamworkRun`
through the existing `FiniteACSet` and PFP `SourceDocument` carriers. The graph
contains a source-bound root, every original top-level field and every ordered
observation, including metadata and raw captures. Explicit observation positions
preserve order independently of the graph's lexically sorted identifiers.
Original UTF-8 bytes, whitespace and omitted-versus-explicit fields remain in
ordered source-document chunks. Digests alone are insufficient to recover them.
Decoding reparses those bytes and compares the whole canonical graph and document
environment. It refuses unknown/changed nodes, links, bytes and source references.

The existing small graph limits remain 128 parts, 256 links and 65,536 aggregate
attribute bytes. Complete source records use at most 32 MiB and chunks of at most
16,384 Unicode characters (65,536 UTF-8 bytes). An unsupported session refuses
explicitly; it is never reduced to a summary to fit. This is a bounded graph plus
retained attribute environment, not a claim that resource-limited objects form
an adhesive category closed under arbitrary pushouts.

The registered `woland_session_hint_v1` rule has `L=K`: the matched root remains
and `R` adds one fixed hint part and its context link. Every existing graph part,
link and source byte is protected. The checked result returns the guidance
explicitly and can occur once in this view. It grants no held immune `Terms` (`Held`) and
does not silently alter a prepared prompt. This differs from registered checked
DDC seed transport, which intentionally replaces the source task and runs fresh
source/target checks.

```python
from pathlib import Path
from omega_engine_woland.infrastructure.session_acset import (
    encode_session, decode_session, insert_session_hint,
)

original = Path("path/to/teamwork.json").read_bytes()
view = encode_session(original)
step = insert_session_hint(view, fuel=1)
checked = decode_session(step.session)
assert checked.source_wire == original
print(checked.guidance)
```

`ConcretePromptRewrite.lean` proves round trips and injectivity for its finite
ordered byte-record graph model, exact hint graph delta, complete payload
preservation and confluence of this actual deterministic once-only rule. The
source-preservation result implies preservation for any query of that retained
payload, without assuming semantic correctness. Python JSON/chunking/fresh-ID
refinement is not thereby proved. A control using both existing prompt-pilot
rules and fuel one reaches different boundary-preserving terminal graphs; it
demonstrates why the fixed-rule result cannot certify arbitrary DDC rules.

A readback of run `cdf6902b179545f4825caa6fc8f0eb47` retained all 5,448,839
source bytes and 33 observations in 333 source documents. Its 53 graph parts and
52 links became 54 parts and 53 links after the hint, with zero fuel remaining.
The original file retained SHA-256
`afaa6de33e9b33f1225f4fce221e18303facdf63d532e02bf25bedf4cc244174`.
This is schema/byte/graph readback of an existing run, not a new replay or an
accepting receipt for the current task.

## Typed native gate results

The Pydantic model preserves the existing `woland.pfp.gate-receipt.v1` wire.
PASS carries a witness and no refusal code. HOLD carries
`GATE_WITNESS_UNMEASURED` and no witness. REFUSE carries another refusal code
and no witness. The authority/diagnostic fields are strict booleans with their
existing fixed values; integer lookalikes are invalid.

The raw transport check also binds the outcome's gate ID, input digest and
echoed process/kernel/resource profile to the actual request. Rehashing altered
stdout does not make an outcome for a different request acceptable. These pure
checks do not authenticate a forged process record: the host still replays
native predicates with its pinned binary and sources.

Invalid profile input is retained as JSON in the native refusal, including
non-string values. The reader does not erase that evidence merely because it
could not be used as a successful configuration. Historical wires are read;
they are not reserialized or rewritten in place.

Export the common JSON schema through the existing model:

```python
from omega_engine_woland.domain.native_gate_check import NativePrimaryGateReceipt

schema = NativePrimaryGateReceipt.model_json_schema()
```

## Verification scope

The owning Python controls exercise actual native PASS/HOLD/REFUSE outputs,
all compiled primary/empirical IDs, contradictory payloads, stale request
bindings and preserved malformed-profile evidence. Existing full-workflow and
historical replay checks remain separate from the formal proof.

Build only the new central Lean target, `lake build WolandFormal`, under the
repository's pinned toolchain. Audit the named theorem axioms as well as
elaboration. No HoTT axiom, new provider call, concurrency subsystem or blanket
confluence claim is required by this slice. The mission remains open until the
runtime realization and rule-specific obligations above are discharged.

The earlier gate-boundary delivery (#1086) used Lean 4.34.0 (`293d5d0`) and the existing Python/native
test harness. The selected `WolandFormal` build passed; its printed theorem
dependencies use only `propext` and `Quot.sound`, or no axioms. The 20 new
gate-outcome controls, 14 Pilot 035 replay controls, two actual native checkpoint
controls and six epic-manifest controls passed. Ruff's scoped import/unused
checks and the existing 52-check republication gate passed. An attempted longer
full-workflow test was stopped; no completion is claimed for that batch.
The pinned Pilot 035 adapter, PFP adapter, continuation adapter and both retained
live-final state files kept their baseline hashes. This validation uses no paid
provider calls and does not constitute a new full-Retinue demonstration.

Regenerating the epic inventory also exposed a stale count: commit
`ef13b5cf1a5c3092454a8e076105061e4c3be254` had already retired the RIS epic.
The current manifest now covers all 32 remaining plans; the retired source
remains available in Git history. No historical document was restored or edited
to make the inventory pass.

### Concrete runtime and tree-model verification, 2026-10-16

The current native build passed all 28 mission-operation controls and 29 staged
pipeline controls. Review controls cover stale context, altered checker results,
pre-dispatch stage/seed changes, boolean-versus-integer prefix mutation, unavailable
host transport, stale `last_execution` and a failed final check. The Rust batch
passed 21 tests, including the finite law cases above and retained Python-generated
canonical vectors. The integrated `WolandFormal` build passed; the two new modules'
38 printed axiom checks use only `propext`/`Quot.sound` or none, with no `sorry`.
The 53 existing canonical-stage/runtime controls also passed during integration.

The owning implementation tests use deterministic provider fixtures, not an
accuracy experiment. The current native executable has SHA-256
`680f6da483a3b90f9cefc3cae3e43ee82beb010478eaf8c08cca94081f00f770`.
The earlier host binary remains byte-identical for historical replay and the
already-started shared Retinue run. No frozen Pilot 035 file was changed.

After rebasing onto main `de99774afa488997b918b4da3049151c61bdb891` (#1087),
the reviewed implementation files were unchanged. The shared native executable
was rebuilt for that updated dependency tree, and the combined 57 mission/staged
Python controls passed again against the resulting executable above. The Lean
and operad Rust sources were unchanged by that upstream merge.

Exact local commands, from the repository root unless a directory is specified:

```powershell
cargo build --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_symbol_game --bin omega_symbol_game -j 1 --target-dir .scratch/oewas012/native-target
$env:OMEGA_SYMBOL_GAME_HOST=(Resolve-Path '.scratch/oewas012/native-target/debug/omega_symbol_game.exe').Path
$env:TEMP=(Resolve-Path '.scratch/woland-history').Path
$env:TMP=$env:TEMP
& '.scratch/oewas012/venv/Scripts/python.exe' -B -m pytest omega_engine_woland/tests/test_typed_operad.py -q --basetemp .scratch/woland-formal/mission-current-binary --override-ini addopts=
& '.scratch/oewas012/venv/Scripts/python.exe' -B -m pytest omega_engine_pfp/tests/test_native_staged_operad.py -q --basetemp .scratch/woland-formal/final-staged --override-ini addopts=
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_operad_theory --test kernel_tests --test canonical_parity --test operad_term_unit -j 1 --target-dir .scratch/woland-formal-rust
```

From `omega_codex_1/`:

```powershell
lake -d fm/lean build OmegaEngineMoscowOperads
```

The `.scratch` virtual environment and output locations are this workstation's
working paths, not checked-in prerequisites. Other checkouts use their configured
Python environment, writable temporary directory and `OMEGA_SYMBOL_GAME_HOST`.
For the Windows IDE checker subprocess, use `PYTHONUTF8=1` and
`PYTHONIOENCODING=utf-8` to read Lean's Unicode logs without changing checker bytes.

An earlier combined staged/architecture batch reported 27 passes (24 staged and
three architecture checks) and one pre-existing architecture failure:
`omega_engine_pfp/use_cases/finite_gauge_workbench.py:22` imports infrastructure.
That same import exists at base `0564a83e3aa8bbeb79d39685e5c7c112c36fa5b8`.
No allowance was added and this unrelated file was not changed. The native staged
adapter lives in Woland infrastructure; PFP receives it through its domain port.
The epic manifest was regenerated and audits all 32 current plans.

### Shared IDE review and applied learning

Run `7fbea70d66164f8a8906ac03d529c161` retained 28 observations and contributions
from all 22 Retinue roles, with the actual IDE worker identity recorded. These
are role perspectives, not 22 independent workers. External provider dispatches
were zero; IDE billing was unobserved.

The run ended `blocked / OPEN_RESIDUAL`, with no next action and no original-task
acceptance result. Review found that the new wire models belonged at Woland's
infrastructure boundary. The existing artifact contract requires every previous
path to remain present and cannot represent retiring a path during relocation.
The required `artifact-retirement-readback` action was therefore recorded as
unavailable through the supported CLI. Its fourteen bound source files were
retained byte-for-byte before the move; no state, artifact key or old reply was
rewritten to claim a successful repair.

One scoped AutoP/auto-learn finish was submitted and digested. This partial flow
ends with learning `REVIEW_PENDING` and offers no further learning-review action.
Final diagnostics were 24 HOLD, nine BLOCKED, one REFUSE and one PASS. Natasha's
`GATE_INPUT_TOO_LARGE` refusal concerned a 139,023-byte prepared-prompt witness
request against the 128 KiB limit; it is a resource refusal, not a mathematical
counterexample. These backend limitations remain explicit follow-up work.

After the terminal checkpoint, the same outer finish applied the placement lesson:
`infrastructure/operad_contracts.py` now owns the wires and all consumers reference
it directly. The existing architecture rule was sufficient; no alias, duplicate
rule or framework was added. The relocated code passed all 28 mission controls
against the fresh native host. The unchanged original acceptance script was then
run directly, separately from the frozen run: 57 Python controls, 13 Rust kernel
controls and the selected Lean build passed. That result does not retroactively
accept the earlier run or complete its pending learning review.

The retained local checker command and result are:

```powershell
$env:PYTHONUTF8='1'
$env:PYTHONIOENCODING='utf-8'
& '.scratch/oewas012/venv/Scripts/python.exe' -B .scratch/woland-formal/acceptance.py
# Result retained at .scratch/woland-formal/original-task-after-placement.json
```

The checker SHA-256 remains
`8146001af824eac1f2dca0db1d3fea1cab4659a5a4b7ef76295409c9f6288025`.
It uses the retained earlier host plus current Rust unit tests; the fresh-host
batch above separately checks the current native build. Working UNS and UTS
remain beside `.scratch/woland-formal/teamwork.json`. No historical Pilot 035
capture, reader or pinned executable was changed.

The existing `teamwork persist --state .scratch/woland-formal/teamwork.json`
entrypoint finalized the reports under canonical
`_ic/woland/runs/7fbea70d66164f8a8906ac03d529c161-8c57146b86f5` after a filesystem
permission retry. The state SHA-256 remained
`5eff49e96ab42b87739d7f2cff3437a05ffd10bd1fefb9b4c9ecdf900aec661f`.
Publication changes reporting status only; the run remains blocked and its
learning review remains pending.

### Explicit-action and wire-refinement checks

The next increment uses the same central toolchain and existing owners. From
the repository root, after building the current native host:

```powershell
cargo build --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_symbol_game --bin omega_symbol_game -j 1 --target-dir .scratch/oewas012/native-target
$env:OMEGA_SYMBOL_GAME_HOST=(Resolve-Path '.scratch/oewas012/native-target/debug/omega_symbol_game.exe').Path
& '.scratch/oewas012/venv/Scripts/python.exe' -B -m pytest omega_engine_operads/tests/integration/test_operad_input_action.py omega_engine_operads/tests/integration/test_operad_native_runtime.py omega_engine_woland/tests/test_operad_wire_colours.py omega_engine_woland/tests/test_typed_operad.py --override-ini addopts= -q --basetemp .scratch/woland-symmetry/pytest-check
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_workflows_agents_skills --lib operad_runtime -j 1 --target-dir .scratch/woland-formal-rust
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_operad_theory --test kernel_tests --test canonical_parity --test operad_term_unit -j 1 --target-dir .scratch/woland-formal-rust
```

The selected `WolandFormal` command above now includes `ExplicitInputAction`.
Its 37 theorems include 21 printed axiom audits, using only `propext` and
`Quot.sound` or none. Rust kernel controls cover explicit input actions,
nullary/repeated-colour substitution, finite nested/disjoint laws and preserved
canonical vectors. These finite controls do not discharge the open refinement
and complete symmetric-quotient obligations listed above.

Review identified and repaired stale same-inventory plan reuse on the explicit
path. The host now echoes a checked request binding for the wire, input order
and optional native-evaluation values; the adapter compares that binding before
dispatch. Review also repaired UTF-8 endpoint validation, nested-model coercion,
native receipt alias round trips and detached same-task residual attachment.

The rebuilt native host at main base
`3ffd48f329b2864872824ddfb6188a06c846b83a` has SHA-256
`7c1d7605845b1e2807867169086bce071754113c8c1043ab49b14c9e3bd4a9cb`.
The shared IDE run's frozen original-task checker accepted the implementation:
78 Python controls, 27 Rust kernel/canonical controls and the selected seven-job
Lean build passed. Separately, the selected Rust term-unit target and three
workflow-native controls passed. These overlapping batches are not summed into
a unique test total. The run's captured model turns use `current_ide_session`;
no external provider was dispatched and IDE billing remains unobserved. The
checker's declared `provider_calls: 0` is not a billing or accounting measurement.

The GitHub jobs for implementation head
`33cf5b9311b7e10db64b04a97099cbdbaf1e05f8` did not start because the account's
payments or spending limit blocked Actions. Hosted validation is unavailable;
the results above are local checks and captured host execution.

### Completed explicit-action IDE run

Run `cdf6902b179545f4825caa6fc8f0eb47` completed with 33 observations and all
22 Retinue roles observed. Its 22 model captures, including Koroviev's second
review, identify the same actual IDE worker; these are role perspectives, not
22 independent workers. The executor is `ide`, `provider_binding` is absent,
and every model capture names `current_ide_session` with unobserved cost. No
external provider attempt is recorded or configured for this run.

Both admitted original-task checks exited zero against the unchanged twelve
bound source artifacts: 78 Python controls, 27 Rust controls and the selected
Lean build each time. The second check followed the once-only scoped
AutoP/auto-learn finish. The learner consumed the already applied strict-input,
native request-binding and candidate-bound residual corrections; it justified
no additional edit instead of duplicating existing guidance. Semantic digestion
and Koroviev's review found no new findings. Learning ended
`HOST_REPORTED_COMPLETE`, with no pending semantic review or finish action, and
the final DDC completion was recorded.

The API reports `work_status=completed`, `evidence_verdict=OPEN_RESIDUAL` and
`original_task_outcome=null`. The latter two are existing reporting semantics:
the generic evidence property is constant, and the structured outcome helper
does not emit an ordinary successful implementation-check result. Neither field
replaces the retained successful checker captures. Native diagnostics separately
remain 24 HOLD, nine BLOCKED and two PASS; complete coverage does not mean all
gates passed, prove unrestricted correctness or close the remaining formal work.

The frozen checker SHA-256 is
`a0959e72898ff14f57329488051177ac68b2c4b8ccbb5e0f6f20102d5e68b0c2`;
the final state SHA-256 is
`afaa6de33e9b33f1225f4fce221e18303facdf63d532e02bf25bedf4cc244174`.
The working state and automatic UNS/UTS are under `.scratch/woland-symmetry/`.
The reporting-only command retains this run's pinned gate/reporting host; the
acceptance script above separately uses the rebuilt implementation host:

```powershell
$env:PYTHONUTF8='1'
$env:PYTHONIOENCODING='utf-8'
$env:OMEGA_SYMBOL_GAME_HOST=(Resolve-Path '.scratch/woland-geometry/runtime/host.exe').Path
$env:TEMP=(Resolve-Path '.scratch/woland-history').Path
$env:TMP=$env:TEMP
& '.scratch/oewas012/venv/Scripts/python.exe' -B -m omega_engine_woland.entrypoints.cli teamwork persist --state .scratch/woland-symmetry/teamwork.json
```

After retrying the initial filesystem permission failure, publication finalized
under canonical `_ic/woland/runs/cdf6902b179545f4825caa6fc8f0eb47-222dd5a395ac`.
The state hash above stayed unchanged. The canonical `novella.md` and `uts.jsonl`
hashes are respectively
`17870d233b87721d2209bce779c8b1fd3bbc1711a5d609fb9ae6c93b66851ffe` and
`8c82ceeb52eabc073bf4ad7ec7f2fea99fa7cb8d0068d8426e7232cc77aa6527`.
The canonical receipt validates those files and all other bundle payloads.
Working reports reference `../teamwork.json`; canonical reports instead reference
`summary.json#/source_history`, so their respective report hashes differ.
Publication changes reporting status only; it does not upgrade gate verdicts or
rewrite the earlier blocked run.

### Graft/quotient and complete-session checks

The selected commands for this increment, from the repository root, are:

```powershell
& '.scratch/oewas012/venv/Scripts/python.exe' -B -m pytest --override-ini addopts= -q omega_engine_woland/tests/test_session_acset.py omega_engine_woland/tests/pilots/acset_prompt_rewriting/tests/test_acset_prompt_rewriting.py --basetemp .scratch/woland-quotient/pytest-check
cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_operad_theory --test kernel_tests -j 1 --target-dir .scratch/woland-formal-rust
Set-Location lean4
& "$env:USERPROFILE/.elan/bin/elan.exe" run leanprover/lean4:v4.34.0 lake build WolandFormal
```

The Python batch covers 18 new session cases and 25 existing prompt-rewrite
controls. A separate read-only exercise encoded the prior 5,448,839-byte run
with all 33 observations into 333 retained source documents; inserting the hint
changed 53 parts/52 links to 54 parts/53 links and spent one unit of fuel. Source
bytes, ordered history and the original file remained identical. This is a
representation check, not replay or authentication of that historical run.

The new Lean modules have 45 printed axiom censuses, each using only `propext`
and `Quot.sound` or fewer. Some audited declarations are definitions; this count
is not a count of independent theorems. The integrated selected build succeeds
in ten jobs. The finite runtime controls and model proofs have their respective
scopes; neither verifies the Rust compiler or closes the remaining mapping.

Run `1dc567b1bc234e5f907a68db212da3b8` completed with 33 observations, all
22 Retinue roles and 22 actual current-IDE model captures, including the final
learning review. The captures name the actual coordinator worker, not 22
independent workers. Both bound original-task evaluations exited zero against
the same six source hashes: 43 Python cases, 20 Rust kernel controls and the
ten-job Lean build each time. These repeated checks are not added into a unique
test total. The episode ledger retained exactly two completed evaluations.

The once-only scoped AutoP/auto-learn finish consumed the actual native DDC
readback. Existing code and proof-scope guidance already contained the supported
corrections, so no further mutation was justified. Digestion found no new
findings or coverage gaps; its actual Koroviev review and final DDC completion
succeeded. The IDE executor has no provider binding or recorded provider
attempt, and all model transports are `current_ide_session`; billing remains
unobserved. Final native diagnostics retain 24 HOLD, nine BLOCKED, one PASS and
one resource REFUSE, detailed below. Successful original checks do not upgrade
those diagnostics or complete the broader formal goal.

The final state SHA-256 is
`120360f5e5018cd90418691818c5db3e5ce3a3ca85317b0dc3b1c63fcf8bfb56`;
the unchanged checker SHA-256 is
`f1c55780acfde52e31ce3ea81e1707fd4ddc965cb3cdb1765c7f2a0654d1f6a8`.
A read-only round trip of that actual 5,720,840-byte state retained all 33
observations through 350 source documents; the selected hint added exactly one
part and one link and spent fuel from one to zero. The source stayed identical.

Working state/reports remain under `.scratch/woland-quotient/`. After an initial
`REPORTING_UNAVAILABLE` result, reporting-only persistence finalized canonical
`_ic/woland/runs/1dc567b1bc234e5f907a68db212da3b8-2b86ac8361ea` without changing
the state. Use the UTF-8 environment, retained gate/reporting host and TEMP/TMP
settings documented above, then:

```powershell
& '.scratch/oewas012/venv/Scripts/python.exe' -B -m omega_engine_woland.entrypoints.cli teamwork persist --state .scratch/woland-quotient/teamwork.json
```

The canonical receipt's five payload hashes were independently checked. Its
novella SHA-256 is
`ed5ff692940e6026fd4271a5185c148470092953bd04f1b1a57381727e2a27af`;
UTS is `c038ce24c4c887f8320d3f0d71a320306c9db8e2c8eabfb7dedc49f1da0e476a`.
As above, working/canonical report hashes differ because their source references
differ. `work_status=completed`, `OPEN_RESIDUAL` and the generic null original
outcome keep their existing meanings; the captured accepting checks remain
separate evidence. HoTT remains outside current completion.

### Next concrete integration boundary

The remaining runtime bridge starts at existing native receipt replay, then
binds a checked rejection to its actual operation occurrence and operands before
the executor can dispatch a parent. A reason-code string alone is insufficient:
Gate 13 can forward a caller-supplied refusal code. Initial negative branches
can reuse the exact Gate 02 closure, Gate 06 certificate, Gate 10 signed-action
and Gate 14 transport predicates. Each needs the replayed request, its actual
predicate prerequisites and a demonstrated connection to that invocation's
values. HOLD, unavailable tooling, malformed input, failed trust checks and
unheld `Terms` remain distinct. A repaired attempt links to retained
history without inheriting its rejected node as an active child.

The current integration run also exposed a concrete operational follow-up:
Natasha's final learning-post payload was 133,927 compact UTF-8 JSON bytes,
exceeding the retained host's 131,072-byte total bound by 2,855 bytes. Its two
text fields were each 59,575 bytes, below their individual 65,536-byte bound;
duplicated escaped text plus bookkeeping crossed the aggregate cap. The
134,013-byte captured request returned `GATE_INPUT_TOO_LARGE: payload exceeds
128 KiB` before the equality predicate. This is resource unavailability, not
proof of corrupt transport. Repair the existing bounded transport boundary
without truncating retained preparation, weakening equality or silently raising
limits for every gate. Preserve this refusal and its pinned host capture.

Extend the existing common gate envelope with discriminated request/witness
schemas rather than creating another registry. Preserve historical readers and
native semantic checking. State the runtime-to-model map for ordered ports,
trees, permutations and checked occurrence labels precisely; finite parity
controls do not prove arbitrary correspondence. A verified Rust compiler or
machine-code theorem is outside this implementation's requirements.

For the selected hint, the remaining categorical obligation is concrete: use
the root-only identity interface and the graph plus a fresh hint/context edge,
with morphisms preserving incidence and attributes in a fixed retained-document
environment. Prove the agreeing maps' unique mediator, then relate fresh runtime
IDs through explicit occurrence bijections. Runtime bounds govern eligibility;
they do not imply an adhesive category. Connect one admitted selected repair to
the existing DDC path and its original-task recheck. Its scoped confluence does
not establish arbitrary DPO confluence or cochain BQNF preservation.

### Checked-occurrence and selected pushout implementation

The opt-in OEWAS `occurrence_checker` runs after an actual executor returns and
before that value can reach its parent. `InvocationSnapshot` freezes canonical
JSON operands and operation metadata **before** dispatch, then records the
actual result, accounting, postorder occurrence, inventory, wire, input order,
input digest and native term identity. Repeated operation names are distinct
occurrences. Native validation checks the structural term; it does not evaluate
external PFP effects or authenticate the host's observations.

Woland's `NativeGateOccurrenceChecker` selects an entire actual output or one
ordered operand. It never substitutes a fixture or external witness. The host
pins task/attempt bytes, complete routing bindings, gate specifications, source
bytes and native binary. Two actual native executions and their raw captures
must agree. Known negative branches are deliberately narrow:

| Gate | Checked negative |
| --- | --- |
| 02, Koroviev | Exact nonzero face coboundary, `LGGR_DEFECT_DETECTED`. |
| 06, Margarita | Recomputed dual or tie-break certificate invalidity. |
| 10, Annushka | A declared signed perturbation fails the executed representation/invariance checks. |
| 14, Natasha | Recomputed byte, digest or coordinate transport corruption. |

A bound negative stops execution with `CHECKED_OCCURRENCE_REJECTED`, retaining
the original root input/output profile as a v4 `NullTree`. Earlier effects are
retained; this does not roll them back. Other refusals, HOLD, unavailable tools,
invalid native transport and caller-forwarded Gate 13 reasons remain explicit
unavailability, without constructing a rejection label. Configured external
observer/witness generation is refused by this adapter rather than ignored;
its existing owning paths remain available separately. JSON metadata alone
cannot activate a checker. An unused callback retains historical v2/v3 output.

For example, supply the actual native host through `OMEGA_SYMBOL_GAME_HOST`,
then pass the adapter explicitly to existing `run_native` or
`TypedWolandOperad(occurrence_checker=...)`:

```python
checker = NativeGateOccurrenceChecker(
    selection=bind_native_gate_check(binary_path=host_path),
    scope=GateCheckScope(task_id, attempt_id, original_task_bytes),
    bindings=(GateSubjectBinding(operation_id, "PFP-14-NATASHA", subject_slot=0),),
)
# Existing run_native(..., occurrence_checker=checker) checks that operand.
# checker.replay_rejection(snapshot, label) independently re-executes its predicate.
```

`primary_gates::typed::evaluate::<typed::Hella>` statically selects one of 22
existing native validators. It does not statically prove supplied evidence.
`domain/contracts/gate_contracts.py` adds strict current requests and per-gate
witnesses. Use `exclude_unset=True` for wire projection: omission/null evidence,
exact rational spelling and retained signed-record bytes are significant.
`validate_typed_primary_outcome` adds current-schema checks to existing digest
and profile checks; historical refusal readers remain unchanged.

The negotiated `woland.pfp-transport-pool.v2` stores an identical prompt pair
once, or two distinct texts in their original order. Indices, exact bytes,
both digests and retained coordinates are checked. New preparation requests use
it only when the actual native catalog advertises it; historical replay uses
the retained catalog, so old receipts are never silently rewritten. The existing
64 KiB string and 128 KiB aggregate limits remain in force for every gate.
The retained prior-run payload measured 133,927 bytes; its lossless pooled form
measured 67,974 bytes and passed the current native predicate. Its old capture
SHA-256 remained `6192e62370e7da5663cea8a62a12419db8b3ad70667862dc2aada8c59a7ba0e5`.
That is a new finite readback, not a replacement verdict for the historical run.

`ConcreteHintDPO.lean` constructs both pushout mediators and proves uniqueness
for the root-only identity complement and the host-plus-hint square. Graph
morphisms preserve incidence and exact attributes in one fixed, ordered, full
source-document environment. Carriers are arbitrary; runtime size bounds are
eligibility checks, not a category-closure theorem. Injective old-plus-fresh
names supply the concrete occurrence correspondence without assuming hashes
are injective. `hint_pushout_correspondence` checks the actual selected shape;
`insert_checked_session_hint` retains the original bytes and invokes the
existing DDC original-task checker. The CDC `Preserve` result covers only the
declared protected session query and grants no authorization. It is not the
graph-changing cochain BQNF theorem proposed in the original mission.

The remaining formal boundary is explicit: there is no general proof of the
Rust/JSON/Python serialization interpreter, no arbitrary DPO confluence result,
and no HoTT deliverable in current completion. The four predicate adapters and
their finite controls do not establish this wider correspondence automatically.

### Current native/model connection and composable selected repair

The [current integration contract](native_model_correspondence.md) supersedes
the earlier four-branch adapter limitation for new runs. It adds explicit
classification for every primary owner, action-bound consumption of actual
host observations, complete native normal-form/plan checking before effects,
and the exact JSON-to-typed-tree decoder in `NativeModelBridge.lean`.
An optional v5 execution record binds every actual occurrence to its static
tree path without changing historical snapshot digests. The existing eight
PFP stages forward the checker, and the selected DPO hint has a fifth host-only
typed operation backed by the original-task callback. These statements cover
the concrete corrected mission; they do not prove a compiler, unrestricted DPO
confluence or HoTT. Earlier run counts and retained bytes above remain historical.
