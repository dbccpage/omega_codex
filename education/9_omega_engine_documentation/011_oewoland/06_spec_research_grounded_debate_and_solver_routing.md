# Research-Grounded Debate and Solver Routing Specification

**Bounded context:** `omega_engine_woland`
**Status:** Proposed integration contract over implemented Woland runtime surfaces
**AuthorityEffect:** `None`
**Privacy class:** Public or synthetic technical material only; no personal, family, or minor data

## 1. Scope and evidence ceiling

This specification defines a research-grounded debate protocol for the Woland
swarm. It does not change the runtime topology, authorize an action, admit a
claim, or make a persona authoritative.

The implementation boundary is explicit:

| Surface | Current state | Evidence ceiling |
| :--- | :--- | :--- |
| Nonlinear eight-scene graph assembly and exact seat requirements in [`../profile/topology.py`](../profile/topology.py) | Implemented and tested, but not the default runtime profile | Validates the declared graph, seat coverage, and configured agent separation. |
| Frozen evaluator epochs, hard gates, and candidate selection in [`../profile/selection.py`](../profile/selection.py) | Implemented | Produces supervised candidate-selection proposals, never an action licence. |
| Reproducible UNS/JSONL seal rendering in [`../profile/render.py`](../profile/render.py) | Implemented | Replays exact rendered bytes for a supplied typed seal packet. |
| Atomic five-file run-folder persistence in [`../use_cases/persistence.py`](../use_cases/persistence.py) | Implemented | Persists the supplied receipt, novella, byte-identical DDA/DDC streams, and summary without overwriting an existing run. |
| Seven-act bout service and novella renderer in [`../use_cases/bout_service.py`](../use_cases/bout_service.py) and [`../render/render_novella.py`](../render/render_novella.py) | Implemented legacy presentation path | Executes and renders its existing seven-act contract; it is not the eight-scene profile graph. |
| Public claim DAG, debate precommitments, role randomization, frozen-judge protocol, solver routing, and shared-model lineage | Proposed here | Design obligations only until schemas, ports, tests, and replay fixtures exist. |

Structural validation, agreement, dramatic force, and a green replay do not by
themselves establish that a claim is true. A named external verifier or human
reviewer remains responsible for any stronger judgment.

## 2. Proposed removable projection between the runtime paths

The current default runtime loads the seven-act council profile through
`load_woland_council_profile()`. Separately, `woland_scene_graph_v1()` provides
an implemented and tested nonlinear eight-scene graph assembly. No current
adapter renders the seven-act runtime over that graph. The following mapping is
a **proposed experimental renderer**, not current scheduler behavior:

| Experimental act | Underlying scene projection |
| :--- | :--- |
| I. Freeze | `patriarchs-ponds` |
| II. Diverge | `massolit` |
| III. Build and test | `techne-workshop` |
| IV. Localize disagreement | `variety-theatre` |
| V. Quarantine or reframe | `stravinsky-clinic` |
| VI. Compare and select | `satans-ball`, then `woland-gate` |
| VII. Seal and mine | `seal-and-mine` |

If implemented, the renderer must preserve scene IDs, visit counts, transition IDs, revisits,
and terminal state. In particular, it must not flatten the implemented repair,
rebuttal, quarantine, or reframe edges into a linear success story.

Removing the renderer or every character name must leave the underlying work
packet, scene transition, evidence references, judge inputs, and disposition
unchanged.

## 3. Public claim DAG and precommitment

### 3.1 Public records

The proposed debate state is an append-only public claim DAG with these node
kinds:

- `CLAIM`: a scoped proposition with declared assumptions and nonclaims;
- `EVIDENCE`: a content digest, verifier identity, and replay instruction;
- `OBJECTION`: a localized attack on one claim or evidence edge;
- `REVISION`: a replacement claim that retains a link to the prior claim;
- `JUDGE_FINDING`: the frozen judge's bounded observation;
- `DISPOSITION`: `HOLD`, `REFUSE`, or a proposal to continue.

Allowed edge kinds are `DEPENDS_ON`, `SUPPORTS`, `ATTACKS`, `REVISES`, and
`EVALUATES`. No node contains private chain-of-thought. Public rationales,
counterexamples, code, test output, and verifier receipts are admissible when
their disclosure is permitted.

### 3.2 Stable identity

Every node, edge, precommitment, role assignment, and judge record uses the
proposed `omega-sorted-json-no-float-v1` profile: recursively sorted object
keys, preserved array order, compact JSON separators, ASCII strings only, and
no floats. Each record kind has a distinct identifier domain such as
`omega.woland.claim.v1`, `omega.woland.edge.v1`,
`omega.woland.precommitment.v1`, `omega.woland.role-assignment.v1`, or
`omega.woland.judge-record.v1`:

```text
payload = {"schema_version": schema_version, "record": payload_without_id}
canonical_bytes = canonical_json({"domain": record_kind_domain, "payload": payload})
stable_id = "sha256:" + lowercase_hex(sha256(canonical_bytes))
```

Until a constructor and cross-language golden-byte fixtures implement this
profile, these IDs remain proposed rather than replay receipts.

Wall-clock timestamps may be optional observational metadata. They must not be
part of identity, ordering, cache keys, parentage, directory names, or replay
comparisons. Ordering uses an integer sequence and explicit parent IDs.

### 3.3 Precommitment boundary

Before adversarial turns begin, the host proposes and seals a
`DebatePrecommitmentV1` containing:

- objective, claim-scope, assumption, and nonclaim digests;
- canonicalization-profile ID and the record-kind domain-tag table digest;
- input-artifact and source-revision digests;
- public claim-DAG root;
- role-randomization nonce commitment, eligible-seat/role-set digests, and
  permutation-profile ID;
- evaluator-epoch and judge-spec digests;
- model-lineage and decoding-profile digests;
- turn, tool, verifier, and resource ceilings;
- permitted solver routes and required replay checks.

After sealing, a participant may append an objection or revision but may not
rewrite the committed root, judge, nonce commitment, eligible sets, evaluator
epoch, or budgets. A changed
boundary starts a child run linked by `REVISES`; it is not silently treated as
the same debate.

## 4. Roles, personas, and shared-model lineage

### 4.1 Removable strategy profiles

Woland, Koroviev, Begemot, Margarita, the Master, and every other persona are
optional strategy profiles that select prompts, question styles, or solver
routes. They are not principals and have no verdict, receipt, admission,
publication, merge, or registry authority.

The host—not a persona—constructs canonical IDs and receipts. A persona may
propose a disposition. A host record may report a named verifier result, while
external authorization remains at a separate human or policy boundary.

### 4.2 Role randomization

Before the precommitment is sealed, the host chooses a nonce and records only
its commitment:

```text
nonce_commitment = canonical_id(
  "omega.woland.role-nonce-commitment.v1", {"nonce": nonce}
)
```

The precommitment identity includes that commitment, the eligible-seat and
eligible-role set digests, and the permutation profile, but not the nonce or a
derived seed. After the precommitment is sealed, the host reveals the nonce,
rechecks its commitment, and derives:

```text
seed = canonical_id(
  "omega.woland.role-seed.v1",
  {"precommitment_id": precommitment_id, "nonce": nonce}
)
```

Under proposed profile `omega.woland.role-permutation.v1`, sort eligible seat
and role IDs by ASCII bytes, score each seat with
`canonical_id("omega.woland.role-seat-score.v1", {"seed": seed,
"seat_id": seat_id})`, sort seats by `(score, seat_id)`, and zip them with the
sorted roles. The host records the seed, revealed nonce, profile version, input
sets, and resulting assignment before responses are revealed. These steps are
proposed until implemented with golden fixtures.

Randomization reduces fixed-role bias; it does not make agents independent. A
seat may be excluded when the implemented graph requires a distinct agent from
another seat. The runtime's existing `independent_from` constraints remain
mandatory.

### 4.3 Shared-model lineage

Every model-backed turn records a `ModelLineageV1` reference containing, where
available and lawful to disclose:

- provider and model/version identifier;
- weights or deployment revision digest when available;
- tokenizer, system-profile, tool-policy, and decoding-profile digests;
- adapter implementation digest;
- parent lineage ID for derived or fine-tuned deployments;
- a boolean `shared_base_model` relationship to every other debate seat.

Two roles using the same model family, deployment, prompt scaffold, retrieval
store, or training lineage are correlated evaluators. The record must say so;
the protocol must not call their agreement independent confirmation.

## 5. Frozen independent judge

The proposed `FrozenJudgeSpecV1` is committed before candidate responses. It
binds the claim scope, rubric, evaluator epoch, allowed evidence, verifier
implementations, refusal rules, model lineage, and output schema.

Operational independence means that the judge:

- is not assigned a producer or critic seat for the same candidate;
- cannot edit claims, evidence, tests, or candidate artifacts;
- sees role-neutral public DAG records rather than persona labels;
- evaluates every surviving candidate against the same frozen rubric and
  budgets;
- emits a bounded `JUDGE_FINDING`, not an authoritative verdict or receipt.

If the judge shares a base model or retrieval lineage with a participant, the
lineage is disclosed and statistical independence is not claimed. Exact test,
proof, or domain-verifier results outrank model judgment. A human review gate
remains external to this specification.

## 6. Adaptive-stability distance plateau and solver routing

To avoid collision with the library's **Agent Score Difference** evaluation
statistic, this document names its proposed embedding metric
`AdaptiveStabilityDistance` and abbreviates it `ASD_stability`, never bare
`ASD`. For precommitted embedding function `E`, normalization `N`, and the two
public claim projections at round `t`, define

```text
d_t = ||N(E(claim_t_positive)) - N(E(claim_t_negative))||_2
plateau(t, epsilon, patience) =
  max(|d_i - d_(i-1)| for i=t-patience+1..t) <= epsilon
```

This embedding-distance trajectory is **heuristic telemetry**. A plateau may
suggest that the current framing is no longer productive, but it does not
prove a cycle, obstruction, false claim, or need for a mathematical lift.

The proposed `ASD_stability` rule must precommit its embedding model,
normalization, projection text, Euclidean-distance implementation, window,
tolerance, patience, missing-value policy, and maximum rounds. A trigger may
only propose `REFRAME` or `HOLD`.

In this integration, a so-called gauge break is a **reframe**:

1. retain the stalled claim and all objections;
2. append a child claim with a new representation or solver route;
3. record the information-preservation and loss assertions;
4. re-run the frozen verifier obligations on the child claim.

It is not a carrier change. The term `carrier change` is reserved for an
implemented typed transport with source and target carriers, a loss ledger,
and target-carrier verification. The current Woland host does not gain such a
transport from an embedding plateau.

Solver routing is likewise proposal-only. Routes may include deterministic
tests, a proof assistant, an SMT solver, a static analyzer, or bounded search,
but each route must name its adapter digest, input digest, resource ceiling,
and replay command. Tool success establishes only the named check on the named
artifact.

## 7. Replay contract

The proposed replay manifest binds:

- claim-DAG root and every append-only record digest;
- canonicalization profile, record-kind domain-tag table, and schema versions;
- precommitment, role permutation, scene graph, profile, and evaluator epoch;
- model-lineage and decoding-profile records;
- exact public prompts and public machine replies;
- tool inputs, outputs, implementation versions, and exit statuses;
- frozen judge input and finding;
- all four canonical public-projection digests.

Replay levels must remain distinct:

1. **Byte replay:** reparses and reproduces a stored canonical record.
2. **Verifier replay:** reruns a named deterministic check on bound inputs.
3. **Model rerun:** samples a model again and is not expected to reproduce the
   original response unless a provider explicitly guarantees it.

The implemented `verify_rendered_woland_seal()` supports a narrow byte-replay
surface for its typed packet and two rendered streams. It does not yet verify
the proposed debate manifest or the semantic truth of its payload.

## 8. Proposed four-projection binding and auxiliary stores

The implemented persistence use case writes the four named files and refuses
to overwrite an existing run folder. It does not compute cross-file digests,
and current `SwarmRunReceiptV1` has no projection-hash fields. The following is
a **proposed enhanced projection contract**:

| Public file | Debate projection |
| :--- | :--- |
| `receipt.json` | Proposed host-computed run identity, boundary digests, authority ceiling, and hashes of all four public projections. |
| `novella.md` | Human-readable, role-neutral-capable rendering of public claims, objections, evidence, and dispositions. |
| `dda_actions.jsonl` | Ordered machine-readable claim/scene operations and retained transitions. |
| `summary.json` | Scoped outcome, open obligations, replay status, limitations, and nonclaims. |

The four files are projections, not four independent sources of truth. Their
cross-file consistency does not establish semantic validity.

Proposed auxiliary stores may retain full public machine records without
creating additional canonical public projections:

```text
aux/<stable_run_id>/claim_dag.jsonl
aux/<stable_run_id>/precommitments.jsonl
aux/<stable_run_id>/role_assignments.jsonl
aux/<stable_run_id>/judge_findings.jsonl
aux/<stable_run_id>/model_lineage.jsonl
aux/<stable_run_id>/replay_manifest.json
```

Each auxiliary store is append-only or content-addressed. Under the proposed
enhanced schema, `receipt.json` binds its digest when it contributes to a public
claim. A missing or private store is reported as unavailable; its content is
never reconstructed from prose.

## 9. Privacy and data minimization

This protocol accepts only public or synthetic technical problem material. It
must not ingest, infer, retain, render, or route:

- personal identifying or contact data;
- private biographical, employment, medical, financial, or location data;
- family or household information;
- any data about minors;
- dossiers inferred from writing style, persona choice, or debate behavior.

Fictional character names are presentation labels only. They must never be
used to model a real user or their relationships. A privacy detector finding
causes `HOLD` or `REFUSE`; redaction must not silently alter a decision-relevant
claim. The run records the omission and requests a sanitized technical input.

## 10. Proposed conformance tests

Implementation is incomplete until tests demonstrate all of the following:

1. the seven-act renderer preserves all eight scene IDs and nonlinear revisits;
2. removing personas leaves claim, evidence, judge, and disposition records
   byte-equivalent apart from presentation fields;
3. the revealed nonce matches its commitment, the same derived seed reproduces
   role assignment, and a changed committed nonce changes only permitted
   assignments;
4. shared model lineage is disclosed and never counted as independent support;
5. the frozen judge refuses rubric, budget, candidate, or evidence mutation;
6. equal semantic inputs receive equal IDs despite different observation times;
7. byte replay and verifier replay report separate statuses;
8. an `ASD_stability` plateau emits `REFRAME` or `HOLD`, never a carrier-lift
   receipt, and is never confused with Agent Score Difference;
9. privacy fixtures containing personal, family, or minor data are refused;
10. exactly four canonical public files are emitted and bind any contributing
    auxiliary-store digests.

## 11. Nonclaims

- Debate, role randomization, or agreement does not prove truth.
- A frozen model judge is not an external verifier and has no receipt authority.
- Shared-model roles are not independent witnesses.
- An embedding plateau is not a cohomology or carrier obstruction.
- A reframe does not transport validity to a new carrier.
- Replayability does not imply semantic correctness.
- Personas do not authorize execution, admission, publication, merge, or
  registry mutation.
- This specification does not authorize collection of personal, family, or
  minor data.
