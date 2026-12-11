# Run the signed live Woland circuit

Native live turns now use the minimal PFP task/reply contract owned by
`omega_symbol_game_runtime::pfp_task_turn`, consumed by the existing seven-act
Woland circuit. Every model-backed role receives a task, attempt and exact input
binding; the returned string contains its original candidate/critique and machine
block. A valid envelope is `UNVERIFIED`. The independent finite checker and
signed instruction admission still decide their own gates.

The same call ledger reserves an estimated quote before each send and settles
with actual reported cost. Missing cost, ambiguous HTTP/transport outcome or an
unsettled earlier reservation stops further sends; none is represented as a free
call. Bout and tier spend are recovered from the ledger on restart. A quote is
not a provider-enforced maximum liability. Historical fixture parsing and frozen
vectors retain their original profile and bytes.

Use a freshly built and reviewed `omega_symbol_game` binary. An older binary
cannot establish that the PFP boundary ran. The simpler current-IDE/OpenRouter
[shared teamwork commands](../../omega_engine_pfp/documentation/pfp_task_turn.md#shared-woland-use)
remain available without a signed native deployment.

The generic Woland CLI uses the existing seven-act native runtime, OpenRouter
seat gateway, typed OEWAS instruction compiler, external OpenSSH signer trust,
and shared native anti-skill gate. Provider roles execute sequentially. The
fixture command remains available without provider credentials. These commands
do not grant external admission or mathematical authority.

## Sign and run a fresh task from an existing operator configuration

`run-live` reuses the operator paths, routing, model, roles, finite case, round
limit and compute budget from an existing `live_config.json`. It creates a new
request and manifest and signs them using the explicit existing external key.
It never reuses the old signature or admission record. Supply a fresh task key,
objective, paid cap and independently reviewed native binary SHA256 each time.
The binary must already exist; the command does not build it or infer its pin.

From the repository root and its configured Python environment, use your existing operator template and the reviewed current native build. Paths and pins below are explicit placeholders; choose a fresh task key:

```powershell
python -m omega_engine_woland.entrypoints.cli run-live `
  --template "C:/operator/existing/live_config.json" `
  --objective "Produce and check an exact certificate for the supplied finite C011 case" `
  --task-key "woland_python_fresh_task" `
  --max-cost-microusd 500000 --max-output-tokens 8192 `
  --native-host-sha256 "<reviewed current native SHA256>" `
  --signing-key "C:/operator/keys/existing_signing_key" `
  --reviewer "operator@example.org" `
  --scene-plan "omega_engine_woland/config/scene_plan_example.json"
```

Replace the pin with the reviewed build hash and choose a new task key for later
runs. The template names the existing provider environment file; no credentials
are copied into the deployment. The explicit allowance above is $0.50. Routing,
per-tier and daily limits still apply. `--max-output-tokens` overrides the template;
`--max-rounds` and `--compute-budget` optionally override the inherited limits
within the specialization profile.
`--scene-plan` replaces the old task's compiled scene bindings with raw catalog
references, which are compiled and bound into the new signed task.

The corresponding skill command passes the same arguments to the same Python
entrypoint:

```text
/woland run-live --template "C:/operator/existing/live_config.json" --objective "Produce and check an exact certificate for the supplied finite C011 case" --task-key "woland_skill_fresh_task" --max-cost-microusd 500000 --max-output-tokens 8192 --native-host-sha256 "<reviewed current native SHA256>" --signing-key "C:/operator/keys/existing_signing_key" --reviewer "operator@example.org" --scene-plan "omega_engine_woland/config/scene_plan_example.json"
```

`/woland run-live <arguments>` executes
`python -m omega_engine_woland.entrypoints.cli run-live <the same arguments>`.
It must not substitute a narrated result or fixture run. Add `--prepare-only` to
sign without dispatch; the command prints the exact `run-bout --live` command for
that fresh configuration. The deployment directory is derived safely from the
task key under the template's deployment parent, or explicit `--deployment-root`.
Existing deployments are refused. `--repo-root` and `--native-host` can explicitly
override their template paths. Execution delegates to `run-bout --live --no-digest`
so the run bundle remains available for inspection.

## Prepare an unsigned deployment

Use a freshly built native host and its independently obtained expected SHA256.
Execution requires an operator-held external `allowed_signers` file and signing
key. An unsigned draft may name the intended external trust path before that
file exists. Preparation never creates trust files, generates keys or adds signers. Run from the
repository's configured Python environment:

```powershell
python -m omega_engine_woland.entrypoints.cli prepare-live `
  --repo-root "C:/path/to/the_symbol_game" `
  --objective "Produce and check an exact certificate for the supplied finite C011 case" `
  --task-key "woland_c011_operator_run_001" `
  --native-host "C:/path/to/omega_symbol_game.exe" `
  --native-host-sha256 "<expected 64 lowercase hexadecimal characters>" `
  --routing-config "C:/path/to/the_symbol_game/omega_engine_woland/config/seat_routing_v1.yaml" `
  --env-file "C:/operator/provider.env" `
  --max-cost-microusd 50000 --max-output-tokens 512 `
  --max-rounds 1 --compute-budget 50 `
  --roles "begemot,koroviev,margarita" `
  --case "C:/operator/c011.json" --checker c011 `
  --config-dir "C:/operator/deployments/woland_c011_operator_run_001" `
  --reviewer "operator@example.org" `
  --allowed-signers "C:/operator/trust/allowed_signers"
```

Replace all paths, identity and hash placeholders with actual operator values.
`--config-dir` must not exist. The command writes `request.json`,
`instruction_manifest.json` and `live_config.json`; no provider request is sent.
The manifest contains an unsigned `APPROVE` draft for review. Its contents have
no effect until verified against the operator's existing external trust root.
Review the exact objective, sources, plan, output path, role selection, finite
case and paid allowance before signing.

The example allowance is **50,000 micro-USD ($0.05)**. A positive explicit cap is
required; routing and per-tier limits still apply. Admission can refuse a call
whose estimated reservation cannot fit the remaining allowance. It does not promise
that this amount is sufficient to complete the example. `--model`, when supplied,
must name a model with declared prices in the selected routing file.

The default runtime roles are `begemot,koroviev,margarita`; explicit selection
must retain those three. Native routing validates additional role names. The
fixed checker, Hella and Woland authorization stages remain in the circuit.
These runtime names are separate from the scene CLI's speaker inventory.

`--output-dir` defaults to `<repo>/_ic/woland`. The live native custody
boundary requires that canonical path, including when supplied explicitly.
The signed round and compute limits must narrow the selected swarm profile.

## Sign and execute

Sign the exact manifest with an existing external key whose public identity is
already permitted by the external `allowed_signers` file:

```powershell
ssh-keygen -Y sign -f "C:/operator/keys/existing_signing_key" `
  -n oewas-woland-instruction-v0.1 `
  "C:/operator/deployments/woland_c011_operator_run_001/instruction_manifest.json"
```

This creates the adjacent `instruction_manifest.json.sig`. Alternatively, add
`--signing-key "C:/operator/keys/existing_signing_key"` to `prepare-live` to sign
with that explicit existing key after preparation. `--ssh-keygen` selects the
operator's OpenSSH executable when it is absent from `PATH`.

One command then runs the sequential live circuit:

```powershell
python -m omega_engine_woland.entrypoints.cli run-bout --live `
  --live-config "C:/operator/deployments/woland_c011_operator_run_001/live_config.json" `
  --no-digest
```

The adapter pins the native executable before use. Python and the native host
independently verify the signed selection and current instruction sources. The
native host also compares its actual execution settings against the signed
request. Changing the objective, task, source bodies, routing file, role list,
model, paid cap, output limit, output path, native binary or case requires a new
deployment and signature. Do not edit a signed deployment to repurpose it.
Credentials remain in the explicitly selected operator environment file or the
existing inherited credential mechanism; do not place secrets in the request,
carrier or manifest. `--no-digest` keeps post-run digestion separate; omitting it
uses the existing digestion/archive flow. Inspect the returned status and
residuals; successful process completion alone does not imply authorization.

## Finite case and carrier declarations

`--case` uses the existing exact C011 connector; `--checker c011` and
`--checker symbol_game.c011.exact.v1` select that same checker. No other challenge
family is accepted. A small case has the existing shape:

```json
{"challenge":"c011","nodes":["a","b"],"edges":[["a","b"]],"claims":{"a->b":"1/10"}}
```

Case files are bounded to 16KiB and reject duplicate keys and floating-point
number tokens. The request binds the canonicalized case. A candidate must be an
exact certificate accepted by the existing finite checker; narrative confidence
cannot substitute for acceptance.

For operator-supplied carrier measurements and applicable intergates, add
`--carrier-context "C:/operator/carrier.json"` to `prepare-live`. The file must be
a JSON object of at most 64KiB, without duplicate keys, nonfinite values or the
reserved `live_execution` field. Existing carrier declarations are preserved
alongside the generated execution binding. For example:

```json
{"intergates":{"PRE_DISPATCH->ACT_I":[{"intergate_id":"PFP-IG-02-EPISTEMIC-SURPRISE","payload":{"epistemic_entropy_delta":0.1,"gauge_shift_applied":true},"required":true}]}}
```

Supply actual measurements; this example only shows the input structure. Native
transition edges are `PRE_DISPATCH->ACT_I`, `ACT_I->ACT_II`, `ACT_II->ACT_III`,
`ACT_III->ACT_IV`, `ACT_IV->SANDBOX`, `SANDBOX->ACT_V`, `ACT_V->CHECKER`,
`CHECKER->ACT_VI` and `ACT_VI->ACT_VII`. Each configured edge accepts at most ten
`{intergate_id,payload,required}` entries. A required diagnostic must return
`PASS`; missing measurements block it. Diagnostics do not authenticate checker
receipts or create admission. The canonical predicate definitions remain under
`omega_engine_pfp/infrastructure/yaml/gates/intergates/`.

## Scene fallback and skills at gates

The Python entrypoint and `/woland` use the same signed live implementation.
Add these options to `prepare-live` to use the checked-in
[scene plan](../config/scene_plan_example.json):

```powershell
--scene-plan "C:/path/to/the_symbol_game/omega_engine_woland/config/scene_plan_example.json" `
--roles "begemot,koroviev,margarita,polina"
```

Prepare a fresh deployment, review and sign it, then run the same
`run-bout --live --live-config ...` command. The example enters `variety_seance`
before Act I and makes a fresh Begemot call. Its Natasha gate receives a
**deliberately truncated proposed transport** of actual typed-contract bytes
while retaining the original digest. A failed gate routes to
`kitchen_of_sadovaya_50`, makes a fresh Polina call and checks the exact original
copy. These explicit structural inputs demonstrate failed transport and fallback;
they are not measured provider performance or a claim that a model fixed bytes.
Both calls consume the existing paid allowance. Their gate findings remain in
the native bundle even when the fallback passes.

The plan uses `omega.woland.scene-orchestration.v1` with:

- `entry_scenes`: actual phase-edge labels mapped to canonical narrative scene IDs.
- `stages`: declared `scene_id`, exact native `seat_ids`, `gate_id`, explicit
  `gate_payload`, typed `attachments`, and optional `fallback_scene_id`.
- `edges`: deterministic `{from_scene_id,to_scene_id,on_status}` routes for
  `PASS`, `HOLD`, `REFUSE` or `ERROR`. A non-passing outcome without a configured
  route or fallback refuses.
- `max_steps` and `max_visits_per_scene`: shared bounds across every entry;
  steps also fit the request's compute budget after the seven mandatory acts.

Use the canonical narrative scenes in `scenes.yaml`; gate IDs come separately
from the primary/empirical gate register. Each scene makes fresh native seat
calls. Scene selection and fallback never skip the mandatory acts, checker or
terminal authorization, reuse a previous success, or reset paid spend.

Raw attachments contain only `{gate_id,skill_id}`. Preparation resolves the
existing typed `woland-claim-audit` and `woland-scope-falsifier` references against
the compiled instruction plan and expands the exact plan digest, source digests
and ordered bodies **before** computing the signed request digest. Unknown refs,
wrong gates, changed bodies and conflicting pre-bound attachments refuse. The
catalog sources remain `Unadmitted` until the existing external operator
signature verifies their exact task selection. Adding arbitrary Markdown text
or a skill name alone cannot attach an instruction.

Discover the actual native witness contracts without a provider call:

```powershell
python -m omega_engine_woland.entrypoints.cli gate-schemas `
  --native-host "C:/path/to/omega_symbol_game.exe" `
  --native-host-sha256 "<expected 64 lowercase hexadecimal characters>"
```

The output names the implemented primary/empirical contracts and intergate IDs.
Supply the raw witnesses they require; missing fields do not pass. A scene plan
can also be supplied as `carrier_context.scene_orchestration` through the Python
`prepare_live_configuration` API or `--carrier-context`. Use only one CLI source
for that record. Preparation bounds scene files to 64KiB and the final signed
configuration to 128KiB. Editing any scene, edge, witness or attachment requires
a fresh deployment and signature. The local retinue scene CLI continues to
produce diagnostic dialogue separately from live provider evidence.

## Fixture and crash recovery

The fixture path remains:

```powershell
python -m omega_engine_woland.entrypoints.cli run-bout `
  --objective "Exercise the fixture circuit" --fixture --no-digest
python -m omega_engine_woland.entrypoints.cli journal-inspect --repo-root "C:/path/to/the_symbol_game"
python -m omega_engine_woland.entrypoints.cli journal-reconcile --repo-root "C:/path/to/the_symbol_game"
```

Journal inspection and reconciliation do not call providers. Reconcile only
when no other bout is writing. Unreadable journal rows cause reconciliation to
refuse; inspection retains their line numbers and hashes for repair. These
operations use the existing canonical journal and do not manufacture success for
an interrupted bout.

The canonical workload cost ceiling is 2,000,000 micro-USD ($2), matching the existing routing ceiling. It grants no paid dispatch by itself: the prepared operator-signed task must declare a positive cap at or below that ceiling. Fixture execution makes no provider calls. A zero ceiling on a narrowed specialization disables its paid path.

A supplied finite checker case is included as problem data in the native producer/critic objective. The host does not include an expected certificate or oracle answer in those prompts.

Scene plans encode measurements as exact integers or rational strings; floating-point tokens are refused. Worker findings and failed visits are retained as bounded, untrusted data in later scene, candidate and critic prompts. They cannot replace the signed instructions or native checker.
