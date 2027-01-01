# Omega Engine Nano

Nano is a small Woland research harness for probing the Omega Engine with low cost models. The Symbol Game supplies the wire, protected readouts, finite countermodels and replay. Antibody passes can supply a trigger and control for protected readout loss. Operad passes can supply two typed rewrites with a shared middle so the host checks each rewrite and their composite. Woland cross-examines the resulting claims.

The model proposes a claim and may attach a structured finite check. The host checks the payload, records its scope, and keeps the prose as a proposal. The research ledger records the role, basin, full request, result, cost, and the previous receipt. The same ledger drives offline replay and counts every dispatched call, including timeouts and malformed replies. The host refuses a fourth consecutive dispatch in the same basin.

## Run the campaign

From `experiments/sg0` on Linux with Python 3.10 or newer:

    python -m omega_engine_nano.code.cli preview --steps 20
    python -m omega_engine_nano.code.cli offline --steps 20 --ledger /tmp/two-rules-offline.jsonl
    python -m omega_engine_nano.code.cli replay --ledger /tmp/two-rules-offline.jsonl

Use a fresh ledger for each independent run. Preview shows the requests without prior findings. Offline mode exercises the whole schedule using a known fixture and zero cost. Use replay for the parsed replies and finite check results. The plan and source notes describe how to interpret a real run. [The Two Rules plan](../the_two_rules/plan.md) · [Source consolidation](MIGRATION.md)

## Native relay contract

Nano accepts an operator configured native relay executable. It receives one stdin JSON object containing the exact `model`, `system`, `prompt`, `max_output_tokens`, and `max_cost_usd` per request. Its stdout must be one JSON object with `model`, `text`, `input_tokens`, `output_tokens` and `cost_usd`. The relay must enforce the exact model and its full price and output contract before contacting the provider. Credentials belong to the relay's configuration.

    python -m omega_engine_nano.code.cli relay --relay /path/to/configured-relay \
      --model PROVIDER/MODEL --max-usd 1.00 --max-call-usd 0.05 \
      --steps 1 --ledger /tmp/two-rules-live.jsonl

A call reserves its maximum liability before dispatch. Missing cost or outcome leaves the reservation charged against Nano's budget. A reported cost overrun, model substitution, or output overrun stops the run after recording the result. The relay remains responsible for enforcing the provider's actual spending limit. The repository's pinned sg0 revision has no working live native relay.

## Historical experiments

The baseline Python has a consolidated, package-relative home under `code/imported` and `code/tests/imported`. The source experiment's original entry points, generation files and fixtures remain at their recorded paths. Nano shares the sg0 finite checker. The historical DDC and isolated Lean checks are available through the historical runner and its existing dependencies.

    python -m omega_engine_nano.code.imported.run --dry-run --finite-only --resume
    python -m unittest omega_engine_nano.code.tests.imported.test_offline
