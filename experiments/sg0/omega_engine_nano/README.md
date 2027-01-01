# Omega Engine Nano

Nano is a small Woland research harness for probing the Omega Engine with low cost models. The Symbol Game supplies the wire, protected readouts, finite countermodels and replay. Antibody passes can supply a trigger and control for protected readout loss. Operad passes can supply two typed rewrites with a shared middle so the host checks each rewrite and their composite. Woland cross-examines the resulting claims.

The model proposes a claim and may attach a structured finite check. The host checks the payload, records its scope, and keeps the prose as a proposal. The research ledger records the role, basin, full request, result, cost, and the previous receipt. The same ledger drives offline replay and counts every dispatched call, including timeouts and malformed replies. The host refuses a fourth consecutive dispatch in the same basin.

## Run the campaign

From `experiments/sg0` on Linux with Python 3.10 or newer:

    python -m omega_engine_nano.code.cli preview --steps 20
    python -m omega_engine_nano.code.cli offline --steps 20 --ledger /tmp/two-rules-offline.jsonl
    python -m omega_engine_nano.code.cli replay --ledger /tmp/two-rules-offline.jsonl

Use a fresh ledger for each independent run. Preview shows the requests without prior findings. Offline mode exercises the whole schedule using a known fixture and zero cost. Use replay for the parsed replies and finite check results. The plan and source notes describe how to interpret a real run. [The Two Rules plan](../the_two_rules/plan.md) · [Run results](../the_two_rules/results.md) · [Source consolidation](MIGRATION.md)

## Native relay contract

The `openrouter` command calls OpenRouter directly with `OPENROUTER_API_KEY`. The `relay` command remains available for an operator configured native relay. Both routes record the effective model, usage, response, finite check, and receipt chain.

    python -m omega_engine_nano.code.cli openrouter \
      --model deepseek/deepseek-v4.1-flash-1214 --max-output-tokens 393216 \
      --steps 20 --ledger ../the_two_rules/live-ledger.jsonl

OpenRouter advertised a 1,048,576 token context and 393,216 max completion tokens for the selected model when checked. Nano requested the full completion limit. Leave both USD cap flags unset to run without an application level spending cap.

## Historical experiments

The baseline Python has a consolidated, package-relative home under `code/imported` and `code/tests/imported`. The source experiment's original entry points, generation files and fixtures remain at their recorded paths. Nano shares the sg0 finite checker. The historical DDC and isolated Lean checks are available through the historical runner and its existing dependencies.

    python -m omega_engine_nano.code.imported.run --dry-run --finite-only --resume
    python -m unittest omega_engine_nano.code.tests.imported.test_offline
