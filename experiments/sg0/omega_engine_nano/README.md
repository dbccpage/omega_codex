# Omega Engine Nano

Nano is a small Woland research harness for probing the Omega Engine with low cost models. The Symbol Game supplies the wire, protected readouts, finite countermodels and replay. Antibody passes can supply a trigger and control for protected readout loss. Operad passes can supply two typed rewrites with a shared middle so the host checks each rewrite and their composite. Woland cross-examines the resulting claims.

The model proposes a claim and may attach a structured finite check. The host checks the payload, records its scope, and keeps the prose as a proposal. The research ledger records the role, basin, full request, result, cost, and the previous receipt. The same ledger drives offline replay and counts every dispatched call, including timeouts and malformed replies. The host refuses a fourth consecutive dispatch in the same basin.

## Run the campaign

From `experiments/sg0` on Linux with Python 3.10 or newer:

    python -m omega_engine_nano.code.cli preview --steps 20
    python -m omega_engine_nano.code.cli offline --steps 20 --ledger /tmp/two-rules-offline.jsonl
    python -m omega_engine_nano.code.cli replay --ledger /tmp/two-rules-offline.jsonl

Use a fresh ledger for each independent run. Preview shows the requests without prior findings. Offline mode exercises the whole schedule using a known fixture and zero cost. Use replay for the parsed replies and finite check results. For human-readable expedition evidence, export a settled ledger without calling the provider:

    python -m omega_engine_nano.code.export_walk the_two_rules/live-ledger.jsonl /tmp/two-rules-expedition-replay

The committed [Expedition I](../the_two_rules/expedition_i/) uses the same five-file round layout as the Regge Walk. The plan and source notes describe how to interpret a real run. [The Two Rules plan](../the_two_rules/plan.md) · [Run results](../the_two_rules/results.md) · [Source consolidation](MIGRATION.md)

## Native relay contract

The `openrouter` command calls OpenRouter directly with `OPENROUTER_API_KEY`. The `relay` command remains available for a configured native relay. Both routes record the requested and effective models, available usage, response, finite check and receipt chain.

    python -m omega_engine_nano.code.cli openrouter \
      --model deepseek/deepseek-v4.1-flash-1214 \
      --steps 20 --max-usd 0.10 --max-call-usd 0.005 \
      --ledger /tmp/two-rules-new-run.jsonl

For a new OpenRouter run with both spend limits, Nano starts with the largest completion any compatible endpoint advertises and can fit within its context, the per-call cap and the remaining walk cap. It uses the highest published token rates for that endpoint and reserves the full calculated cost before dispatch. Set `--max-output-tokens` to request a smaller ceiling. Nano sends the selected endpoint and its rate ceilings, disables fallback, reconciles reported usage, and retains the reservation when billing is unknown. If no positive output allocation fits, Nano stops before dispatch. Existing ledgers resume with their original run mode.

## Historical experiments

The baseline Python has a consolidated, package-relative home under `code/imported` and `code/tests/imported`. The source experiment's original entry points, generation files and fixtures remain at their recorded paths. Nano shares the sg0 finite checker. The historical DDC and isolated Lean checks are available through the historical runner and its existing dependencies.

    python -m omega_engine_nano.code.imported.run --dry-run --finite-only --resume
    python -m unittest omega_engine_nano.code.tests.imported.test_offline

Future runs write five evidence files per call under `<ledger stem>_expedition/TR-NNN/` immediately after settlement, plus a summary. Successful OpenRouter responses retain the complete provider envelope and measured latency in the hash-linked ledger and `raw.json`; missing metadata remains null. Re-export historical ledgers with `python -m omega_engine_nano.code.export_walk LEDGER OUTPUT`. Repetition warnings compare claim wording as a heuristic and ask for a different objection; they cannot prove mathematical equivalence or guarantee a new idea. OpenRouter billing depends on the endpoint honoring its limits and the input fitting Nano’s conservative token allowance.
