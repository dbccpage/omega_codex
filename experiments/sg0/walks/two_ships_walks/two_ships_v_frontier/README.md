# Two Ships × ANA-301 Frontier Walk

Omega Engine Nano runs 50 construct, attack, and ascend triplets (33 frontier + 17 next_50) and a final synthesis. The first triplet starts with the nonlinear joint history-kernel demand. An ascent can pull forward an unused triplet. Its three scheduled IDs travel together, and the ledger records both the scheduled IDs and actual dispatch order.

The supplied [prompt](frontier_prompt.md) and [context cards](context_cards.md) are preserved as source documents. The runner uses the prompt's research protocol and itinerary, selects cards for each step, and injects [pinned Atlas excerpts](atlas_sources.json) with line ranges, hashes and evidence status. The provider and budget come from the walk configuration. The merged 50-step plan and legacy provenance are recorded in [next_50_merge_map.md](next_50_merge_map.md).

## Run the walk

From the repository root on Linux:

```sh
export PYTHONPATH=.:omega_engine:omega_engine/moscow:experiments/sg0
python -m walks.two_ships_walks.two_ships_v_frontier.run preview --steps 1
python -m walks.two_ships_walks.two_ships_v_frontier.run offline --ledger /tmp/frontier-offline.jsonl
python -m walks.two_ships_walks.two_ships_v_frontier.run openrouter --ledger /tmp/frontier-live.jsonl
python -m walks.two_ships_walks.two_ships_v_frontier.run report --ledger /tmp/frontier-live.jsonl
```

Use a persistent ledger path for a live campaign. Reuse the same path and output limit to resume. Use `--steps` for a limited batch. Ctrl-C stops the operator process. An interrupted dispatch remains in the ledger with its cost reservation, and resume advances to the next scheduled move. A transport error suspends the batch. Reusing a ledger with different frozen inputs is refused. For a fresh attempt after a
pilot, pass the pilot file to `--carry-ledger` to charge its reported spend and any unknown
charge reservations to the same $2.50 walk cap. The new ledger records the pilot hash.

The live runner resolves `OPENROUTER_API_KEY` through the Woland credential resolver. It accepts a Cloud HTTP secret for `openrouter.ai`, the environment variable, or a local credential file. Use `--env-file` for an explicit path. The default checks the checkout's `.ENV` and lets the resolver discover `.env`.

## Routing and cost

Routing uses the one-based scheduled ID. The first matching rule in this order wins.

| Divisor | Model |
| --- | --- |
| 3 | `tencent/hy4.1-flash` |
| 5 | `tencent/hy4` |
| 7 | `qwen/qwen4-35b-a3b` |
| 8 | `upstage/solar-mini-4-5` |
| Otherwise | `deepseek/deepseek-v4.1-flash-1214` |

Nano requests the largest completion that fits an advertised compatible endpoint's context and output limit, the per-call cap and the remaining walk cap. It budgets the input at one token per UTF-8 byte plus framing allowance and reserves the full quoted cost before POST. The ceilings are $0.10 per call and $1.00 for the walk. Default model: `deepseek/deepseek-v4.1-flash-1214`, fallback model: `tencent/hy4.1-flash`, default free model: `nvidia/nemotron-3.5-super-vl:free`. Default output token max uses each model's reported maximum (`sys.maxsize` capped to the advertised endpoint limit and remaining budget). OpenRouter receives the price ceilings and the completion limit with fallbacks disabled. The live campaign enables high reasoning within the allocated completion limit. Set `--max-output-tokens` only when you want a lower ceiling. Nano reconciles reported charges and usage against each reservation. Unknown charges keep their reservation. The cost bound depends on provider compliance with routing, token limits and billing, and on the conservative input allowance. OpenRouter's per-request price filter is a unit-price filter.

## Evidence

Nano exports the exact prompt, provider envelope, response, parsed record, verification and usage after settlement. The hash-linked ledger is the source of truth. Fixed-path exports can be regenerated with the report command. Model evidence labels and host checks are retained with their own scope. Generated code is recorded as model output.

Reviews at each triplet summarize evidence labels, proposed obligation discharges, representation changes, candidate countermodels, method carryover and spend. Every ninth dispatch requests a review of blocked frontiers. The 30, 60, 90, 120 and 151 dispatch checkpoints identify the historical comparison and available evidence. The final synthesis is exported with receipt scope and open frontier debts. The offline fixture exercises scheduling and replay at zero provider cost.
