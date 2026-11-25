# `WF_ZJHC_CLASSICAL_COMPUTATION` — PFP Classical Computation Workflow

**AuthorityEffect:** `None`  
**Base Location:** [README.md](README.md) (`experiments/z_jhc/pfp_classical_computation/`)  
**Definitive Output:** [what_is_a_classical_computation.md](../what_is_a_classical_computation.md)

## Architecture Map

- [lean4/ClassicalComputationDefinitive.lean](lean4/ClassicalComputationDefinitive.lean): Standalone Lean 4.33.0 (`import Init` only) formalization covering `T1`–`T4`, `ZeroSumFree ↔ FaithfulSupportHom`, and Grade 5 Ranks `19, 20, 22, 24, 25, 27`.
- `pfp_cc/` ([canonical.py](pfp_cc/canonical.py), [oracles.py](pfp_cc/oracles.py), [operad_runner.py](pfp_cc/operad_runner.py), [immune.py](pfp_cc/immune.py), [prompt_family.py](pfp_cc/prompt_family.py), [providers.py](pfp_cc/providers.py), [workflow.py](pfp_cc/workflow.py)): Sovereign Python oracle, Thymus negative selection, `WF55` hash-chained failure ledger, `WF56` coloured operad evaluator, OpenAI Vector Store integration (`vs_6b06e5c94f448191bf41f8880f83ebbf`), and byte-hashed offline replay.
- `yaml/`: Stage/mode workflow contract ([workflow_classical_computation.yaml](yaml/workflow_classical_computation.yaml)), `10`-operation typed catalogue ([operad_catalog.yaml](yaml/operad_catalog.yaml)), prompt templates (`G0`–`G2`), and answer-free calibration/heldout/refusal/frontier/vector-store task packets.
- `evidence/` & gitignored `runs/`: Immutable wave receipts (`wave1`–`wave4`, `thymus`, `operad_catalog`, `lean_axiom_audit`, `seam2`, `budget_ledger.json`) and raw local replay bundles.

## Offline Verification Commands (Zero Network Required)

```powershell
# 1. Recompile standalone Lean 4.33.0 kernel
lean experiments/z_jhc/pfp_classical_computation/lean4/ClassicalComputationDefinitive.lean

# 2. Verify two-level packet stages, rewrite spans, and schema fences
py -3.12 experiments/z_jhc/pfp_classical_computation/check_packet.py

# 3. Full PFP unit, mutation, tamper, phantom-citation & claim-hygiene tests
py -3.12 -m unittest discover -s experiments/z_jhc/pfp_classical_computation/tests -v

# 4. Shared planar operad library tests
py -3.12 -m unittest discover -s experiments/pfp/operads/code/tests -v

# 5. Offline byte-hashed replay of all locally captured live runs (requires local `runs/`)
py -3.12 -m experiments.z_jhc.pfp_classical_computation.pfp_cc.workflow --replay-all
```

## Live Campaign Replay (Requires `.env` API Keys; Budget-Gated)

```powershell
# Preflight + static gates + Waves 1-4 sequentially (stopped if cumulative spend hits cap_microusd)
py -3.12 experiments/z_jhc/pfp_classical_computation/run_campaign.py --all
```
