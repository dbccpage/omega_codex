# `WF_ZJHC_CLASSICAL_COMPUTATION` — Classical Boundary Semantics & PFP Workflow

**AuthorityEffect:** `None`  
**Base Location:** [README.md](README.md) (`experiments/z_jhc/pfp_classical_computation/`)  
**Synthesis Output:** [what_is_a_classical_computation.md](../../computation/from_u0_to_computation/sources/what_is_a_classical_computation.md)

## Document Roles in `experiments/z_jhc`

| Role | Artifacts | Scope & Certification Status |
|---|---|---|
| **Philosophical Hypothesis Drafts** | [what_is_computation.md](what_is_computation.md), [what_is_classical_computation.md](what_is_classical_computation.md) | Uncertified companion prose drafts for human review; `what_is_computation.md` withdraws an earlier four-slot framing that read like a prerequisite rather than assessment terms. |
| **Operational PFP Specification** | [workflow_classical_computation.yaml](yaml/workflow_classical_computation.yaml), [operad_catalog.yaml](yaml/operad_catalog.yaml), [packet.yaml](packet.yaml), `stages/`, `yaml/packets/` | `11`-stage rewrite packet (`../../computation/code/check_packet.py`), Thymus screening rules (`WF55`), and `10`-operation typed catalogue (`WF56`). |
| **Formal Kernel (`Lean 4.33.0`)** | [lean4/ClassicalComputationDefinitive.lean](lean4/ClassicalComputationDefinitive.lean), [lean4/WitnessedInternalTransition.lean](lean4/WitnessedInternalTransition.lean), [lean4/WitnessedTransitionSupportBridge.lean](lean4/WitnessedTransitionSupportBridge.lean) | Standalone (`import Init` only) `54`-theorem core (`10` zero-axiom `[]`, `0 Classical.choice`, `0 sorryAx`) plus the `U0` equal-to-different internal-transition module and downstream support bridge, plus the [canonical C2 bridge](lean4/CanonicalU0Bridge.lean) ([witnessed_internal_transition.md](../witnessed_internal_transition.md)). Checked directly via `lean`; not compiled by CircleCI's `lean` job (which builds only the three core workspace modules). |
| **Host Pipeline & Committed Evidence** | [`pfp_cc/`](../../computation/code/pfp_cc/), [evidence/](evidence/), [evidence/replay_fixtures/](evidence/replay_fixtures/) | Unified dispatch/replay pipeline (`evaluate_raw_reply`), host-owned Lean type wrapper (`HostVerifyWrapper`) with isolated compiler env, construct-or-countermodel verifier with residual deduplication (`transition_verifier.py` / `WITNESSED_INTERNAL_TRANSITION_U0_V1`), wave `1–4` receipts (`$3.870596` priced OpenAI/Sakana subtotal; NVIDIA/Groq/Cerebras token costs unreported by providers), and `4` committed self-contained offline replay fixtures (`fx_cal01_valid`, `fx_lean_sorry_rejected`, `fx_lean_prob_accepted`, `fx_wit_fugu_construction`). |

## Architecture Map

- [lean4/ClassicalComputationDefinitive.lean](lean4/ClassicalComputationDefinitive.lean): Constructive Lean 4.33.0 (`import Init` only) formalization covering `OperationalCarrierLicense`, `fin_pigeonhole_repeat`, `fsGen_product_scan_complete`, `CommAddMonoid` finite pushforward and functorial regrouping, `nonAssoc3_zero_comm_zsf_but_not_assoc`, `z_vs_natPair_readout_shift`, and Grade 5 Ranks `19, 20, 22, 24, 25, 27`.
- [lean4/WitnessedInternalTransition.lean](lean4/WitnessedInternalTransition.lean) & [lean4/WitnessedTransitionSupportBridge.lean](lean4/WitnessedTransitionSupportBridge.lean): Constructive Lean 4.33.0 (`import Init` only) formalization of reconstructed `U0` / `UnorderedOccurrence` obstructions (with carrier and occurrence round trips proved in [CanonicalU0Bridge.lean](lean4/CanonicalU0Bridge.lean)), the `fugu.md` `UnorderedPair` equal-to-different transition, swap-invariant `RelState` readout (`[DecidableEq H]`), checked before/after witnesses, explicit `WitnessedTransitionTerms` inventory, and downstream composition with `pushforward_comm_monoid_support_iff_zero_sum_free`.
- `pfp_cc/` ([canonical.py](../../computation/code/pfp_cc/canonical.py), [oracles.py](../../computation/code/pfp_cc/oracles.py), [transition_verifier.py](../../computation/code/pfp_cc/transition_verifier.py), [operad_runner.py](../../computation/code/pfp_cc/operad_runner.py), [immune.py](../../computation/code/pfp_cc/immune.py), [prompt_family.py](../../computation/code/pfp_cc/prompt_family.py), [providers.py](../../computation/code/pfp_cc/providers.py), [workflow.py](../../computation/code/pfp_cc/workflow.py)): Zero-float JSON Schema validator, exact cancellation checkers, full document citation verification, isolated Lean wrapper compiler, construct/countermodel/residual-deduplication verifier, `WF55` hash-chained failure ledger, dynamically bound `WF56` `10`-operation evaluator, and fail-closed `ReplayManifestV1` / `revalidate_run_directory`.
- `evidence/replay_fixtures/`: `4` sanitized self-contained offline replay bundles (captured via `execute_single_dispatch`) without gitignored local `runs/`. Their original verifier digests remain frozen; use explicit revalidation with the current verifier.

## Offline Verification Commands (Zero Network Required)

```powershell
# 1. Compile standalone Lean 4.33.0 kernel (54 theorems, 0 Classical.choice, 0 sorryAx)
lean experiments/z_jhc/pfp_classical_computation/lean4/ClassicalComputationDefinitive.lean

# 2. Verify two-level packet stages, rewrite spans, and schema fences.
# ../../computation/code/check_packet.py still takes the script parent as its packet root. That parent is now
# experiments/computation/code, so this command does not see the yaml packet tree.
py -3.12 experiments/computation/code/check_packet.py

# 3. Revalidate immutable fixtures under the current verifier; preserve original verdicts
$env:PYTHONPATH = "experiments/computation/code"
py -3.12 -m pfp_cc.workflow --revalidate-fixtures
# --replay-fixtures requires the original exact verifier and refuses version drift

# 4. Full PFP unit, Lean wrapper isolation, cancellation, schema, operad, budget, & claim-hygiene tests
py -3.12 -m unittest discover -s experiments/computation/code/tests -p "test_pfp*.py" -v
py -3.12 -m unittest discover -s experiments/computation/code/tests -p "test_pr587*.py" -v

# Focused Lean transport and axiom check (also included in command 4)
py -3.12 -m unittest discover -s experiments/computation/code/tests -p "test_pfp*.py" -k witnessed_internal_transition_lean_and_bridge -v

# 5. Shared planar operad library tests
py -3.12 -m unittest discover -s experiments/pfp/operads/code/tests -v

# 6. Optional: offline replay of locally captured runs (discovers runs/ and runs/campaigns/<id>/runs/; fails if empty)
$env:PYTHONPATH = "experiments/computation/code"
py -3.12 -m pfp_cc.workflow --replay-all
py -3.12 -m pfp_cc.workflow --replay-all --campaign-id live_run_01
```

## Isolated Live Campaign Runner (Requires `.env` API Keys)

```powershell
# Writes runtime ledger and runs into runs/campaigns/<campaign-id>/ (historical evidence/ stays immutable)
py -3.12 experiments/computation/code/run_campaign.py --campaign-id live_run_01 --all
```
