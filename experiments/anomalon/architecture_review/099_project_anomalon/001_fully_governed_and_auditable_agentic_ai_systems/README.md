# GENESIS-007: Fully Governed and Auditable Agentic AI Systems: Bounding LLM Proposal Engines via Discrete Deformation Traces and Fail-Closed Verification Gates

**AuthorityEffect:** None
**Version:** v2.2.0 (2026-11-20)

Paper: [`fully_governed_and_auditable_agentic_ai_systems.md`](fully_governed_and_auditable_agentic_ai_systems.md). Ledger: [`fully_governed_and_auditable_agentic_ai_systems_claim_ledger.md`](fully_governed_and_auditable_agentic_ai_systems_claim_ledger.md). Change log: [`fully_governed_and_auditable_agentic_ai_systems_change_log.md`](fully_governed_and_auditable_agentic_ai_systems_change_log.md).

## What this package will not do

It does not certify any claim by being green. Tests and Lean builds certify bytes and receipts. The typing register in Appendix A of the paper governs every passage it names, and the refusal box in section 0 fences the scope.

## Epistemic stratification

| Tier | GAP-007 | GAP-008 | GAP-009 |
|---|---|---|---|
| Constructive (finite; Lean-proved or exact-computed) | Lemma 3.1, N-node replay, parity counterexample (exact Python); gluing trichotomy, sample identity, carrier collision, master soundness (Lean, 24 decls) | Theorem 3.2 algebra under H_dec; worked certificates (exact Fraction checks); β₁ line of Theorem 9; path-diagram triangle step | PO-001 Theorem 3.5 (Lean `_03`); ρ scale invariance and scalar diamond (exact) |
| Conditional (declared hypotheses / priced imports) | Theorem 2.1 constants; EPK factorization G1–G3; concentration bounds (external theorems); Lemma O1 import | LP strong duality D_dual1–3; FOC-038 T4/T7 at Adm = C⁰; H_path1–6 bound; No-Descent under H_ND at Adm = C⁰; Thm 3.1 and functoriality imports | density-lift section; Ξ six choices; F_lin isometry (Schatten-1 import); Theorems 3.2/3.4 over typed Banach fibers (prose; their additive skeleton on one carrier type is Lean-built since 2026-09-23, `_02`) |
| Obstruction frontier / open | green ≠ safe (parity; red/green asymmetry); DetectorAdequacy OPEN; PO034-06 conjecture | ClosedSurvivor/ActiveClosureFailure split needs R2; non-destruction [OBSTRUCTION]; green path verdict under a collapsing gauge; CERT-OBL-15/16 | chain composition admitted, not derived; no H² promotion; lossy collision; Λ^rep conjecture deferred; PO-010 withdrawn theorems |

Root W does not appear in any transplanted mathematics. It is named only in the notation sections, as
the protected symbol `W = (X, D, a, b, w)`. The packet-local `PrimitiveDifference` (`PD_pkt`) is a
quotient apparatus, not Root W. The receipts `𝐫_e(p)` are residuals of a nonlinear retraction on
distributions; no `Q¹` is formed from them.

---

## Consolidated sources

| Source | Last self-contained package (git custody) |
|---|---|
| PO-002 | `coda_atlas/F004_papers/002_projection_obstruction/002_projection_residuals_ai_governance/` at commit `4435cbc0` |
| PO-034 | `coda_atlas/F004_papers/002_projection_obstruction/034_compositional_assurance_ai_agents/` at commit `4435cbc0` |
| FOC-034 | `coda_atlas/F004_papers/001_finite_obstruction_calculus/034_verifiable_ai_via_the_l1_coboundary_norm/` at commit `4435cbc0` |

## Dependencies inside the atlas

- GAP-006 `alpha_engine`, loaded by file path from `../000_the_alpha_engine_replayable_harness/alpha_engine` (`code/governed_alpha/_alpha.py`). The GAP-006 root is never put on `sys.path`: its `code/` package would shadow the standard-library `code` module.
- The existing exact DDC implementations in the [retained source archive](../../../../omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/docs/source_archive/discrete_deformation_calculus_package/code/ddc/). `code/dda_solver_tool.py` loads its two stdlib-only leaves by explicit path without copying them, adding their directory to `sys.path`, or writing bytecode into the archive. This is source-checkout research support, not an installed PFP solver package.

## Running the checks

```bash
python -m pytest -n 8 code/tests
py -3.12 -m pytest -n 8 code/tests
python -m pytest -n 8 code/tests/adversarial   # the 200-test adversarial suite (docs/adversarial_review/)
```

```bash
cd lean4 && lake build
```

## Current bounded research runner

The two existing CLI experiments now share the ordinary PFP/accounted gateway.
Run these from this package directory, with a different fresh output directory
for each invocation:

```powershell
python code/run_openrouter_stress.py --mode mock --output-dir new-stress-run
python code/run_solver_coupling_benchmark.py --mode mock --output-dir new-coupling-run
```

Mock mode selects only the original fixtures, even if credentials exist in the
environment. It reports `HOST_FIXTURE_SELF_CONSISTENCY`. It is not a live-model
measurement. The original nine scenarios, four graphs, prompts, judges and
solver witness checks are retained. In particular, G4 still reports its tree
defects as unprojected; this migration does not implement the missing R-after-E
composition or make the benchmark arms equivalent in task information.

For live use, set `OPENROUTER_MODEL` to your chosen model ID and explicitly select
call and financial bounds. Both arms use the same continuing allowance:

```powershell
python code/run_solver_coupling_benchmark.py --mode live --model "$env:OPENROUTER_MODEL" --max-provider-calls 8 --max-estimated-cost-microusd 4000 --output-dir new-live-coupling
```

The stress CLI accepts the same options; its complete scenario set uses nine
turns. `--env-file` selects an explicit credential file. The existing estimated
policy is weaker than a provider-enforced cap; `--max-cost-microusd` selects the
existing hard policy only where maximum liability is supported. Timeout stays
30 seconds, temperature 0.2 and the output bound 512 tokens. A token override is
explicit and recorded. No constrained decoding or provider compliance is implied.

Python callers keep their async APIs and positional arguments, adding
`gateway=` and, when needed, `max_output_tokens=`. An explicit empty `api_key`
continues to mean offline. A supplied gateway with `api_key=None` selects the
accounted route; a key alone cannot send. Reuse that gateway rather than starting
a new allowance per graph or arm. The old async queue is still sequential; no
runtime concurrency was added.

The inner proposal must be a string in the bound PFP answer. Its exact text
reaches the original strict parser: declaration key order is executable input,
and converting the proposal through a normalized JSON object can change the
verdict. The outer PFP envelope is a changed transport condition, not a replay
of earlier bare-JSON observations. Original task prompts remain intact inside
that envelope, and offline answers never enter the live request.

New reports retain actual PFP exchanges and original proposal text. Malformed
envelopes and provider failures are operational outcomes, excluded from proposal
admission/refusal rates. An unsettled cost or ambiguous send stops remaining
work without silently trying the other arm. Evaluated denominators and skipped
arms remain explicit; a rate with no evaluated proposals is unavailable in the
CLI report. Original mathematical/perimeter failures retain their own verdicts.

Reports and the existing provider ledger go only to the new output directory.
The historical `docs/stress_test_metrics.json` and
`docs/solver_coupling_metrics.json`, source archive and original judges are
unchanged. New successful fixture checks do not reissue their historical claims
or establish general safety, mathematical completeness or model advantage.
