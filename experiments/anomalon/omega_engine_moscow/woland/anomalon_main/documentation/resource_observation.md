# Bound the original checker with the existing sandbox

The optional `--resource-check-config` runs the original host-selected checker
once through `omega-sandbox-run`. The same execution supplies its ordinary
`TaskCheck`, exact output bytes and finite Ratslayer resource observation. It
does not rerun the checker to collect metrics. Unconfigured workflows retain
their existing behavior. AuthorityEffect: None.

The implemented isolation is a Windows Job Object. Unsupported POSIX isolation
refuses before launching the command; Python never substitutes an unrestricted
process. Timeout and memory enforcement reuse that existing native owner.

## Configure and run

Reuse the existing shared Cargo target directory. Build only the two executables:

```powershell
cargo build --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_sandbox --bin omega-sandbox-run
cargo build --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_symbol_game --bin omega_symbol_game
```

Make standalone copies of the selected executables; do not pin a hard-linked
Cargo cache entry. Pin `omega-sandbox-run.exe` in UTF-8 JSON before starting work:

```json
{
  "schema_version": "woland.resource-check-config.v1",
  "sandbox_binary_path": "C:/operator/omega-sandbox-run.exe",
  "sandbox_binary_sha256": "<actual lowercase SHA-256>",
  "timeout_ms": 5000,
  "memory_limit_bytes": 268435456,
  "max_output_bytes": 65536
}
```

Select a freshly built `omega_symbol_game` host advertising
`woland.host-job-resources.v1`. Keep `--check-command` last:

```powershell
python -m omega_engine_woland.entrypoints.cli teamwork start --objective "Finish the selected task" --state target/resource-teamwork.json --native-host C:/operator/omega_symbol_game.exe --resource-check-config C:/operator/resource.json --checker-id task-check-v1 --checker-source checker.py --check-command python checker.py
```

Continue the returned shared teamwork actions in the current IDE. The full
22-role plan, learning and original-task recheck are unchanged. A bare shell
does not acquire the IDE assistant or silently dispatch paid models.
The configured timeout must fit the host's existing recheck allowance, normally
60 seconds; selecting resource limits does not silently extend that allowance.

```text
/woland Finish the selected task using checker.py as the original acceptance command. Use C:/operator/omega_symbol_game.exe and C:/operator/resource.json for the existing resource check. Follow the shared backend, retain failed observations, and keep the checker execution single.
```

The same native owner is available directly in Python:

```python
from pathlib import Path
from omega_engine_pfp.infrastructure.sandbox.local_process_sandbox import LocalProcessSandbox

result = LocalProcessSandbox(Path("C:/operator/omega-sandbox-run.exe")).execute_observed(
    ["C:/operator/python.exe", "checker.py"],
    timeout_ms=5000, memory_limit_bytes=268435456, max_output_bytes=65536,
)
print(result.outcome, result.resource_observation)
```

## What the observation means

`task_pid` is the actual spawned sandbox root. A launcher, including a virtual
environment's Python redirector, can run an interpreter with another PID in the
same job. `windows_job_peak_committed_bytes` measures peak job committed memory,
not resident memory. The original RSS witness format keeps its old meaning.
The observation also retains elapsed milliseconds and lossless stdout/stderr.
Unavailable queries stay unavailable; a zero default never establishes a pass.

The host binds configuration, task, checker, candidate, arguments and artifacts
to the retained transport. Native Ratslayer evaluates a compact projection
under the existing payload bound. A timeout or exceeded limit refuses; missing
measurements hold. A newer failed observation prevents reuse of an earlier
successful one. Replay checks captured bytes without executing the command.

This resource profile is an unsigned host capture. It grants no observer
authentication, mathematical authority, RSS claim or descendant-termination
attestation. Optional existing process signing and selected-proof kernel checks
retain their own scope; they can consume the same completed execution. Cleanup
protects the configured live sandbox executable alongside existing verifier
dependencies. Preserve old state, receipts and named historical binaries; do
not restore an older executable over a fresh Cargo cache artifact.

## Observed integration on 14 October 2026

The built public hosts ran a benign original checker once: its task check exited
0 and native Ratslayer returned PASS, observing 246 ms and 8,359,936 peak job
committed bytes under a 5,000 ms / 268,435,456 byte envelope. A separate checker
with a 500 ms limit ran once and timed out at 502 ms: no successful task check
was issued and native Ratslayer returned REFUSE. Its memory query remained
unavailable. Replaying both retained captures executed zero original checkers
and made zero provider calls. These are two finite integration cases, not a
full Retinue run or a claim about arbitrary processes.
