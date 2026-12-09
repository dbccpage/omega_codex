# CI execution policy

Development checks cover the affected change. Full verification is an explicit
release action, not a prerequisite for each edit or merge.

| Lane | Trigger | Scope | Job timeout |
| --- | --- | --- | --- |
| Development | Every PR | Integrity gates and selected Python tests | 15 minutes |
| Integration | Selected by changed paths | One Linux native build, provider contracts and selected integration tests | 20 minutes |
| WDP | Affected runtime, workbench or contract tests | Focused shared-runtime contracts | 10 minutes |
| Trace and documentation | Existing path filters | Focused trace matrix and documentation integrity | 15 minutes |
| Nightly | Daily, or manual | Census CLI, census fixture tests and CI routing regressions | 15 minutes |
| Release verification | Manual, with a full commit SHA | Existing Windows battery plus Linux provider, WDP, trace and documentation contracts | 90 minutes for the Windows battery |

Timeouts are limits, not measured runtimes or cost estimates. Normal documentation
and planning edits do not compile the native host or question-encoding example.
The small Rust language-census integrity tool still runs in the development gate.

## Development selection

The `pr-fast` workflow computes and uploads `development-selection` before
installing test dependencies. It includes both sides of renames and deleted paths.
Python tests are selected by changed test paths and matching module filenames,
with explicit provider and WDP ownership. This is a bounded selection heuristic,
not a complete reverse-dependency analysis.

Selections over 40 files move intact to integration; they are never truncated.
Provider-owned tests run in the provider job once. Native consumers share that
job's host build. Notebook, paper and external-source dependencies are installed
only when selected tests need them. Dependency and Cargo caches persist between
runs. Superseded development runs are cancelled.

`Development CI` aggregates all selected lanes and fails if a required lane fails,
is cancelled or is unexpectedly skipped. Repositories using required status checks
should require this aggregate when adopting these workflows; this change does not
alter repository protection settings.

## Explicit release verification

Run **Actions → release-verification → Run workflow**, supplying the full
40-character source commit SHA. Select the workflow revision containing the
desired verification recipe. The result artifact records both the source and
workflow SHAs, run ID and every lane result. All release lanes must succeed.

The Windows battery builds the host once and reuses it for its provider and
Symbol Game suites. The Linux provider job owns the other OS build. Release jobs
are isolated from development cancellation. A green development run is not a
release verification receipt, deployment approval or Lean replay.

## Historical replay limitation

The old nightly called the census as a file, which could not import the package.
Calling it with `python -m` also hits its circular module imports. Both workflows
now call the canonical module's `main` through `python -c`.

The old nightly's historical replay is additionally blocked: its receipt's paths
were rewritten after package renames, while its baseline
`36c62333335d56cea539b564add7b5fa5439a9fb` is absent locally and GitHub refuses to
serve it. The historical receipt and replay assertions remain unchanged. Nightly
explicitly deselects the single historical replay test and runs the fixture-based
custody tests instead. Release verification retains the historical check and will
refuse until its source objects and receipt custody are repaired. This CI change
does not claim that historical replay or the full release battery passed.
