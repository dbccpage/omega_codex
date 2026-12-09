# Complete-input native binding checkpoint

**AuthorityEffect:** `None`

**Campaign state:** `IN_PROGRESS`; M1 exit is not met.

## Exact source and scope

Tested source: `27eedaf93b22e3027461a12085a17e6eb569dd02`.

Tested tree: `842d4e9db7f7188f9d660b665a03fb6a0e43339a`.

Windows 11, configured Python 3.14.2, Rust/Cargo 1.98.0 MSVC. The owned linked
verification worktree was clean before and after execution. No Linux, provider,
publication, licensing, or campaign-completion claim follows.

The committed Python population command reads pinned Git objects, not the
checkout or the reviewed binding rows. Its real Windows native consumer
reported every supplied source/document and kept each named missing binding.
Five newly reviewed file bindings are a small checked scope; they do not
approve the other 1,407 Rust sources.

| Population | Count |
| --- | ---: |
| All tracked Rust sources | 1,412 |
| Governance contract YAML documents accounted for | 767 |
| File-binding candidates or parse refusals supplied to native code | 104 |
| Explicit reviewed bindings / lexically checked bindings | 5 / 5 |
| Unbound Rust sources | 1,407 |
| Unbound supplied documents | 99 |

The full audit returns `STATIC_INCOMPLETE`, producer exit 1. The enclosing
checkpoint says `CHECKPOINT_EXECUTED_WITH_OPEN_FINDINGS`, not PASS. Invalid
owners, duplicate identities, unsupported schemas, invalid paths/documents and
obligations remain in the raw report. Non-file governance documents remain
accounted for with separate operational-validation obligations. In particular,
alias-bearing YAML rejected by the bounded Python reader is not certified by a
Rust shape result.

## Executed verification

- Three native command unit tests passed.
- Twenty-two source-binding API tests passed.
- Four actual executable-level command tests passed.
- One clean three-file Python batch: 176 collected/executed/passed, eight
  workers, importlib mode, external basetemp, no skip/xfail/error/failure.
- Two isolated production mutations each failed its intended assertion:
  dropping external Rust sources and dropping test-obligation comparison.
- Both witnesses passed after byte-identical restoration. Source SHA-256
  before and after:
  `53de3596f7de634464a972bf30728dae6b58127945dbdc728fc862faea3000fc`.

The tests distinguish static coverage, native protocol integrity and behavioral
execution. Required-test names stay `EXECUTION_EVIDENCE_NOT_SUPPLIED` in the
static audit; this receipt does not turn every declared test into an executed
test.

## Artifacts and replay

`checkpoint_driver.py` records build commands, installed tool versions, source,
tree, lockfile hash, host, timestamps, native binary digest and durable raw
outputs. It runs one Cargo target at a time with `--offline --locked -j 1`
and dev/test debug information disabled. `mutation_driver.py` captures the
isolated assertion outcomes; the custody test independently reconstructs the
two production-anchor changes from Git and checks their digests.

The Python fixture batch and its controller collection/JUnit outputs are under
`python-exact-001/`. Native outputs and all-source findings are under
`exact-source-001/`. Every copied artifact was checked byte-identical.

The 64 MiB offline native inventory limit is not an HTTP ingress limit.
The large stdin JSON and native binaries are retained externally, not duplicated
in Git: input bytes regenerate deterministically from the pinned source, while
binary provenance is tied to the recorded clean build and digest. The custody
test regenerates stdin, verifies its digest, rechecks every input path/hash and
validates the retained native response. Artifact checks are not cryptographic
attestation of a trusted compiler or producer.

Replay the native checkpoint from a clean owned Windows linked worktree at the
tested source. Use fresh external output and target directories as appropriate:

```powershell
& $campaignPython -B -c "import runpy; runpy.run_path(r'$checkpointDriver', run_name='__main__')" --root $verificationRoot --source 27eedaf93b22e3027461a12085a17e6eb569dd02 --output $newExternalEvidence --target $externalCargoTarget
```

Set `$checkpointDriver` to the absolute path of the published driver and
`$campaignPython` to the configured interpreter. The recorded invocations and
paths are in the receipts. Do not run mutations in the primary or a foreign
worktree; follow the two exact anchors in the custody regression and restore
before the next experiment.

## Retained defects and next actions

The broader development package run failed at the existing duplicate binding
between AuthorityMinting and CertificateBoundary. The Rust-local declaration
disagrees with governance's actual compatibility-module binding. Reconciling
that copy exposes another duplicate for the missing `quantum_gaps` module;
do not erase or invent implementations to make the gate green.

The closure-type lint repair gets Clippy past `omega_types`, where it previously
stopped. At this tested source, Clippy next reports `TrustStore::new` lacking
Default. Inspection also found an invalid-key-length fallback to a hard-coded
MAC key; the follow-on repair and its own evidence must remain separately
identified. No full-package or all-target Clippy pass is claimed here.

Continue reviewed corpus reconciliation and operational validators. M2-M5,
remaining per-file contracts, actor licensing, full native workloads, complete
test inventories and final runbooks remain open. No merge is authorized.
