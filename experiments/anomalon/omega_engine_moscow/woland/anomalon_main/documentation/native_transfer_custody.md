# Native transfer custody

AuthorityEffect: None.

This slice repairs candidate-target readback in intelligence digestion and the
native lifecycle certificate's transfer identity. It extends the
[archive recovery custody boundary](archive_recovery_custody.md). It does not
admit an antibody, verify a mathematical claim, delete a source, or grant an
execution capability.

## Receiving bytes

Digestion uses the existing routed PharmacySeeder. Before acknowledging a
finding, it reads the resulting candidate file once and requires a regular file
inside the repository without existing link or reparse redirects. The same byte
snapshot must parse as strict UTF-8 JSON: duplicate keys, nonfinite numbers,
non-object roots, malformed syntax and missing bindings are refused.

The actual persisted fields must match the requested transfer:

| Field | Required value |
|---|---|
| `antibody_id` | The seeder's nonempty string identifier |
| `target_pattern` | The extracted finding |
| `pharmacy_status` | `candidate` |
| `authority_effect` | `None` |
| `source_run_id` | This source run |
| `source_task_id` | `digestion:` followed by this sealed source ID |

The validated raw bytes are retained under the existing transfer directory at
`revisions/<sha256>.json`. Creation is exclusive; an existing revision must
contain exactly those bytes. The helper flushes the new file and reads it back
before returning an acknowledgment. Existing conflicting bytes are preserved
and refused. The transfer receipt records a repository-relative
`target_revision_locator`; this storage locator is transport metadata.

Pharmacy candidate names are reused across observations. A later observation
may update that live candidate, while each earlier acknowledged revision remains
available at its own digest-addressed location. This is cooperative storage
custody, not protection from an administrator or a concurrent hostile writer.
An interrupted partial revision requires explicit repair; this path never
overwrites it to manufacture agreement.

A refused candidate produces a typed warning and no transfer acknowledgment for
that finding. The native kernel therefore retains `FINDINGS_PENDING_TRANSFER`
and the source remains hot. Restoring valid receiving bytes permits a later
attempt. A successfully transferred candidate remains an open obligation:
the resulting state is `ABSORBED`, not verified closure.

## Certificate version 2

The generic native transfer request retains separate destination, target
revision, acknowledgment and kind fields. An acknowledgment may refer to a
receiving receipt distinct from the target revision; equality is not a generic
requirement.

Lifecycle certificate version 2 includes sorted `transfer_bindings`, each
containing the finding ID and all four transfer fields. These bindings enter
the certificate hash material under the version 2 domain. Changing a destination,
revision, kind, acknowledgment or finding-to-transfer assignment changes the
certificate identity. Reordering the same findings does not. Historical version
1 certificates are not rewritten or reinterpreted as version 2.

This certificate binds declared inputs. Filesystem readback belongs to the
Python adapter; the native kernel does not authenticate remote destinations or
independently fetch candidate files. A retained revision does not by itself
establish current permission, admission or every dependency's reachability.

## Targeted qualification

The focused Python controls use an explicitly selected native host and assert
its SHA256 before and after each case. They exercise started and malformed
sources, clean discharge, candidate field transplants and strict JSON refusal,
restored-target recovery, repeated observations with retained revision bytes,
and the existing retention fences. The Rust crate controls independently
exercise certificate field changes, assignment swaps and order invariance.

Retention is evaluated through the existing native adapter. `ABSORBED` retains
open obligations and cannot become disposal eligible. `DISCHARGED` additionally
requires evidence reachability, no active lease, no hold or dependency, and
elapsed grace. Holds block disposal while permitting cold storage when its
separate conditions hold. Even a positive result is a decision named
`DISPOSAL_ELIGIBLE`; these tests leave all fixture bytes intact. Digestion does
not automatically call a deletion operation or infer reachability from a saved
digest.

## Executed evidence, 2026-10-11

Base: `d34889300eea2fb351169ec56e348a44bcd7ffcd`. All Python commands used
Python 3.12.10, `-o addopts= -q`, and separate writable scratch `--basetemp`
directories. The selected test files live in
`omega_engine_operations/tests/intelligence_digestion/`:

| Scoped command or selection | Result |
|---|---|
| `py -3.12 -m pytest test_native_transfer_custody.py test_ic_native_writer.py test_ic_routed_producers.py::test_actual_candidate_telemetry_is_read_back_before_transfer_ack` (with the directory prefix above on every selection) | 30 passed, exit 0 |
| `py -3.12 -m pytest test_transfer_custody.py` (same prefix) | 17 passed, no skips, exit 0 |
| `py -3.12 -m pytest test_digestion_service.py` (same prefix) | 17 passed, exit 0 |
| `cargo test --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_intelligence --lib --offline --locked -j 1` | 15 passed, exit 0 |

The native host was freshly built with Cargo/rustc 1.98.0 and MSVC
14.51.36243.0 using
`cargo build -j 1 --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_symbol_game --bin omega_symbol_game --locked --offline`.
It used an owned target directory with incremental compilation and debug symbols
disabled. The first sandbox attempt failed reading the governance projection;
the identical build with filesystem access succeeded, exit 0. The integration
controls pinned host SHA256
`55d309b5df834eff10f036fba9b9dbefdf58fddae32afa37c463fceb661ff999`.
The two native-writer controls that the older host could not decode passed with
this build.

Three in-memory baseline Python controls reproduced false archival after a
pattern transplant, source-task transplant and duplicate JSON key. Five native
crate controls failed before the certificate repair, identifying unchanged IDs
under destination, revision, kind and assignment changes, plus the old schema.
An in-memory mutation promoting `ABSORBED` to `DISCHARGED` then failed the
real-native open-obligation control at the recorded state; a fresh unmodified
process passed that same control. No source bytes were changed by those Python
mutation processes.

Independent reviewers found and closed the failed-sync retry gap: two forced
file-sync failures now refuse acknowledgment, and a healthy retry preserves
bytes and modification time. Changed Python import/unused-code checks pass;
new helper/test complexity checks pass. Four pre-existing complexity findings
in unrelated service functions remain. These checks did not run canonical CI,
hosted CI, paid providers, live archive sweeps or deletion.

Main then advanced to `c7d7dd50d4950d7fba535d8b08a5496a26f669f1`, including
changes to the Woland native request and host. The clean integration commit
`1f33f579bf2763cc6cab16e5b0301dca9a6003f1` kept all eight authored files
byte-identical and had no merge-resolution hunks. The same scoped host rebuild
passed, producing SHA256
`d8f6613528850fc44eabbf1cb5283095c3fcff80fdfb378b56a70f64611deccd`.
With that host pinned, `test_ic_native_writer.py` and
`test_native_transfer_custody.py::test_native_candidate_revisions_survive_later_source_observation`
(using the test directory prefix above) passed all three selected cases, exit 0.
The earlier unchanged-kernel and custody evidence is retained rather than
relabelled as a repeated full run on the integrated host.
