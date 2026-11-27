# Rust layout publication and historical physics inventory

This directory records the physics reorganization and removal of redundant
source folders. It is not the Phase 1 mathematical-ownership census.

- [Current layout and provenance](REORGANIZATION.md).
- [Publication Git-object verifier](verify_publication.py).
- [Historical working-tree scan](HISTORICAL_SCAN.md).
- [Phase 1 plan](../../../governance/rust/math_ownership/PHASE_1.md).

Run the verifier at this PR's publication revision. From this directory:

~~~text
py -3.12 -B verify_publication.py --ref <publication-commit>
~~~

It verifies Git byte custody, declared change scope and the absence of src
directories in the authored Rust tree. It does not claim compilation, unit
coverage, theorem verification or promotion of historical score records.

The old scan is preserved with its original working-tree source identities.
The fresh relocation ledgers come from replay on clean main. Their association
requires matching source hashes, not just matching file names.
