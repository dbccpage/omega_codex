# Pinned paper axiom-policy source inputs

The six paper verifier/builder owners previously loaded through `omega_engine_atlas` now live in LGGR. `owner_sources.zip` retains their actual committed Python implementations and the role verifier's import helper at the exact commit in `source_manifest.json`. It contains seven files, each bound to its original Git blob and SHA-256. No classifier body was rewritten or replaced with a mock.

The existing accept-Classical.choice and reject-sorryAx/injected-axiom cases still run for every owner. Import-time commands and writes remain prohibited. The education verifier is still loaded from the live Anomalon owner. The fixture is extracted to a fresh pytest directory only after checking the archive hash and exact member inventory; each extracted source is checked again against both hashes.

These inputs support a source-pinned classifier regression, not a live upstream checkout, full paper deposit, or Lean elaboration claim. Updating them requires explicitly selecting an upstream commit and reviewing the source delta. Do not auto-refresh them from an uncommitted working tree.

Rebuild by reading the listed paths with `git show <source_commit>:<path>` in the LGGR repository. Preserve those blob bytes; write a sorted ZIP with timestamp 1980-01-01 and regular-file mode 100644, then regenerate the Git blob/SHA-256 inventory and whole-ZIP SHA-256. The currently pinned source repository, commit and hashes are recorded in the manifest.

The original code-license files are retained under `licenses/` and hash-bound in the source manifest.
