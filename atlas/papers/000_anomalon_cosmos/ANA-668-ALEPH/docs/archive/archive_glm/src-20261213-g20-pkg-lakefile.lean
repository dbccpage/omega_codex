import Lake
open Lake DSL

/-!
AlephSynthesis — synthesis of the Aleph descent obstruction calculus.

Two libraries:

- `Aleph` — the vendored Init-only Aleph core subset (13 modules), copied
  byte-for-byte from dbccpage/omega_codex at pinned revision
  44c8016b6aeeeac6b95c7d5e09e56a1899dc4950 (branch
  chatgpt/big-thing-fu-roundtrip). See ALEPH_SYNTHESIS.md for the vendor
  manifest. These are existing Aleph declarations; nothing in this package
  modifies them.
- `AlephSynthesis` — the new mathematics: the descent obstruction calculus
  (DOC), its additive dual, the two intrinsic intermediate representations,
  the separating witness between them, and bridges to the vendored owners.
-/

package «AlephSynthesis»

@[default_target]
lean_lib «Aleph» where

@[default_target]
lean_lib «AlephSynthesis» where
