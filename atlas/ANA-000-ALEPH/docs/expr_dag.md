# From Lean expressions to One

The contract is [AlephCore/AlephIR.lean](../../../fm/lean/Aleph/Core/1.2.AlephIR.lean).
The executable rewrite replaces each normalized type or body subtree by a reference to
a single production with its tag, scalar payload and ordered child references.
Expansion inverts this rewrite. SQLite indexes the productions. A standalone pack
keeps the exact rules, roots and remaining ExportIR fields, including dependency
lists and recursor metadata. The One observation index is derived and rebuildable.

## What can be forgotten?

* **IR1.** On the finite set of exact nodes with a defined report, take the
  demand to be the exact node. A singleton fiber admits a decoder. On a
  collision, retain the joint address (report, exact node). Adding a new
  declaration can invalidate an earlier singleton. Resolution checks the
  current fiber every time. Addresses are local to a database snapshot.
* **AbsorbedExpr.** The view encodes bvar, numeric sort, const, app, lam and pi.
  Constants use a JSON string of tagged Lean name components to preserve
  namespace boundaries. Universe arguments and binder kinds remain in the
  exact grammar. Unsupported expressions (including literals, projections,
  lets and symbolic sorts) and their ancestors have no six-constructor view.
  They stay exact. No common unknown symbol can merge them.
* **IR2.** No additive or differential equivalence is inferred. A shared
  kernel alone cannot decide the cycle example in One. Algebraic witnesses
  must be supplied separately.
* **IR3.** A child position is an action, and the head plus scalar payload is
  an observation. Comparing two productions recursively returns a separating
  path or exact identity. This does not model arbitrary Lean reduction.
* **IR4.** The dependency query follows recorded type and body constants to a
  fixed point, stopping at unresolved or ambiguous names. This is a syntactic
  slice. It grants no deletion authority or proof of deductive sufficiency.

The inverse check covers normalized exported rows. Source text, syntax macros,
compiler metadata already erased by the exporter, filtered constants and absent
proof bodies are outside the demand. The importer trusts the local compiler,
artifacts and module root supplied by the caller. Only use trusted, same-version
artifacts and trusted build inputs. A name match is not source provenance.

## Run from omega_engine/alephir (Python 3.11+)

Keep generated databases and build trees outside the checkout. In PowerShell:

```powershell
$math = (Resolve-Path ../fm/lean/Math).Path
$work = Join-Path $env:TEMP aleph-one-oai
New-Item -ItemType Directory -Force $work | Out-Null
$env:ELAN_TOOLCHAIN = (Get-Content "$math/lean-toolchain" -Raw).Trim()
$v = $env:ELAN_TOOLCHAIN.Split(':')[-1].TrimStart('v')
python -m aleph_ir.inventory $math --lean-only --package OAI --pinned-toolchain $env:ELAN_TOOLCHAIN --db "$work/source.db"
python -m aleph_ir.one_build --source $math --inventory "$work/source.db" --output "$work/bootstrap" --db "$work/bootstrap.db" --compiler $v --proofs --limit 32 --jobs 2
```

Math is its own Lake project. Using its parent as the module root would turn
Algebra.X into Math.Algebra.X and break import resolution. The bounded bootstrap
selects current rows with no parsed imports and compiles with autoImplicit=false.
Repeat to advance. Failures set a nonzero exit code, retain diagnostics and are
skipped on later runs unless --retry-failed is set. Use a dedicated output
directory. This is not a substitute for Lake when dependencies are required.

For already built modules point --root at the directory immediately above the
first namespace component. In a standard Lake build:

```powershell
$lib = "$math/.lake/build/lib/lean"
python -m aleph_ir.one --root $lib --scan $lib --db "$work/math.db" --compiler $v --proofs --batch 32 --inventory "$work/source.db"
$ml = "$math/.lake/packages/mathlib/.lake/build/lib/lean"
python -m aleph_ir.one --root $ml --scan "$ml/Mathlib" --db "$work/mathlib.db" --compiler $v --proofs --batch 32
```

Use separate databases per build root and compiler. Scan subtrees incrementally.
Each batch uses one exporter process and one transaction. A bad receipt, wrong
row count, truncation, changed artifact or failed inverse aborts the batch.
Earlier commits remain usable. Re-run with a smaller batch to isolate failures.
The archive is append-only. Removed files stay in it. Use a new snapshot after
changing inputs, compiler, exporter or proof policy. --proofs requests available
bodies, including only what the selected .olean actually contains.

```powershell
python -m aleph_ir.one --db "$work/bootstrap.db" --pack "$work/bootstrap.pack"
python -m aleph_ir.one --unpack "$work/bootstrap.pack" "$work/rows.jsonl"
```

Outputs must be new files. Compare expanded_sha256 across the two commands.
The checksum covers canonical rows, not physical SQLite pages. The summary
witness is [report, left, right, fiber size]. Pass the two node IDs to
`--probe LEFT RIGHT`. Use `--restore MODULE DECL` for one row or
`--dependencies MODULE DECL` for the dependency slice.

## Reproduction checks

```text
python -m unittest tests.test_one tests.test_corpus tests.test_inventory_ir_index tests.test_ir003_inventory
```

One itself pins Lean 4.33.0. Compile Core, Aleph and AlephIR in order with
the directory above One as the module root and build output on LEAN_PATH.
The Math project pins 4.34.1. Do not mix these artifacts.

