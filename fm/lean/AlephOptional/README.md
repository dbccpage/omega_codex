# Aleph Mathlib companions

**AuthorityEffect** · None.

The optional package checks sources under [Math/AlephExternal](../Math/AlephExternal).
The explicit default roots in [lakefile.toml](lakefile.toml) select the
finite truncation, presentation lift, six operations, finite carrier,
and WDP bridge and routing developments. The two local Tfqm imports
resolve through the owning source directory under [Math/Tfqm](../Math/Tfqm).
The package pins the Mathlib edition used by the maintained Math bridge.

From the repository root:

```sh
lake -d fm/lean/AlephOptional build
python fm/lean/Aleph/check_import_boundary.py
```

The [disposition ledger](../Aleph/TfqmWdpDisposition.tsv) records the
other companion sources and their unresolved imports. The historical
finite seed-chain sources use the same external directory.
