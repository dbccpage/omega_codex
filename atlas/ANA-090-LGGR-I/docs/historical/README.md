# Historical pin list

`SHA256SUMS-1.2.4` is a byte copy of the version 1.2.4 `SHA256SUMS`.
It is not the manifest of version 1.2.5.

The 1.2.4 list pins `.gitignore` and `lean4/.gitignore`. Those files are
not in this tree, and their bytes were not recovered. Version 1.2.5 drops
those two entries instead of replacing them with new bytes. The hashes in
the historical file remain the record of what was pinned.

Version 1.2.5 does not assign a new DOI. `10.5281/zenodo.22881911` records
version 1.2.4.
