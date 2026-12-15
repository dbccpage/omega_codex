# PFP normal-form resource review

AuthorityEffect: None. The companion JSON records the 137 source files and
their SHA-256 values, along with the comparison against the corresponding
`simplex-normal-forms/contracts` paths. It is a byte-level inventory, not a
claim that all contracts were semantically validated.

At matching relative paths, 123 files differed only in CRLF/LF line endings,
nine differed in content, and five had no matching path in the contracts tree.
The content differences include the index, the golden schema and seven
contracts. In particular, the local index names `nf.transport.gtmur`, and
the local golden schema retains GTMUR-related definitions that differ from
the Simplex version. Replacing these files requires a semantic review, not a
filename-based overwrite. Five JSON data files have byte-identical copies
under Simplex's education demos, but PFP examples or tests read the local
copies directly.

Two non-runtime test-plan documents were moved byte-for-byte into
`simplex-normal-forms/normal_forms`. The other 135 files remain because the
local PFP catalog and parsers scan the contract tree, evaluators load its SQL
resources, tests and examples read its data, and its BQNF contract refers to
the two local images. These dependencies do not prove that every individual
file is necessary to every execution. A wholesale move would require a
versioned, packaged resource source and updated tests and callers; relying on
an independently present sibling checkout would change deployment behavior.

The Python normal-forms package supplies the PFP CLI, schema validation,
SQLite evaluators, the education strand verifier and a Rust-host adapter.
Its README now names the actual YAML directory. Its catalog inventory and
schema pipeline still refer to the former Anomalon education normal-form
directory, which was removed earlier. Two catalog-inventory tests failed on
the missing `catalog.md`; fourteen focused catalog tests passed. A sibling
Simplex SQL file has different bytes from both local schema candidates, so it
was not substituted without a custody and semantic review.
