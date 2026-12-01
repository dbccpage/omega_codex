# TFQM Atlas and derivation landing

The source is TFQM main at `be848a5c3858ec1babe9201464bfc3cb66a2413a`. Omega's comparison revision is `a96fc45c515d0c9fc261482d94babac8fab8420a`. The transfer recorded the identity of every tracked file in both source trees. [Source revision](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a) · [Verification receipt](verification.json)

| TFQM holding | Omega location and check |
| --- | --- |
| Atlas archive | The eight directories are direct children of [the Omega archive](../../../../../atlas/archive). Of 1,020 paths, 1,013 have the original name and bytes. At seven paths Omega already carried an edited edition. Each TFQM original sits in the same directory with `.tfqm-source` before the filename extension. [Seven path pairs](archive_editions.json) · [Source path inventory](archive_paths.txt) |
| Navigator, book, ledger and change log | The four sections are in the [navigator](../../../../../atlas/README.md#tfqm-edition), [book](../../../../../atlas/atlas.md#tfqm-edition), [ledger](../../../../../atlas/atlas_claim_ledger.md#tfqm-edition) and [change log](../../../../../atlas/atlas_change_log.md#tfqm-edition). Each integrated section preserves the source prose and rebases its citations. The archive copies under `atlas/archive/tfqm/` are removed. The reviewed source-map blob is `64a37a2f97c8045b04cb56b0f9517d4249482ca9`. [Original texts at the pinned revision](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas) · [Provenance](../../../../../atlas/PROVENANCE.json) |
| Derivation files | [TFQM DAG edition](../../../tfqm) contains all 4,344 files in its derivations folder, its reading note, the operad binding and the graph. This directory has the same Git tree identity as TFQM's entire `dag/`. Keeping its relative layout preserves the source filenames in the 175 places where same-path Omega derivation files already had different contents. |
| Canonical graph | In [Omega's DAG](../../../../derivation_dag.json), `.source_graphs.tfqm.graph` holds the complete source object, including all nodes, routes, records, stage ordering, status vocabulary and index metadata. Nine TFQM node identifiers also occur in Omega's native node table. Look up an identifier within its graph. |

A TFQM route takes all its named inputs together. Multiple routes to one output give alternatives. Some routes record only a reading order or an open gap. The full source representation preserves these distinctions. Each record names at least one local node, and every local node is named by a record. A record's historical reference list can also contain route identifiers and other source names. The imported statuses retain their meaning at the source revision. Omega's native registrations and proof receipts have their own scope.

From the Omega root, run `python -B dag/derivations/integration/tfqm/atlas_landing/verify.py`. The verifier reads the checked-out bytes and Git index modes, reconstructs the pinned DAG source tree ID, checks the registered source path, compares the entire canonical source graph to the pinned edition, follows route endpoints and checks record coverage. It verifies the full text and citations of each integrated section against its SHA-256 and follows its local links and TFQM anchors. Before consolidation each section was checked line by line against both the original Markdown and the reviewed adaptation. The archive copies under `atlas/archive/tfqm/` are removed. The reviewed source-map blob remains `64a37a2f97c8045b04cb56b0f9517d4249482ca9`. The historical Atlas tree id `b2202c5d16c48752ef61abed2a719f0251581c08` included four original documents at `atlas/archive/tfqm/original/` and is not recomputed for the remaining inventory.

The transfer verifier follows all 105 Born-readout claim links to the matching Omega record headings. Run `python -B dag/derivations/integration/tfqm/atlas_landing/test_citations.py` to replay a mistyped claim fragment and an LGGR citation redirect.

To read an imported node and all its incoming routes from the canonical file, run the following from the Omega root.

```sh
jq --arg id PG-INERT-DIAMOND '.source_graphs.tfqm.graph | {node: (.nodes[] | select(.id == $id)), routes: [.routes[] | select(.output == $id)]}' dag/derivation_dag.json
```

The native validation command was `cargo run --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag`. Its structural and receipt checks passed on 3,710 native nodes and 8,459 edges. The imported-graph comparison is covered by the separate verifier above. This transfer did not recompile historical Lean proofs or execute the scientific programs in the source archive.
