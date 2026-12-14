# Discovery in the Aleph graph

The migration from `c3e0477ac3a64f4fbc1470731a8cd021aca1bf06` covers all 78 files in the original directory. The 29 Lean implementations now live in flat, numbered files in [Aleph](../). [Aleph.lean](../../Aleph.lean) imports each directly. The previous 29 module paths are forwarding imports for existing consumers. Declaration namespaces are preserved. Keep controls, claim ledgers and historical evidence here.

[OWNERS.tsv](OWNERS.tsv) records the original source blob, numbered filename, namespace, rung, public theorem count and subject for every module. The addresses below are new placement choices within the existing graph. Import edges determine dependencies. An address supplies a reading position. The filename prefix is that address, and [_aleph_tree.json](../_aleph_tree.json) lists the same prefixes as the tree.

| Rung | Address range | Role | Files |
| --- | --- | --- | ---: |
| R4 | 0.2.1.3.1 and 0.2.3.1.1–6 | Fiber width, descent, adequacy, future reports and diagnostics | 7 |
| R5 | 0.4.1.11.3–4 and 0.4.1.13.0–4 | Gauges, covering, cochains, holonomy, gluing and finite obstructions | 7 |
| R6 | 0.6.4.0.0–2, 0.6.4.1.0–1 and 0.6.4.2.0–2 | Refinement costs, retention, mandates, disclosure and transport | 8 |
| R7 | 0.8.1.0.8, 0.8.6.0.0–3 and 0.8.6.1.0–1 | Last-literal obstruction, custody, authority and interfaces | 7 |

## Review and limits

The source comparison retained 1,506 public declaration names and kinds, including 1,145 public theorems. Three map definitions were added. A name match alone cannot establish equality of types or proofs. There is one implementation per migrated file. Consolidating mathematically equivalent statements across owners requires separate proof. The aggregate imports each owner beside the nearest smaller reading address already imported in `Aleph.lean`.

- The split-complex example now names the differential and both components of epsilon. The commutation proof is definitional for this example. The zero-coordinate equality follows directly from separate additivity. The older nonnegativity parameter remains for callers.
- The projection-obstruction audit has 352 public theorem references. The three ledgers contain 117 projection, 152 Cogops and 708 Pfp claims. The checker validates row counts and IDs, the projection audit links, and formalized Pfp references, including the two owners of the scope claim. A claim can remain partial, external or open.
- The 26 executable control scripts reported 339,156 Cogops checks, 485,046 projection checks and 13,666,139 Pfp checks in the migration run. These are script-defined counts with different evidence classes. The ledger validator and its negative fixtures are separate. Assertion-dependent controls refuse optimized Python. The higher-cell controls now compare independent constructions and reject mutations.
- Historical build results and frozen receipts apply to their original revisions. The migration environment lacked Lean and Lake. The new aggregate, forwarding imports and axiom footprints still require the pinned Lean 4.33.0 replay. No proof status is upgraded here.

## Replay from the repository root

Use an ordinary Python interpreter with assertions enabled. The owner check includes the graph addresses, the address tree, and aggregate import placement. The graph check independently compares `aleph_dag.json` and `_aleph_tree.json` with the sources. With the baseline commit available in local Git history, `--check-history` also verifies each original blob at its original path and the retention of public declaration names and kinds; this is not a type or proof equivalence check.

```bash
set -e
D=fm/lean/Aleph/Discovery
python3 -B "$D/check_owners.py" --check-history
python3 -B fm/lean/Aleph/Education/build_aleph_dag.py --check
python3 -B fm/lean/Aleph/check_import_boundary.py
for f in "$D"/Cogops/controls_*.py "$D"/ProjectionObstruction/controls_*.py "$D"/Pfp/controls/test_*.py
do
  python3 -B "$f"
done
python3 -B "$D/Pfp/controls/validate_claim_ledger.py"
python3 -B "$D/Pfp/controls/validate_claim_ledger.py" --self-test
```

For the Lean gate, check for an existing matching build first. Use the pinned package and one incremental build. The audit file imports the aggregate and requests the axioms of each migrated public theorem. Check output for missing names, proof holes, and changes relative to the original revision. Recheck the forwarding modules separately because they are outside the aggregate import path.

```bash
set -e
audit=$(mktemp -d)
python3 -B fm/lean/Aleph/Discovery/check_owners.py --emit-lean > "$audit/Audit.lean"
cd fm/lean
lake build Aleph
lake env lean "$audit/Audit.lean" > "$audit/axioms.log"
for f in Aleph/Discovery/*.lean Aleph/Discovery/Cogops/*.lean Aleph/Discovery/Pfp/*.lean
do
  module=${f%.lean}
  lake build "+${module//\//.}"
  lake env lean "$f"
done
echo "$audit"
```

Before further consolidation, update the crosswalk, dependency graph, affected consumers and check expectations together. Preserve the historical blobs and document any theorem absorbed through a proved bridge.
