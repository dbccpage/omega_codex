# Local Green, Global Red I–VIII

The eight supplied paper directories contain 365 files. Their SHA-256 digests match all 365 entries in the historical archive manifest and the corresponding files in the named primary checkout. The primary checkout was at revision 18104e53a94f4f4bd585a6f6f81a24b3aa73230e and this worktree was at 245a3c538d1235f2f9640addec3c96afbcb653d3. [Comparison receipt](comparison_receipt.json)

| Volume and manuscript version | Numbered ledger entries | Entries with a named local Lean declaration | All registered source passages |
|---|---:|---:|---:|
| I · 1.2.4 | 56 | 40 | 62 |
| II · 1.3.1 | 16 | 10 | 19 |
| III · 1.5.2 | 24 | 12 | 33 |
| IV · 0.1.1 | 16 | 9 | 26 |
| V · 1.3.2 | 12 | 11 | 18 |
| VI · 0.1.1 | 7 | 5 | 14 |
| VII · 0.1.0 | 14 | 14 | 31 |
| VIII · 0.1.0 | 14 | 12 | 35 |
| **Total** | **159** | **113** | **238** |

Each passage matches its registered locator and digest after LF line joining. Volume III includes four open obligations and five historical dispositions among its 24 entries. Its additional paper-to-Lean and Python binding tables are linked to their numbered rows. The 238 passages include overlapping manuscript and ledger statements. [Source rows](source_rows.json)

### What the proofs establish

- In I a defect packet plus one absolute verdict recovers the other. The one-bit lower-bound entry conflates the three defect values with the four dashboard values. Across all eight Boolean triples and all 256 one-bit encodings, neither comparison can be represented exactly. [Finite reconstruction](finite_receipt.json)
- In II a joint observation class can contain opposing global outcomes. Owning the stored global bit and setting readiness flags do not imply that local validators compose. In III the quotient theorem named by the ledger supplies the necessary constancy direction. Its six-role count establishes the length of a list. [Scoped claims 0106–0111](claims.json)
- IV's moving-witness equivalence chooses a complete finite list, decidable answer equality and an off-image default. The witness pair may change with the stage. A chain formed by pulling back a given element uses a finite list of transitions. [Source declarations](declarations.json)
- V's all-green criterion concerns the realizable defects meeting the measurement kernel. A shared blind spot survives unbounded rescaling in a three-patch example. Coupled edge defects can also give joint soundness while each observer remains individually deficient. VI's postprocessing theorem holds for functions of the existing observation. Its sign-cube procedure instead evaluates the energy on distinct displaced inputs. [Scoped claims 0115–0121](claims.json)
- In VII the integer minimax theorem takes an integer midpoint as a premise. Manuscript line 99 equates any selected pair's spread with the full width. One common report with targets 0, 1 and 4 has pair spread 1 for the first two and fiber spread 4. The Bell packing theorem uses a supplied packing inequality. The comparison theorem decides arithmetic on supplied optima, and the paper's Python summary inserts its two target optima as literals. [Scoped claims 0125–0128](claims.json)
- In VIII C-11 takes Boolean factorization as input. C-12 in the ledger omits the two local-pass terms present in the manuscript and declaration. With the same report, local verdicts false and global verdicts false/true, the defects are 0/+1. In all eight archived benchmark rows the developer receives the original task description in its prompt. The fourth sorting example varies the identifier, preconditions and stability field while the query is constant. [Reconstructed examples](finite_receipt.json)

### Sources and verification

The current packages all pin Lean 4.35.0. Bundled historical axiom reports for I–IV name 4.33.1. V records an older unverified label and a 4.34.0-rc1 replay target. VI reports 4.34.0-rc1. VII–VIII include census source. For VII all 15 numbered-row theorem blocks also occur in the active Lean copy. For VIII 11 of 12 do. The identically named twelfth uses a forward chord in the archive and a directed closing edge in the active source, requiring the third value to change sign. Source comparison and the recorded compiler reports have separate fields. This audit did not compile the eight archive packages. [Provenance and source hashes](sources.json) · [Declarations with historical reports](declarations.json)

The dated support index covers I–VI, the archive README lists seven volumes, and the October 24 series index lists all eight. The preserved V manuscript and ledger variants have different bytes from the supplied V package. Their paired paths and hashes appear separately in the manifest. The raw historical subgraph has 662 nodes and 50 explicit dependencies, which match its node-level parent lists. Neither this subgraph nor the 59-edge induced Omega LGGR registry slice has a cyclic strongly connected component. OWE-8114 through OWE-8121 record package custody. [Raw dependencies](raw_dependencies.json)

From the repository root, reproduce every source and finite check with the standard library. Adding the primary checkout argument also verifies the second set of 365 digests and the comparison receipt.

~~~text
python -B experiments/institutional_knowledge_transfer/audit/lggr/python/audit_sources.py --check
python -B -O experiments/institutional_knowledge_transfer/audit/lggr/python/audit_sources.py --check --compare-checkout C:/Users/a343o/source/repos/omega_codex
~~~
