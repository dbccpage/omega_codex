# What the Genesis lab adds to U0

Two retakes can both be recorded as “later” even when “Who?” came at different frames. If the ledger keeps only “later,” what question can a reader still answer? Start with [the twin retake](../U0_TWIN_COMIC_TIMING.md#split-cue-retake). The old lab gives three ways to check what the ledger lost.

| Try this question | Where to look | What follows on these terms |
| --- | --- | --- |
| Can I recover which frame it was from the fact that there was a frame? | The archived Lean prototype listed in the [source receipt](source_receipt.json), namespace `Eschaton.Evidence`, declarations `no_query_decoder` and `factors_iff_constant`. Idea records `early:decoder`, `annex:07` and `poc:r2`. | If two witnesses give different answers, existence alone cannot recover that answer for both. With a supplied reference witness, a question survives this erasure exactly when its answer is constant. Compare that severe erasure with the milder “later” report in the rehearsal. |
| Does a recorded contact tell us who witnessed whom, or how many times? | [Finite checks Q02 and Q10](refutation_queue_receipt.json), with the [executable checker](refutations.py). Read `idea:witness` and the parked proposal `F16`. | A directed witnessed pair plus refusal on its diagonal forces unequal endpoints on the stated model. The converse relation needs further terms. Recording presence discards multiplicity. Neither result establishes how an encounter felt. |
| Could another history give the same report? | Idea records `annex:08` and `lab:handout:01`, alongside Q07 in the finite receipt. | A compatible reconstruction can exhibit a possibility. Selecting one leaves open which history supplied the twins’ record. Preserve each participant’s words before playback and keep later revisions separately. |

The source Lean module is the lab’s standalone four-root prototype. It differs from the [maintained Genesis module](../../../../../fm/lean/U1/RelationFoundations.lean). The preview of the joke, the two response laws and a rule for reading the record each supply terms. The modeled success of that rule leaves the source of felt presence open.

### How to read Q12

Q12’s coarse report assigns labels `(0,0,1)` to positions 0, 1 and 2. It separates 1 from 2, yet positions 0 and 1 share a label and their images under `g = (0,2,1)` have different labels. This particular report therefore fails to preserve the update. Among all 27 labelings, the six permutations of three distinct labels **both** separate 1 from 2 and preserve the update. Read the first “surviving” sentence in the archived receipt with that qualification. [Historical receipt](refutation_queue_receipt.json) · [Q12 enumeration](refutations.py)

## Reading and replay

From this directory, use Python 3.11 or later for the archive reader. The finite checker uses only the standard library.

```sh
python -B refutations.py
python -X utf8 -B sources.py idea early:decoder
python -X utf8 -B sources.py idea F16
python -B sources.py verify
python -B sources.py catalog irrefl_witness_ne --limit 2
```

The historical idea graph has 512 nodes and 747 edges. The proposed-work graph has 49 nodes and 103 edges. An ID lookup reads either graph and prints the original source passage when that record includes a line span and embedded text. All five idea files travel with U0 in [ideas.zip](ideas.zip). The idea lookup works directly from that portable copy. For the complete documents open `ideas/ideas.json`, `ideas/ideas_next.json` or their Markdown companions inside the archive.

The adapted Python runner replays the archived dispatcher’s finite refutation queue and compares every result with the historical receipt. Only the old and bundled launcher names differ. It checked all 13 queue items and two additional finite checks under normal and optimized Python. A standalone run of the original `Eschaton.lean` with Lean 4.33.0 produced 79 axiom reports. The two evidence theorems above and their Boolean counterexample each reported an empty axiom list.

## Recovered lab documents

The [portable lab records](retired-lab-records.zip) contain 227 original members, including the proposer, adversary, and minimizer outputs in the Genesis round, the accompanying proofs and compiler records, and the retired code sources. The [original ideas package](ideas.zip) holds five more members. The [member inventory](retired-lab-inventory.tsv) gives the path, package, byte count, and SHA-256 for each. Every selected member was compared byte for byte with the frozen source ZIP.

The complete local ZIP described below also contains generated declaration feeds, native build products, and unrelated replay data. Its original checksum continues to identify the complete historical package.

## Original files and local catalog

The local source archive is `%USERPROFILE%\source\omega_codex_archives\u0\genesis-714b18feb4bf.zip`. Its [receipt](source_receipt.json) gives the full checksum and the three catalog feed hashes. Use `sources.py --archive PATH` before the subcommand on a different machine. The ZIP contains its own `SOURCE_INVENTORY.json` with every file’s original path, size and SHA-256, empty directory names and the upstream junction target. In total it preserves 642 lab files, five idea files and 27 code files, including model attempts, compiler logs, the original checker and the complete catalog feeds. The external `C:\grh-lean` checkout was referenced by a junction and stays at its own location. Historical paths inside saved logs identify the original run.

For name or full-text lookup, `sources.py catalog` uses the archived query and the local Omega PostgreSQL connection. Its source, internal and external feeds were complete and matched the archived bytes. Vector lookup uses the original pinned encoder and checks the database’s model identifier first. At migration the 851 sample rows were labeled `BAAI/bge-small-en-v1.5`; the original encoder requests a revision of `Qdrant/bge-small-en-v1.5-onnx-Q`. A comparison binding those identifiers to compatible embeddings is still owed. The source archive also retains the old release, discovery and reconstruction tools with their original environmental dependencies.

The source receipt identifies the original Lean module by its path inside the external archive. The [U1 program directory](../../../../../fm/lean/U1/README.md) is the home for the separate Genesis reconstruction.
