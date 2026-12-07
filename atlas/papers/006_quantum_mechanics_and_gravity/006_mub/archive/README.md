# Source archive for the unified MUB paper

The [manifest](source_manifest.tsv) accounts for every original path in the four source trees at revision `c5735d7fd1d9e916c67e27203b0d4b987fafcd92`. It contains the original path, program, Git blob, SHA-256, size, number of paths with identical bytes, and any direct file link from the working paper, ledger, change log or system review. The pinned original trees are the byte-exact archive. The working edition consolidates the first two trees and the repeated dimension-ten packet. The export below reads the original Git objects at the recorded revision. [Source trees at the recorded revision](https://github.com/dbccpage/omega_codex/tree/c5735d7fd1d9e916c67e27203b0d4b987fafcd92/experiments/noah_invariant_systems_mub)

A row marked `evidence input` identifies an exact source path consumed by a native fixture or covered by the verified 28-payload December manifest. A row marked `archive` retains material for which these checks found neither an explicit input nor a direct file link. A program-level citation or DOI can still depend on it. The editorial handoff calls for recording that use explicitly, naming the contributor, section and rationale as the paper is revised. Identical bytes at two paths retain both provenance records. Attribution and licensing travel with the original files and deposits.

To create an independent offline archive, run the following at the repository root. It exports all four trees, including directly cited sources for context, and reopens the ZIP to verify every original file against its SHA-256. The deposited family-minimum ZIP is a 184,784,045-byte Git LFS object. The offline export requires its real bytes. Use a hydrated checkout, the local Git LFS object store, or pass `--lfs-object PATH` to a verified local copy. The manifest records both the Git pointer’s blob ID and the payload SHA-256.

```sh
python3 experiments/mub_derivations/inventory/build.py --archive-zip mub-source-archive.zip
```

The two subsequently supplied classification papers have their own [versioned reading editions, original PDF hashes, licenses and evidence index](../../product_paper_ripper/mub6_classification/1_README.md). The working synthesis and its verification source travel separately from this archive of original inputs. An omitted source discovered during subsequent research should receive a pinned path or deposited copy, a reason for omission and a reference from the change log.

## Reconstruct a frozen edition from this checkout

Run `python3 -B experiments/mub_derivations/inventory/check_decomposition_bijection.py` to verify the M5 dispositions and the original PIN manifest. Hydrate `kits/one-equator-three-axes/kits/family-minimum.zip` first. Add `--reconstruct NEW_DIRECTORY --edition pin` or `--edition m5` to write the chosen edition. The output directory must be new. The M5 edition includes the original relative symlinks. The PIN edition contains both copies of the original June sources with their exact line endings. The checker uses the files in this collection and works outside a Git checkout.
