# Reviewing the two classifications of complex MUB triplets in dimension six

Noah Erlwein's agreement calculation gives a floor for each member of a named family and a separate isolated triple. Passing to **every** complex triplet requires a classification. The two uploaded papers supply independent routes to that step. This review follows their respective arguments down to the finite records used in each, and identifies a result in Jaswal's paper that explicitly credits Jeremy Carroll's repository. [Synthesis](../../noah_invariant_systems_mub/paper.md) · [Review of Erlwein's paper](../one_equator_three_axes/1_README.md)

| Uploaded paper | Read the paper | Read the review |
| --- | --- | --- |
| Manvir Jaswal, *Triplets of mutually unbiased bases in dimension six*, 6 November 2026, 75 pages | [Full page-by-page Markdown](jaswal/3_paper.md) · [Typeset edition](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf) | [Clocks, the survivor partition and the credited two-circulant proof](jaswal/5_dissection.md) |
| Mateo Cárdenes Wuttig and Joseph Tindall, *Using topology to reveal all mutually unbiased bases in dimension six*, 5 November 2026, 34 pages | [Full Markdown with figures and supplement](cardenes_wuttig_tindall/3_paper.md) · [Typeset edition](https://arxiv.org/pdf/2611.06917v1) | [Four-phase reconstruction, seed coverage and the separate quartet test](cardenes_wuttig_tindall/5_dissection.md) |

The [claim graph](2_dag.json) covers 14 steps that carry these two conclusions and records their terms, dependences and page spans. For the attribution, go directly to [Jaswal, p. 58](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=58), [reference 8, p. 73](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=73) and [Carroll's surviving Omega Codex proof](https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/mub6/documentation/theorem_two_circulant_parity_pairing.md).

## Editions and evidence

| Item | Origin and verification |
| --- | --- |
| Jaswal manuscript | Uploaded PDF SHA-256 `3bf535cb3fbbdd18bd3ba7bcd9bf2b87ca9866e29850f0f24c9dd9eb38e51165` matches the versioned deposit. Each Markdown page preserves the non-whitespace text in the corresponding PDF extraction. The typeset page is linked for signs, fractional powers and overbars. |
| Cárdenes Wuttig–Tindall manuscript | Uploaded PDF SHA-256 `2937fd8fd16e4db5c9d93ad9e6889edb4a6b9dbdf3bb2a2e9f0ee7c3f4d5f69b` matches arXiv v1. The reading edition uses its corresponding math markup, including 1,875 math elements, three figures, and the supplementary proofs. The 82 citation numbers were matched to the printed bibliography destinations in the uploaded PDF. [Versioned arXiv source and formats](https://arxiv.org/abs/2611.06917v1) |
| Jaswal's nine survivor and assembly lists | Seven files in `assembly/lists/` and two in `two-circulant/lists/`, taken from the small-data ZIP of the versioned deposit. Only those members were retained, with their original bytes and member paths in the [review bundle](evidence/jaswal-assembly-lists.zip). The deposit identifies its license as CC BY 4.0. The author’s `assembly/sets_check.py` (SHA-256 `a57bddf92931bb5033b36800b04595ca3fe3b81a5c1d7db1dff756f006bc9791`) and our independent implementation each passed on the nine lists. [Deposited instructions and data](https://zenodo.org/records/23991125) |
| Seed-ball and Fourier records | At revision `ab10f340db18562797139a8e8cd2abc72aaf9fb4` the original `balls.tsv`, `summary.json` and `fourier_shell_replay_20261104.json` in `TripleClassification/results/` supply the retained [ball index](evidence/balls.tsv), [seed summary](evidence/seed-summary.json) and [Fourier receipt](evidence/fourier-shell.json). Their SHA-256 digests are in the claim graph. The review checked the index and receipt. The large interval trees remain in the upstream release. [Tagged source](https://github.com/JoeyT1994/NoFourMUBS/tree/ab10f340db18562797139a8e8cd2abc72aaf9fb4/TripleClassification/results) |

Jaswal’s manuscript and accompanying lists are distributed under CC BY 4.0. This edition converts the PDF to page-linked Markdown and selects nine lists. Cárdenes Wuttig and Tindall's arXiv v1 lists CC BY 4.0. Its Markdown edition reflows the mathematics, links the bibliography, and reproduces the three figures and supplement. The linked deposits identify each author and the corresponding original. [Jaswal manuscript](https://zenodo.org/records/23991331) · [Jaswal data](https://zenodo.org/records/23991125) · [Topology manuscript](https://arxiv.org/abs/2611.06917v1) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Reproduce the dissection checks

From the repository root, Python 3.11 or newer can run the check with only the standard library. Supplying the original PDF files with `--jaswal-pdf PATH --topology-pdf PATH` additionally checks the editions.

```sh
python -B experiments/product_paper_ripper/mub6_classification/8_checks.py --selftest
```

This compares the exact 1,565 survivor IDs with a disjoint union of four groups, audits all 2,775 seed IDs including the four restricted scopes, reads the separate 383,829-cell Fourier-shell result, and evaluates the printed invariant on each of 400 corners of both exceptional matrices. Three altered inputs exercise the failure paths. An index row and a digest identify the original interval certificate. The original neighborhood enclosures, leaf inequalities and termination arguments remain dependencies of the papers' global theorems.
