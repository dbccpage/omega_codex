# Prior art for a fixed-ray-cap exclusion in dimension six

Research audit for Jeremy H. Carroll, 4 December 2026. The comparison target
is the five-seed replay in the accompanying workspace. The mathematical
question is whether one closed region of rays must meet every completing basis
for a reference pair throughout a parameter domain, while every pair of rays
in the region has squared overlap separated from 1/6.

## Findings that affect the manuscript

**Jaswal explicitly credits Carroll with a mathematical proposition.** On page
58 of *Triplets of mutually unbiased bases in dimension six*, Manvir Jaswal
identifies the statement and proof of Proposition 9.12(b) as having been
posted by `dbccpage` on 18 October 2026. Jeremy H. Carroll identifies that
account as his. Reference 8 on page 73 gives the repository, commit
`eb88d0892bd5501c7065a1dab39eede2b657f1ca`, and proof directory. The
author-hosted PDF and the version-1 Zenodo PDF matched byte for byte.
[Proposition and attribution, p. 58][jas58] · [Reference 8, p. 73][jas73]

The identity applies to the block matrix with rows of blocks `(A,B)` and
`(B*,-A*)`, for circulant three-by-three blocks with unit-modulus entries. The
column character sums for the balanced exponents `(1,1,1,-1,-1,-1)` and three
times that vector vanish for **every permutation**, for the matrix and its
transpose. There are 20 distinct placements of the three plus signs. Jaswal
uses this family identity alongside the Fourier-family computation in
Proposition 9.12 to obtain part (c) for triples with a clock symmetry. His
classification then extends the conclusion to all triples. On the same page he
credits `mio-qwq/math` for the earlier identity-permutation case, dated 8
October. The historical Carroll URL returned HTTP 404 during this search. The
Omega archive preserves the parity-pairing proof and the authenticated GitHub
blob matched the local Git object `229449cb2c6eed0b51f73549005804c81574e9ca`.
[Preserved Carroll proof][carroll] · [Jaswal, pp. 58–59][jas58]

**The candidate contribution of the present work is a common geometric witness
across five whole seed balls.** OpenAI already used phase-bin covers and two
compatibility graphs. Jaswal already used a single six-clique calculation. The
search found no external source exhibiting the same specified cap as a
transversal for all five seed balls 2312, 2343, 2206, 1912 and 1923. Omega's
earlier work supplies the three-ball and four-ball predecessors. A search
result of this kind supports a scoped comparison; priority beyond the searched
literature remains open. [OpenAI, §6][oai] · [Jaswal, §4][jas18] ·
[Three-ball predecessor][three] · [Four-ball predecessor][four]

## What the cap changes

For a fixed admissible matrix H, a completing basis consists of six orthogonal
flat rays unbiased to H. The earlier direct graph test seeks two such
six-cliques, with all 36 cross-pairs potentially unbiased. For a closed cap K
there are two separate obligations. First, every such completing basis at H
meets K. Second, every pair in the full product K × K misses squared overlap
1/6. Applying the first statement to each basis at the **same H** supplies the
two rays needed by the second. A graph that excludes six mutually orthogonal
rays after wholly contained bins are removed proves the first obligation. The
second obligation is a statement about continuous regions, including their
boundaries. [OpenAI, Eq. (6.24) and Lemma 6.8][oai] ·
[CWT Stage C, C3–C5][stage]

For all five seeds the saved replay tested center (128, 14, 0, 126, 114) and
half-widths (15, 16, 29, 13, 11) in units of 1/192 turn, with first phase
fixed. The larger half-widths (16, 16, 32, 16, 16) inherit the hit by
inclusion. Four relative phases then have magnitude at most 60 degrees and the
fifth at most 120 degrees. The real part of the unnormalized six-term inner
product is at least 1 + 4 cos(60°) + cos(120°) = 5/2. Squared overlap is at
least 25/144, compared with 24/144 for unbiasedness. The artifact records the
CWT enclosure and initial bin cover used by the replay. This audit inspected
its receipt. [Five-seed replay][five-local]

## The closest comparisons

1. **Fourier pair and Fourier family.** Grassl treated the standard/Fourier
   pair. Bengtsson and coauthors describe its 48 dephased candidate vectors
   and 16 completing bases. Brierley and Weigert used algebraic methods on
   specified reference matrices. Jaming, Matolcsi, Móra, Szöllősi and Weiner
   proved for the full two-parameter Fourier family that the pair cannot
   extend to four, using discretization and exhaustive tests (Theorem 1.4 and
   §3). Jaming, Matolcsi and Móra also set out a general discretization
   program. A new local proof can be compared with these by domain, vector
   enclosure and actual combinatorial test. [Grassl][grassl] ·
   [Bengtsson et al.][bengtsson] · [Brierley and Weigert][bw] ·
   [Jaming et al.][pauli] · [Discretization program][jmm]
2. **OpenAI, 24 September 2026.** The global proof covers Hadamard matrices in
   phase coordinates, encloses possible rays, constructs
   possible-orthogonality and possible-unbiasedness graphs, and excludes two
   six-cliques joined by all 36 cross edges. Lemma 6.8 justifies the
   exhaustive search for Eq. (6.24). The written global result is
   computer-assisted under stated binary64/compiler conditions. The release's
   Lean family-size theorem gives an upper bound of five. These are different
   verification scopes. [Global preprint and verification][oai] ·
   [Lean scope][oailean]
3. **Jaswal, October 2026.** The October 13 author page and the October 21 v2
   deposit document an independently implemented run of the OpenAI approach.
   Section 3.7 and Appendix B describe the local two-clique search. The paper
   and its programs/data have separate DOIs. An independence or
   verification-cost comparison should include this implementation.
   [Author's page][jasoct] · [v2 paper][jasv2] ·
   [v2 programs and data][jasdata]
4. **Cárdenes Wuttig and Tindall, November 2026.** The attached paper
   classifies triples and also gives a direct exclusion independent of that
   classification. Page 6 and Supplementary Proposition S.6 describe the
   direct local graph test. The topology and transfer certificates cover 2,775
   seed balls and the Fourier chart; Tao is handled separately. A spherical
   cap in their boundary-transfer proof lives in the **reference-matrix
   parameter space**. The cap tested here lives in the **space of candidate
   rays**. Omitting this distinction would obscure both the dependence and the
   difference. The upstream rounding correction changes its binary64 error
   analysis and reports unchanged rejections. [Attached edition][cwt] ·
   [Phase cover][cover] · [Direct exclusion][direct] ·
   [Rounding correction][round]
5. **Jaswal, November 2026, and Sun, October 2026.** Jaswal §4 uses one
   orthogonality six-clique to test for a third basis and retains bins whose
   clusters participate in some six-clique. Sun's Proposition 3.6 gives an
   exact physical-ray graph for a finite candidate set and cross-overlap tests
   for companion bases. These are the closest mathematical reasons to avoid
   claiming the first one-clique test or graph formulation. The extra
   statement in the cap method is that every candidate basis must meet one
   explicitly described, product-separated region. [Jaswal, pp. 18–19][jas18]
   · [Sun][sun]
6. **Hulls, transversals and restricted families.** The September anonymous
   Szöllősi-family candidate supplies phase hulls, full-region bounds,
   explicit boundary handling and a graph test (Theorem 7). Its theorem is
   family-scoped; its global corollary invokes a classification conjecture.
   Graph transversals are standard combinatorics. Here the hyperedges to be
   hit are the six-vertex completion candidates and the extra requirement is a
   continuous product bound on the hitting region.
   [Szöllősi-family deposit][anon] · [Graph transversal variants][trans]
7. **Different strength of obstruction.** McNulty and Weigert rule out an
   additional unbiased vector for specified product triples. Matolcsi and
   Weiner give a hand-checkable Fourier-family obstruction to a *complete*
   system of seven. Yang and coauthors give a separate certificate against
   seven. Gribling–Polak and Mortimer develop optimization formulations. None
   of these statements equates the one-cap property with global exclusion. The
   MMVW conjectures and the recent classifications give the comparison when a
   reader asks how much can already be deduced from a classification theorem.
   [Product triples][product] · [Delsarte bound][delsarte] ·
   [Seven-basis certificate][seven] · [Polynomial methods][sdp] ·
   [Commuting polynomial formulation][mort] · [MMVW][mmvw]

## Other priority and verification leads

Jeremy H. Carroll's August deposit already records exact finite exclusions on
a specified region of a candidate five-torus and explicitly credits Noah
Erlwein's earlier fourth-vector wall. Erlwein's December edition studies
collision probabilities for a fixed triple or a family of triples. A minimum
over one state's measurement statistics is a different quantity from the
minimum pair overlap on K × K. The December 3 RMS deposit likewise studies
specified product families. Preserve these distinctions when describing the
contribution of each author. [Carroll's August deposit][wall] · [Erlwein][erl]
· [December RMS work][rms]

The search also found a public reproduction of OpenAI's search, a scoped Lean
interface for CWT's triple classification, and a Karlsson-family research
repository with a proof-status ledger. They are relevant to checker design and
to verifying what a demonstration actually covers. Versioned receipts support
stronger attribution than a repository title. An older Zenodo title under
Chris Pompetzki also surfaced. Zenodo returned HTTP 410 and a tombstone, so
the work could not be assessed for its method.
[Independent reproduction][rerun] · [Lean interface][yanglean] ·
[Karlsson project][crooks] · [Zenodo record][tomb]

## Search record and limits

The search used the 34-page attached v1 PDF, arXiv, Crossref, DataCite/Zenodo,
OpenAlex, Semantic Scholar, targeted web discovery, authors' sites and proof
repositories. All 82 references in the attachment were inventoried. The HTML
edition reorders them, so the CSV records **both numbering schemes**. The
McNulty–Weigert survey supplied 428 additional bibliography entries before
deduplication. The two lists overlap. Listing an entry establishes retrieval
only. The close comparisons above use named sections in original sources.
[CWT v1][cwt] · [McNulty–Weigert review][review]

The structured search returned 1,317 record appearances in 647
normalized-title groups. Multiple editions can share a title. These are search
counts, not counts of distinct proofs or papers read cover to cover.
OpenAlex's 301-result topical query was paged to its last record. Forward
chaining covered ten selected works including Grassl, the Fourier-family
paper, OpenAI, CWT and Jaswal. For CWT, OpenAlex returned four citing records
and Semantic Scholar returned three. Two arXiv topical queries returned 45 and
57 records, and a November–December title refresh returned nine. DataCite
returned 48 and 132 rows in two overlapping queries. Crossref contributed its
first 100 relevance-ranked results; its unrestricted bibliographic ranking has
a long, mostly unrelated tail.

The [machine receipt](search-receipt.json) gives exact API URLs, counts,
response status and hashes. The [database results](database-hits.csv),
[title groups](title-index.csv),
[attachment references](attached-references.csv),
[survey references](survey-references.csv),
[selected web leads](../../../documentation/literature/web-leads.jsonl) and
[BibTeX bibliography](references.bib) are reusable. The local PDF SHA-256 was
`2937fd8fd16e4db5c9d93ad9e6889edb4a6b9dbdf3bb2a2e9f0ee7c3f4d5f69b`. Small
deposits, unindexed proceedings, private repositories and papers posted after
this search can escape the indexes. The absence finding is bounded by this
record.

## Wording for a manuscript today

> We exhibit a single closed region of flat rays that every completing basis
> meets on five specified whole seed balls of the Cárdenes Wuttig–Tindall
> atlas. Two rays in this region have squared overlap at least 25/144. This
> reduces quartet exclusion on those balls to one exterior orthogonality-graph
> test per ball, together with an elementary overlap bound.

For a global claim, the outstanding evidence is a verified route through every
remaining reference domain, the chart boundaries, the Fourier neighborhood and
the separate Tao orbit. For a shorter-proof claim, compare both pipelines on
identical domains. Record certificate bytes, verification time and memory, and
the geometry and bin-generation work both pipelines require. If the manuscript
claims that the cap selects rays in actually occurring bases on a particular
ball, exhibit such a basis or cite its existence there. An exterior-clique
exclusion already proves the stated implication even where no completion
occurs.

[jas58]: https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=58
[jas73]: https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=73
[carroll]: https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/mub6/documentation/theorem_two_circulant_parity_pairing.md
[oai]: https://github.com/openai/math/tree/main/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026
[jas18]: https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=18
[three]: https://github.com/dbccpage/omega_codex/pull/943
[four]: https://github.com/dbccpage/omega_codex/pull/945
[stage]: https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/atlas/STAGEC.md
[five-local]: ../mub-five-seed-replay.zip
[grassl]: https://arxiv.org/abs/quant-ph/0406175
[bengtsson]: https://doi.org/10.1063/1.2716990
[bw]: https://doi.org/10.1103/PhysRevA.79.052316
[pauli]: https://doi.org/10.1088/1751-8113/42/24/245305
[jmm]: https://doi.org/10.1007/s12095-010-0023-1
[oailean]: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/266.md
[jasoct]: https://manvirjaswal.github.io/papers/mub-dimension-6/
[jasv2]: https://zenodo.org/records/23533384
[jasdata]: https://zenodo.org/records/23533383
[cwt]: https://arxiv.org/abs/2611.06917v1
[cover]: https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/PhaseCover/README.md
[direct]: https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/QuartetExclusion/README.md
[round]: https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/QuartetExclusion/ROUNDING.md
[sun]: https://arxiv.org/abs/2610.12180
[anon]: https://zenodo.org/records/23051062
[trans]: https://doi.org/10.3390/math11153325
[product]: https://arxiv.org/abs/1203.6887
[delsarte]: https://arxiv.org/abs/1409.7194
[seven]: https://arxiv.org/abs/2611.19809
[sdp]: https://doi.org/10.22331/q-2024-04-30-1318
[mort]: https://arxiv.org/abs/2308.01879
[mmvw]: https://doi.org/10.1007/s10801-026-01506-x
[wall]: https://zenodo.org/records/21765389
[erl]: https://zenodo.org/records/24805044
[rms]: https://zenodo.org/records/24803795
[rerun]: https://github.com/maximusrufus/mub6-certified-rerun
[yanglean]: https://zenodo.org/records/24026452
[crooks]: https://github.com/gecrooks/mub6/blob/main/PROOF_SKELETON.md
[tomb]: https://zenodo.org/api/records/17918687
[review]: https://doi.org/10.22331/q-2026-04-01-2051
