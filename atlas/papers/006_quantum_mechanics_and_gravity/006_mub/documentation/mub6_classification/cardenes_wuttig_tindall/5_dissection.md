# What the 2,775 seed balls certify

Mateo Cárdenes Wuttig and Joseph Tindall, *Using topology to reveal all mutually unbiased bases in dimension six*, uploaded PDF dated 5 November 2026. [Full Markdown text](3_paper.md) · [Typeset edition](https://arxiv.org/pdf/2611.06917v1)

**Verdict.** The paper gives two routes to the exclusion of four complex bases. One classifies every triplet, identifies a Fourier pair in each class and uses the earlier Fourier-pair nonextension theorem. The other searches for the two additional bases directly on an interval-certified cover. Only the first route supplies the classification needed for Noah’s statement about *all* agreement floors. We reproduced a geometric invariant exactly on the two exceptional matrices and audited the complete list of reported seed verdicts. The global enclosure and leaf verifications remain external inputs to our synthesis. [Theorem 3 and the two routes](https://arxiv.org/pdf/2611.06917v1#page=6) · [Pinned verification release](https://github.com/JoeyT1994/NoFourMUBS/releases/tag/tc-verification-2026-11-04)

## Can the four-phase test tell the exceptions apart?

The first basis can be taken as the identity. A second basis then supplies a complex Hadamard matrix. After row and column dephasing, a three-by-three corner has four free phases. Theorem 1 constructs the matched completion on strict seeds and finds a representative for every class outside Fourier and Tao. Theorem 2 proves connectedness after removing Tao. For a finite cover to follow in the verifier, the local enclosures, coverage of boundaries and the separate Fourier neighborhood must all be supplied. Connectedness by itself supplies none of those numerical radii. [Theorems 1 and 2](https://arxiv.org/pdf/2611.06917v1#page=4) · [Methods](https://arxiv.org/pdf/2611.06917v1#page=7)

We evaluated the printed corner invariant $R$ on every choice of three rows and three columns of the Fourier and Tao matrices. There are $\binom63^2=400$ corners per matrix. Products and squared norms were computed with integers in $\mathbb Z[e^{i\pi/3}]$.

| Matrix | Exact values of $R$ |
| --- | --- |
| Fourier $F_6$ | All 400 corners give zero. |
| Tao | 40 corners give zero and 360 give 243. |

A zero in **one** corner cannot identify the Fourier class. A strictly positive corner also occurs on Tao. These examples show why Proposition S.5 quantifies over *all* corners and why the completion labels in Theorem 1 matter. This test witnesses the two concrete matrices. The classification of arbitrary order-six matrices still uses the general proof. [Proposition S.5](https://arxiv.org/pdf/2611.06917v1#page=18) · [Exact review calculation](../8_checks.py)

## Which cases actually closed?

The tagged release lists exactly one closed row for every integer seed ID from 0 through 2,774. Of those, 2,373 are whole-ball native cases and 402 use subdivision trees. **Four rows have restricted scope**: 1035, 1217, 1622 and 2705. They classify triples for which the selected transition minimizes the paper’s score. Lemma S.1 allows the three bases to be reordered so that such a transition is selected, including ties. Treating each restricted row as an all-transitions result loses a hypothesis even though the total remains 2,775. The separate Fourier receipt reports a certified core and 383,829 required, tested and closed shell cases. The review checker rejected a duplicated seed and a mutation that widened all four scopes. [Tagged results](https://github.com/JoeyT1994/NoFourMUBS/tree/ab10f340db18562797139a8e8cd2abc72aaf9fb4/TripleClassification/results) · [Lemma S.1](https://arxiv.org/pdf/2611.06917v1#page=24) · [Proposition S.7](https://arxiv.org/pdf/2611.06917v1#page=31)

A release row identifies the per-ball certificate and reports its verdict. Checking its ID, digest field and scope does not execute its interval inequalities. The release includes over 3 GB of tree certificates, in addition to the Fourier data. The earlier development audit in the same repository covers only 28 reported rows and expressly marks its all-cell claim unestablished. Consulting the tagged final table resolves the apparent conflict. A useful Rust port would verify one original ball by its digest, including its terminal inequalities, and then show that an enlarged or missing child interval fails the same test. [Development audit](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/theorems/TC_triple_classification/results/input_audit.json) · [Final certification guide](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/TripleClassification/README.md)

A subsequent local replay closed all 16 leaves of seed 2312 with scope `all`. Halving one leaf radius and updating its record hashes caused the same verifier to reopen the tree at that leaf. [Reproduction and receipt](../1_README.md#replay-seed-2312)

## What reaches Lean?

In the direct quartet test, two additional bases need twelve distinct labels. Each group of six must be pairwise orthogonal and **all 36 cross pairs** must be unbiased. Finding or excluding a single six-clique answers a different question. Around Fourier, the paper uses a separate exclusion. Tao already fails to extend to a triplet. The repository documents the Lean statement `no_four_mubs_seed (C : EdgeAtlasCertificate) : ¬ FourMUBs`. The finite atlas is an argument to that theorem. The upstream axiom report names `propext`, `Classical.choice` and `Quot.sound`. We inspected the tagged source and status and did not rebuild this external Lean project. [Proposition S.6](https://arxiv.org/pdf/2611.06917v1#page=20) · [Upstream statement and verification terms](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/README.md)
