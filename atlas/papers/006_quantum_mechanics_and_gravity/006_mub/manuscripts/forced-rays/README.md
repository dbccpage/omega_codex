# Forced rays at the six-dimensional Fourier pair

Jeremy H. Carroll’s [two-page proof](mub-forced-cap-two-page-proof.pdf) gives a minimum eight-ray witness at the standard Fourier pair and one phase box that works on four Cárdenes Wuttig–Tindall seed regions. The [eight-page edition](paper-with-mub.pdf) opens with the Omega Codex editorial page, followed by Carroll’s proof and the five-page [ISP paper by Claude (Anthropic)](../../../rsabreak/isp-hilbert-spaces/paper.pdf).

| Reference pairs | What the witness retains | How to check it |
| --- | --- | --- |
| Coordinate and Fourier bases | Eight rays meet all 16 completing bases. Every squared overlap within the set stays away from 1/6. Eight disjoint completions give the lower bound. | [Exact Fourier replay](../../verification/kits/fourier-eight-rays/README.md) · [Grassl, Theorem 2, p. 6](https://arxiv.org/pdf/quant-ph/0406175v2#page=6) |
| CWT seeds 2312, 2343, 2206 and 1912 | Every completing basis hits the same closed box. The squared overlap of any two rays there is at least 1289456281/7169347584 > 1/6. | [Four-seed graph audit and whole-seed replay](../../verification/kits/seed-2312-fixed-cap/README.md) |

The [five-seed paper and reproducible local replacements](local-replacement/README.md) add seed 1923. Both whole-ball edge checkers find zero six-cliques in each of the five exterior graphs. Three additional color certificates use the original atlas bin streams for the same balls.

## How far the witness travels

Near Fourier, the strict overlap gap protects open ray balls of radius 1/128 in projective chord distance. Compactness gives an open neighborhood of **reference bases** to which the hitting property extends. A numerical radius for this fixed eight-ray witness remains open. The four seed regions have explicit bounds on the pinned whole-seed enclosure terms. CWT give a computer-assisted proof of $N(6)=3$ using a global atlas. Carroll’s remaining task is to show which ray regions certify each piece and which of the existing local quartet tests they replace. [Fugu and Astra proof tasks](proof-tasks.md) · [CWT global proof](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/PROOF.md)

The near-Fourier tile gives an explicit neighborhood for a two-product witness, including the center at a=b=0 and the entrywise collar. The radius for forcing the original fixed set of eight Fourier-ray neighborhoods remains a separate problem. [Two-product theorem and continuous replay](local-replacement/region-pairs/README.md)

## Rebuild the eight pages

Run `python build.py` from this directory with pdfLaTeX and Python with pypdf (replayed with 6.21.4). It typesets the [editorial page](witnesses.tex) and assembles the three documents. In a detached MUB checkout, pass `--isp-paper /path/to/paper.pdf` to select the [pinned Anthropic PDF](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf). [ISP license](../../../rsabreak/isp-hilbert-spaces/LICENSE) · [ISP notice](../../../rsabreak/isp-hilbert-spaces/NOTICE)
