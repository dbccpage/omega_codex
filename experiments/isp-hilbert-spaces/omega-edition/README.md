# Which witness survives the projection?

[Read the eight-page edition](paper-with-mub.pdf). Page 1 relates the orbit-depth corollary of the ISP theorem to witness transport for MUB(6). Pages 2–3 reproduce Jeremy Carroll’s [two-page forced-ray proof](mub-forced-cap-two-page-proof.pdf). Pages 4–8 reproduce [the ISP paper by Claude (Anthropic)](../paper.pdf). The accompanying [Lean development](../README.md) formalizes the ISP result.

At the standard Fourier pair, eight rays suffice to meet all 16 completions while keeping every mutual squared overlap different from 1/6. Eight disjoint completions make eight minimal. The strict gap and compactness give a neighborhood of the Fourier pair with no explicit radius. The count of 48 rays, the classification into 16 bases and the maximality of all 16 triples come from Markus Grassl, *On SIC-POVMs and MUBs in Dimension 6*, Theorem 2, p. 6 (version 2, 25 May 2009). [Grassl’s reference paper](https://arxiv.org/pdf/quant-ph/0406175v2#page=6) · [Björck sequence, equations 22–23](https://arxiv.org/pdf/quant-ph/0610216#page=12)

On the Cárdenes Wuttig–Tindall whole-seed enclosure terms, the box with half-widths (15,16,29,13,11) covers seeds 2312, 2343, 2206 and 1912. Rebuilding seed 1912 from the pinned atlas gave 44,913 bins. Changing the second half-width from 15 to 16 raised the inside count from 1,674 to 1,716. The outside graph went from 1,461 six-cliques to zero. The 1,461 had exactly one common vertex, number 1021. The enlarged box contains the earlier certified boxes and retains the squared overlap bound 1289456281/7169347584 > 1/6. The little-endian packed adjacency SHA-256 is f745205c988e5cea4b1d9fcd2738462fd6514b26a7ae342c0c24979f1686b80c for the old graph and b655ad35dcb9f5b90faa9525d1f233f7ebb73965c2ba4d7848d2a60081d2f113 for the widened graph. [Original kit and the first three seeds](https://github.com/dbccpage/omega_codex/tree/c87014885f19b9dc58bb6dc002e092697d6e3e0a/experiments/mub_derivations/kits/seed-2312-fixed-cap) · [CWT’s separate global proof and its inputs](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/PROOF.md)

Run the following in this directory with Python, SymPy, pypdf and pdfLaTeX. The first command checks the bases, the minimum transversal, the exact overlap spectrum and the parity obstruction. Grassl’s Theorem 2 supplies exhaustiveness. The second typesets [the editorial page](witnesses.tex) and assembles the three documents.

~~~sh
python check_fourier.py
python build.py
~~~

For the seed-1912 replay, use the kit at the revision above and the CWT checkout at ab10f340db18562797139a8e8cd2abc72aaf9fb4. Install the kit’s pinned NumPy, SciPy and python-flint versions. The script runs the original guarded cover and clustering code for each box, then counts the six-cliques of each graph exactly.

~~~sh
python check_1912.py /path/to/NoFourMUBS /path/to/seed-2312-fixed-cap
~~~
