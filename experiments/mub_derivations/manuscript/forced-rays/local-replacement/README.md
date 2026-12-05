# Forced phase regions for six-dimensional mutually unbiased bases

[Read the six-page paper](paper.pdf) · [LaTeX source](paper.tex) · [All differing edges on seed 1923](data/1923-edge-differences.tsv)

**Statement.** For each of Cárdenes Wuttig and Tindall’s original seed balls 1912, 1923, 2206, 2312 and 2343, every completing orthonormal basis hits the same explicit phase box in the stated chart. Any two rays in its enclosing box have squared overlap at least 25/144. Two completions therefore cannot be mutually unbiased. A five-color certificate additionally replaces the original local Stage C test on the direct input bins for 2206, 2312 and 2343.

**Terms.** The continuous statements rely on CWT’s initial exhaustive ray-bin enclosure for each indicated ball, its gauge, and its rounding analysis. The total phase of a ray is irrelevant. Transport by a row monomial moves the cap and both bases together. None of these checks assumes that a completing basis exists. [CWT proof and source at ab10f340](https://github.com/JoeyT1994/NoFourMUBS/tree/ab10f340db18562797139a8e8cd2abc72aaf9fb4)

**What the paper replaces.** The five-color checks use no clique enumeration, possible-unbiased graph or second-order edge tests on the three direct bin streams. The five whole-ball checks use the tighter normal-form enclosure and exhaustive exterior graphs. The two sets of bin counts are deliberately reported with their producer. Completion of the global forced-ray method, comparison against all earlier proof costs and priority of the construction are open.

**Two Fourier–Diţă tiles.** Two products of label regions cover every candidate pairing on each of the reflected and near-Fourier tiles, including the closed entrywise collar of 3/2000. Their squared-overlap gaps are strictly greater than 1/40 and 1/64. Six signature cases and square-root-free triangle bounds certify both gaps. A four-dimensional projected replay covers each original tile. The 1/200 Fourier-centered box extends the near result to the collared square $[-1/2048,1/2048]^2$. A finite obstruction shows two products are necessary for the refined graph on each set of labels. Both full-cube traversals passed. [Two-page note, exact bounds and replay commands](region-pairs/README.md)

## Portable replay

From this folder run the following commands with Python 3.12 or later. These checks use only the Python standard library, including under optimized mode.

~~~sh
python -B -O verify.py
python -B -O graphs.py
python -B -O fourier_tile.py
python -B -O test_certificates.py
~~~

The first command rechecks the raw direct bins, their exterior labels and all 1,098,641 monochromatic comparisons. There are five class indices per palette. The stored color arrays total 5,048 bytes. Each bin record contains five odd uint8 coordinates modulo 192. The owners are little-endian uint16 indices, one per exterior bin in input order. A label’s center is its first assigned bin. The SHA-256 digests in [the direct manifest](data/results.json) refer to the uncompressed input bytes.

The second command rechecks every stored adjacency row, symmetry, digest and absence of a six-clique for both edge tests at each cut. Each graph represents *possible* orthogonality. [Whole-ball graph and bin inventory](data/normal-form.json)

The third command reads the pinned Fourier–Diţă tile. It enumerates all 310 six-cliques, checks all candidate pairs and exhibits three cliques for which all 216 choices of representatives contain a possibly-unbiased pair. These results concern the original saved graph. The separate phase-difference replay removes 320 possible-unbiased edges on the reflected tile and 633 on the near-Fourier tile. Comparing the full lists confirms that all 12 and 310 six-cliques survive. [Continuous coverage and local exclusions](region-pairs/README.md)

The last command supplies rejection tests for straddling bins, invalid ownership or coloring, duplicate midpoints, altered hashes, orthogonal rays with one color, an overlarge label, self-loops, asymmetric rows and planted cliques.

## Upstream replay

Check out [NoFourMUBS](https://github.com/JoeyT1994/NoFourMUBS) at the revision below. The two regenerators were run with NumPy 2.2.6, SciPy 1.17.0 and python-flint 0.9.0. CWT uses Python assertions. Use ordinary Python for these commands.

~~~sh
git clone https://github.com/JoeyT1994/NoFourMUBS.git
git -C NoFourMUBS checkout --detach ab10f340db18562797139a8e8cd2abc72aaf9fb4
python -m pip install numpy==2.2.6 scipy==1.17.0 python-flint==0.9.0
python -B normal_form.py NoFourMUBS
python -B upstream.py NoFourMUBS 2312 2206 2343 --baseline
~~~

The normal-form run replays both graph constructions and matches every entry in the seed 1923 edge-difference table, including both centers. At width 15 the integer graph retains 281 additional edges. At width 16 it retains 282. A difference in label numbers across widths carries no geometric meaning. During the review the regenerated 45,379-midpoint array matched the Windows NPY byte for byte, SHA-256 fe0aa3df67c85deb7493af3bf68a69f299177dba6d82caf62a488c87a010a61a.

The direct run regenerates each entire original bin stream. Its optional baseline runs the original Stage C solver on the same prepared arguments and compares counts with CWT’s recorded results. Without the baseline the replacement does not read its verdict. Two timings per direct seed appear in the paper. They include generation of the surviving bins and exclude common enclosure preparation and discovery.

## Lean

Use Lean 4.33.0. Only Std is required.

~~~sh
python -B check_lean.py --lean lean
~~~

The runner authenticates all nine raw streams against `data/results.json` before invoking Lean. The integer audit reconstructs the three label covers and checks the monochromatic comparisons. It rejects repeated bin midpoints. The negative controls change the seed 2312 coloring and replace bin 34 with a second copy of bin 4. The old three counters stayed invariant under the latter change. [Executable audit](CheckColors.lean) · [Runner](check_lean.py)

`ForcedRay.crossGapOfCliques` gives the two cross indices for candidate cliques of any size on the stated cover and gap terms. Lean reports `propext`, `Classical.choice` and `Quot.sound`. The paired-region exclusion uses no axiom dependencies. The actual ray estimates and the imported triple classification are supplied separately. [Proofs](ForcedRay.lean) · [Full-family theorem and replay](fourier-witness.md)

## Provenance

Jeremy H. Carroll supplied the five-seed replay and the common enclosing-box argument. The phase-table and integer graph routines in integer_edges.py and the Windows path normalization in portable_binding.py come from that replay. The independent Stage C comparison uses the CWT code and coverage, distributed under the [CWT MIT license](CWT-LICENSE). The Fourier–Diţă fixture comes from Omega Codex’s [mub_n6_cover fixture at the reviewed revision](https://github.com/dbccpage/omega_codex/blob/c4ab577e0b439645a0b7fcb53dab04fa0c7441f6/code/rust/math/mub_n6_cover/tests/fixtures/dita_fourier_tile.json) and its crate’s [Apache 2.0 terms](TILE-LICENSE). Fugu Ultra v2.0 and Astra 6.2 assisted with research and certificate discovery. Acceptance is determined by the supplied checks. Prior work and the scope of the five-seed contribution are cited in the paper.

The PDF was built twice with pdfLaTeX using paper.tex. The package is a private research draft.
