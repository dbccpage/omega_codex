# Library cards for the external papers

These twenty-two works were read from the local PostgreSQL database
`omega_codex`, schema `omega_library`, which held 10,969 works at the
export. The manifest is [catalog.json](catalog.json). Each file's
SHA-256 matched `work.byte_sha` before it was copied. `text_body`
stores overlapping word windows without line breaks, so the bytes are
the cabinet file named by `work.filename`, not a concatenation of
chunks.

A card title is the title stored on the work. It is not an Omega
result. LIB-016741 is a PDF whose stored title names an Alpöge
argument for the Riemann hypothesis. That title is the card's title.

The broader sedenion shelf, the experimental Shor report, and title
hits on mapping class groups, autocatalytic networks, and sample
compression were not copied.

| Call number | Id | Title |
| --- | --- | --- |
| 00.00.00.016370 | LIB-016370 | Grassl, arXiv quant-ph/0406175 (SIC-MUBs). The stored title is the filename label. |
| 16.02.01.016572 | LIB-016572 | The Maximum Number of Mutually Unbiased Bases in Dimension Six |
| 16.01.01.016573 | LIB-016573 | Exact Fourier Certificates for Complex Hadamard Matrices of Order Six |
| 13.01.01.016578 | LIB-016578 | Product-Projection Localization and the QAC0 Parity Lower Bound |
| 13.02.01.016580 | LIB-016580 | Exact Quantum Factoring Over a Fixed Finite Gate Set |
| 13.03.01.016581 | LIB-016581 | Polynomial-Time Unitary Synthesis from a Boolean Oracle |
| 00.00.00.016741 | LIB-016741 | The Alpöge Proof of the Riemann Hypothesis |
| 00.00.00.017146 | LIB-017146 | On SIC-POVMs and MUBs in Dimension 6 |
| 19.02.00.017434 | LIB-017434 | The geometry of sedenion zero divisors |
| 00.00.00.017505 | LIB-017505 | On the structure and zero divisors of the Cayley-Dickson sedenion algebra |
| 00.00.00.017537 | LIB-017537 | Triplets of mutually unbiased bases in dimension six |
| 00.00.00.017576 | LIB-017576 | Exact quantum factoring over a fixed finite gate set (openai/math family 279) |
| 00.00.00.017577 | LIB-017577 | Exact Fourier certificates for complex Hadamard matrices of order six (openai/math family 266) |
| 00.00.00.017578 | LIB-017578 | A quadratic bound for Jacobsthal's function (openai/math family 021) |
| 00.00.00.017579 | LIB-017579 | A torsion-free counterexample to the Kadison-Kaplansky projection conjecture (openai/math family 285) |
| 00.00.00.017580 | LIB-017580 | The maximum number of mutually unbiased bases in dimension six (openai/math family 266) |
| 00.00.00.017581 | LIB-017581 | A torsion-free group algebra that is not directly finite (openai/math family 197) |
| 00.00.00.017582 | LIB-017582 | A torsion-free group algebra with zero divisors (openai/math family 196) |
| 00.32.00.017601 | LIB-017601 | The Zero Divisors of the Cayley-Dickson Algebras over the Real Numbers |
| 00.00.00.017634 | LIB-017634 | The maximum number of mutually unbiased bases in dimension six |
| 00.33.00.017636 | LIB-017636 | Unconditional correctness of recent quantum algorithms for factoring and computing discrete logarithms |
| 03.01.00.017637 | LIB-017637 | Using topology to reveal all mutually unbiased bases in dimension six |

The files are in [cards](cards/).
