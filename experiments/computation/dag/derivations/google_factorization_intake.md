# Google Cogentic factorization intake

AuthorityEffect None

User-requested addition on November 26, 2026.

## Source and credit

Title — Unconditional Integer Factorization in Time L_N[1/3, O(1)].

Google Research repository revision 4a7bc8ab0bc770e71a259b7966c500496b99010a records the paper upload on November 25, 2026 at 10:21:27 UTC. The paper attributes its generation to Cogentic using Gemini 4. It credits harness authors Yang Cai, Vineet Gupta, Yanchen Jiang, Christopher Liaw, Aranyak Mehta, Grigoris Velegkas and Di Wang. Copyright 2026 Google LLC. The upstream README licenses the paper CC-BY-4.0.

The two intake revisions contain identical PDF bytes. The later README adjusts the typesetting of the complexity scale and adds Yang Cai’s Yale University affiliation. Original pinned PDF and README are retained under sources/google_integer_factorization. provenance.json records download URLs, byte counts and SHA-256 hashes. The PDF's Git blob matches 19f36b2f189ed41ec8e112b92aa9b88a96c6bd1e.

## Reading status

All 54 physical pages have been read as text, including Appendix A and the references. Each transcript was compared with a fresh extraction of its PDF page. The formulas for lattice-box sampling, conditional splitting and recursive cost were also inspected in their rendered layout on pages 30, 44 and 49. A full independent proof audit remains open.

Theorem 1.1 states a single uniform probabilistic multitape machine on binary N, exact complete prime factorization with deterministic AKS and multiplication certification, probability-one halting, expected bit-operation bound L_N[1/3,105], and workspace bound L_N[1/3,40]. These are attributed source claims.

The declared asymptotic scale is exp(c (ln N)^alpha (ln ln N)^(1-alpha)), interpreted by a limsup ratio. Input length, the numeric value N, expectation over random bits and workspace over all coin sequences need individual representation in the local cost model.

The paper cites analytic and algebraic number-theory results with effective constants and points to Proposition 2.6. It also discusses trial-division interleaving, recursive cofactor reduction and finite-threshold safety. Each needs exact proof and cost review.

## DAG placement

CMP-030 tracks the factorization review. CMP-031 tracks the new probability, randomness and expected-cost semantics needed for it. Proposed incoming edges come from universal-machine, cost-model and random-machine review obligations. Related-node links connect quantum algorithms, P and NP for task/model comparison.

## Evidence remaining

Check the imported analytic estimates and constants against their original statements. Reconstruct the conditional probability and cost bounds across the complete descent tree. Inspect the announced Lean companion when available and match exact theorem types and dependency footprints. Reconstruct finite subclaims and adversarial controls in local Rust before recording performed evidence.

## Initial declared-input ledger from pages 7–11

The machine definition charges random-bit reads, counts input/work/output cells and excludes the read-once coin tape from workspace. The uniformity and workspace claims need translation into the local cost model.

Declared algorithmic primitives include integer and modular arithmetic, LLL reduction, AKS with its errata, perfect-power extraction, rejection sampling and irreducible-polynomial sampling over F3. Each requires a specification, implementation cost and exact dependency account.

Proposition 2.6 lists prime-counting and Brun–Titchmarsh bounds, Pólya–Vinogradov, Landau–Page repulsion, the multiplicative large sieve, Stark's lemma and effective Chebotarev. These are explicit external mathematical inputs. Their cited statements, constants and hypotheses remain unverified in this local review.

Propositions 2.2–2.5 move lattice counts, smooth modular ratios, discrete-form distributions and monogenic length valuations to Appendix A proofs. Definition 2.7 and Lemma 2.8 specify dyadic parameter computation and finite-threshold behavior. Exact rounding conventions and costs need source-level reconstruction. PDF text extraction flattens exponents and indexed expressions, so visual checks remain necessary.

## How the estimator becomes a machine

| Physical pages | Construction and outstanding audit |
| --- | --- |
| 24–28 | Lemma 3.6 rejects skewed special-prime lattices and bounds exceptional conductors and bad children. On a non-skewed lattice the proposed reduced-basis sampler is exactly uniform on the box after rejection. The clean subset and its partners enter the analysis. The running algorithm checks the specified arithmetic filters. |
| 28–32 | Lemma 4.2 conditions a truncated discrete Laplace law on a congruence and selected polynomial evaluations. Inside each proposed box, each accepted lattice point has the same number of integer preimages. The implemented mixture uses rounded dyadic radii. Its distance from the target law and its timeout probability are separate estimates. Part (4) proves a bound for each fixed shift and averages over a shift law independent of the original draw. A state-dependent shift needs its own argument. |
| 32–38 | Lemmas 4.3–4.4 estimate first and second moments for a random base pair and for each allowed history of the descent. The two polynomial slices have specified conditioning and are sampled independently at this stage. The denominator and tail bounds are needed to transport expectations between the laws. |
| 38–40 | Definition 4.5 calls the same factoring procedure on candidate smoothness inputs and removes forbidden child primes. Lemma 4.6 bounds tree depth by the ladder spacing and supplies the stronger \(N^{1/10}\) bound for its recursive cofactors for sufficiently large inputs. Its backward argument weights paths by their conditional probabilities, accounts for all candidate children, and allows the procedure to return a proper divisor early. |
| 41–44 | Lemma 5.1 uses local ideal lengths, square classes and sampled quadratic characters to bound the dimension left undetected. Stark, Landau–Page and effective Chebotarev enter this step. Lemma 5.2 uses a 3-adic Newton–Hensel lift, a coefficient bound and an exact polynomial squaring test. Lemma 5.3 is the conditional sign calculation below. |
| 44–49 | Definition 6.1 checks proper divisors, certifies final primes with AKS and multiplies the answer back. The randomized search interleaves one machine transition at a time with trial division. This supplies an every-coin-tape termination argument in the source. Phases reuse space. Recursive smooth-ratio calls use inputs at most \(\lfloor\sqrt N/2\rfloor\). The expected-cost induction charges these separately from descent calls. |
| 49–54 | Appendix A gives the lattice index and dual bound, rational reconstruction from a shortest vector, counting by characters, a discrete-to-continuous convolution estimate and the monogenic-order argument. The last argument uses Dirichlet's unit theorem and Minkowski's bound. Pages 53–54 identify the cited works, including the AKS errata. |

The proof charges the two families of recursive calls differently. Its induction envelope has coefficient 104. A smooth-ratio call at size at most \(\sqrt N/2\) has leading coefficient \(104\,2^{-1/3}<82.56\) before multiplying by the number of calls. A descent call at size at most \(N^{1/10}\) has coefficient \(104\,10^{-1/3}<48.28\). The resulting displayed subtotals are 103.72 and 71.60. This locates where the factorization used in Lemma 3.5 is paid for. Independent verification still needs the trial counts, the conditional success estimates, the representation cost of the elementary subroutines, and the translations to the local tape model. [Original PDF, p. 49](../../sources/google_integer_factorization/paper.pdf#page=49)

## What the hidden square root contributes

Lemma 5.3 takes an odd modulus with \(k\ge2\) distinct prime factors. Independent, uniform units \(z_m\) supply public squares \(w_m\). A procedure using only these squares and independent coins either fails or returns a nonempty set \(T\) and a unit \(Y\) with the required product square. Condition on a successful public transcript and fix all selected roots except one. For \(Z=\prod_{m\in T}z_m\), the sign of \(ZY^{-1}\) at each odd prime-power factor ranges over the \(2^k\) CRT sign vectors with equal multiplicity. Exactly two choices give a trivial gcd, so the conditional chance of a proper factor is \(1-2^{1-k}\). The full algorithm also needs a probability of reaching such a transcript. [Cogentic, Lemma 5.3, p. 44](../../sources/google_integer_factorization/paper.pdf#page=44)

For modulus 21 and public square 1, the possible hidden unit roots are 1, 8, 13 and 20. With \(Y=1\), the four gcds are 21, 7, 3 and 1. If the public procedure can see the hidden root and always takes \(Y=Z\), the square check still passes and every gcd is 21. Giving the procedure more information destroys the independence used to justify the success estimate. This is another application of the projection question in Carroll's paper. [Projection review](projection_obstruction.md)

The local Lean proof counts mixed signs for every positive number of signs. Lean reports `Classical.choice`, `propext` and `Quot.sound` for the constant-suffix and mixed-sign counting proofs. The exhaustive modulus-21 theorem has no axiom dependencies. For modulus 21 it checks every unit multiplier and every admissible public root after conditioning on the other factors. Rust reconstructs the square fibers directly for 9, 15, 21, 45 and 105. Modulus 9 is the prime-power control, with zero proper splits. These checks cover the selected finite instances and sign count. The general CRT correspondence and the full classical expected-time theorem remain attributed to the paper on its stated terms. [Lean](../../lean/ComputationReview/BlindSquare.lean) · [Rust](../../rust/src/blind_square.rs) · [Evidence and source hashes](factor_and_fourier_evidence.json)

The separate quantum example also uses 21. There the hidden structure is a period in an exponent register, and the required readout is a Fourier amplitude. A modulus shared by the two examples supplies no translation of their resource bounds. [Quantum period-window calculation](fourier_windows.md)
