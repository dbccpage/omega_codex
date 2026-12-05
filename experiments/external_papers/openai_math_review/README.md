# OpenAI math collection for Omega research

Reviewed against `openai/math` revision `3344da59991ed94f9ba711217b29c1d760badfa6`. The [upstream overview](upstream-overview.tex) and [README](upstream-README.md) accompany twelve selected papers. [Source paths and SHA-256 checksums](sources.json) identify every copy. The source repository carries [Apache 2.0 terms](upstream-LICENSE).

These are research leads, with claims attributed to their authors. OpenAI describes the collection as manuscripts at different stages of verification and says some unformalized results could contain issues. This intake checked source identity and readability. It did not replay proofs or assess the papers' formalization.

| Omega research | Selected sources | Stated scope and next question |
| --- | --- | --- |
| MUB(6) | [Maximum number of bases](papers/266-01.pdf), [Fourier certificates](papers/266-02.pdf) | The first claims exclusion of four bases with a certified computation under stated machine and compiler conditions. Compare its coverage and hypotheses with the existing four-seed and Fourier witness kits. |
| GRH and zeros | [Quasi-Riemann hypothesis](papers/003-01.pdf) | Claims a zero-free region to the right of real part 7/8 for Dirichlet L-functions. Compare the region and hypotheses with the mirror-displacement construction. |
| SAT and computation | [ETH](papers/378-01.pdf) | Claims a deterministic subexponential counting algorithm for fixed-width CNF. Trace its formula encoding and total time against the archive's SAT cost model. |
| Circuit and tensor limits | [Permanent lower bound](papers/108-01.pdf), [Tensor spectrum](papers/379-01.pdf), [Quantum parity](papers/274-01.pdf) | The first studies border determinantal complexity over the complex numbers. The last studies parity under a specified constant-depth quantum circuit model. Compare the precise representations and resource measures before transferring a lower bound. |
| Factoring | [Quantum factoring](papers/279-01.pdf), [Polynomial factorization over prime fields](papers/142-01.pdf) | The former claims exact quantum factoring with a fixed finite gate set. The latter concerns polynomials over prime fields. Map each input, machine and runtime to the questions in `experiments/rsabreak`. |
| Fermionic computation | [Binary nuclear charges](papers/275-01.pdf), [Unit nuclear charges](papers/275-02.pdf) | These claim QMA-hardness for specified continuum Coulomb energy approximation problems. Compare their promise gaps and encodings with the fermion-sign research question. |
| Quantum observations | [Unitary synthesis from a Boolean oracle](papers/283-01.pdf) | The stated circuit uses a target-dependent oracle. Compare what the oracle retains and its construction cost with the project's observation and witness questions. |

The overview lists companion papers beyond this selection. It also links supporting material in the upstream preprint directories. Omega's existing [OpenAI mathematics inventory](../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/sources/openai_math_documents.json) records 248 `lean/docs` documents at the same revision.
