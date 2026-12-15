# R2 — Generative mathematical compression

Central question: can a collection of declarations be represented by a smaller collection of generators?

Keep these apart: storage compression, expression compression, proof-term compression, theorem-family compression, and mathematical abstraction.

For a corpus L = {L_1, ..., L_n}, a candidate is B = (G, Theta, C, R) with Decode(B, i) equivalent to L_i. You must say what the equivalence is. Cost delta is Cost(L) - Cost(B), and Cost(B) includes generators, substitutions, adapters, certificates, and residuals. Fewer visible declarations is not, by itself, compression.

The packet's four-module Ball account (172 declarations, 567,793 raw bytes, 284,716 packed bytes, 49.85%) is storage compression of exported records. It is not a generator theorem. Verified mathematical equivalences in the estate run were 0.

Required experiment, on paper: choose one family named in the packet (report and fiber decoders, or `SameProfile`). Propose a generator, the typed substitutions, the reconstruction obligation, what is preserved, the residual, a cost account, and a counterexample to an overly coarse abstraction. If you write Python or Lean, mark it as unexecuted.

Do not claim minimality.
