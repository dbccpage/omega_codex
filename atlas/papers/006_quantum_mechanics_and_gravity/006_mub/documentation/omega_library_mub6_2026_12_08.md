# omega_library search for the dimension-six MUB question

**AuthorityEffect** `None`

Query run against local PostgreSQL database `omega_codex`, schema `omega_library`, through `omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_v2.search`. That function fuses lexical search with the pgvector semantic search on `embedding_hnsw` (BAAI/bge-small-en-v1.5 halfvec). The query asked whether the maximum number of mutually unbiased bases in complex dimension six is 3 and what remains of the quartet obstruction. Twelve fused hits returned. A card that states \(N(6)=3\) is cited here and does not become a local unconditional proof.

| Call number | Title | Span | Lines |
| --- | --- | --- | --- |
| 00.00.00.017634 | The maximum number of mutually unbiased bases in dimension six | 17634:0 | 1–46 |
| 00.00.00.022364 | The maximum number of mutually unbiased bases in dimension six | 22364:0 | 1–46 |
| 16.02.01.016572 | The Maximum Number of Mutually Unbiased Bases in Dimension Six | 16572:0 | 1–67 |
| 00.00.00.022369 | The Maximum Number of Mutually Unbiased Bases in Dimension Six | 22369:0 | 1–67 |
| 00.00.00.016370 | quant-ph/0406175 catalog card | 16370:14 | 788–887 |
| 00.00.00.017537 | Triplets of mutually unbiased bases in dimension six | 17537:0 | 1–44 |
| 00.00.00.022356 | Triplets of mutually unbiased bases in dimension six | 22356:0 | 1–44 |
| 00.00.00.017146 | On SIC-POVMs and MUBs in Dimension 6 | 17146:14 | 823–898 |
| 00.00.00.017580 | The maximum number of mutually unbiased bases in dimension six (openai/math family 266) | 17580:0 | 1–37 |
| 00.00.00.022361 | OpenAI 2026 maximum-number note (family 266) | 22361:0 | 1–37 |
| 00.00.00.017537 | Triplets of mutually unbiased bases in dimension six | 17537:6 | 263–295 |
| 00.00.00.022356 | Triplets of mutually unbiased bases in dimension six | 22356:6 | 263–295 |

The OpenAI cards and the Jaswal triplet cards are the nearest neighbors. Both state a maximum of three. The derivation graph already keeps the OpenAI bound imported and the Jaswal route deferred. The quant-ph/0406175 span and the SIC/MUB span are adjacent constructions, not a quartet certificate for every ordered basis in \(\mathbb{C}^6\).
