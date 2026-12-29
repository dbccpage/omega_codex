# Source and retrieval record

The two specified OpenAI vector stores were queried live using the same three searches in each store, with a maximum of four returned chunks per search. Repeated chunks from one file count as a single source. Three selected files were then read through the vector-store file content endpoint. All three reads returned complete text in one page. No model synthesis was used for retrieval.

| Search | Question used at retrieval |
| --- | --- |
| Ring | Projection Obstruction for Factorized States Ising ring graph state stabilizer two qubit marginals minimax cycle defect |
| Circuit | graph states stabilizer reduced density matrices graph cut rank Bell phase quadratic Boolean path sum Hadamard quantum circuits |
| Continuation | projection descent constant on fibers future preservation causal cuts foliation local observable algebra Tomonaga Schwinger |

| Store and file | How it was used | SHA-256 of returned text |
| --- | --- | --- |
| [Store 002](https://platform.openai.com/storage/vector_stores/vs_6aff20e304608191aae6483eab1d590b) · `file-VbNy32EpzPjJUxeQv18QCH` | *Projection Obstruction for Factorized States*, edition 6.9.26. The returned text matched the current archived manuscript byte-for-byte (UTF-8). Checked the sign convention, the cycle cochain and the product minimax task against §§7.8–7.9 and Theorem 7.12. [Archived manuscript](../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) | `b8db11154f00ff0a867a53f06cf05849f6c1933693af0c8854d3e555187bfa68` |
| [Store 002](https://platform.openai.com/storage/vector_stores/vs_6aff20e304608191aae6483eab1d590b) · `file-FgUTRAnLh9NNy6GxuS4EGj` | The edition description identified the ring and the observable family. Its indexed source hash was `7209a90438f51261a142a5be186df7877c4971473f3484d56d69f51677cc9bdb`. The returned text includes a repository header. [Description](../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/docs/descriptions.md) | `9087345d93285b5ecf363fb1c5ce064e3b49b8b4d3dda30e5159bffef74cf217` |
| [Store 001](https://platform.openai.com/storage/vector_stores/vs_6afe8c5b70008191b26eb42c46186f49) · `file-R3wdQBMWjXkTP87QBGPh7W` | TFQ-0611 located the minimax task. Its indexed source hash was `256f97b1a14b3b533962489ee7f7372d6718c34dea0e2aa9d3a71ecf1c1d6a94`. The two cited Lean declarations concern a PR-box CHSH parameter. The five-cycle evidence in this experiment comes from our direct matrix and stabilizer calculations. [Catalogue record](../../../dag/derivations/03_finite_obstruction/tfq_0611_po000_graph_state_minimax_visibility_gap.md) · [Cited Lean module](../../../lean4/ProjectionObstruction/Presheaf/SheafContextuality.lean) | `4fc3dd71f33e36fb48cfd4a7a900cfbcc6b0266c8baf56cef218136d16ce26a7` |

Returned-text hashes use the UTF-8 text blocks in endpoint order joined by a single line feed. The two records with repository metadata identify snapshot `591be97e7832fdd69ca10eff9d95fe0559487361`. The current repository files were compared at `3fac0ce7a0a41a508b6717367b1e49b7b0176ad9`. The attachment supplied the research question and proposed tests.

Hein, Eisert and Briegel develop graph-state stabilizers and graph cuts. Dawson and collaborators give the Boolean-polynomial circuit construction. Tomonaga and Haag–Kastler provide the historical field-theory context for the open extension. [Graph states](https://arxiv.org/abs/quant-ph/0307130) · [Circuit polynomials](https://arxiv.org/abs/quant-ph/0408129) · [Hypersurface evolution](https://doi.org/10.1143/PTP.1.27) · [Observable algebras](https://doi.org/10.1063/1.1704187)
