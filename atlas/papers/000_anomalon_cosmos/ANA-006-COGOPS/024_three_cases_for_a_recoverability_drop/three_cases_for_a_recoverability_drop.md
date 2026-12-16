# Three cases for a deterministic recoverability drop

On a declared finite carrier, an answer on the occupied image of a report is decodable exactly when equal reports give equal answers. A total decoder off that image needs a fallback. Deterministic post-composition preserves existing split fibres, and positive replication preserves the equality kernel. For two named Boolean questions, three cases are enough for recoverable counts 2, then 1, then 0, and they are minimal for that drop.

## The drop

Let the carrier be $\{L, M, R\}$, with $q_A = (1, 0, 0)$ and $q_B = (0, 1, 0)$.

| Cut | Presentation | Recoverable questions | Count |
| --- | --- | --- | ---: |
| Intake | the band itself | $q_A$ and $q_B$ | 2 |
| Sort | $L$ fast, and $M, R$ regular | $q_A$ only | 1 |
| Sealed | one sealed class | neither | 0 |

Lane plus tab determines $q_B$ on $\{L, M, R\}$. Sealed plus tab does not, because $L$ and $M$ collide. On the declared subcarrier $\{M, R\}$, tab alone determines $q_B$.

## The bound

The task is a deterministic coarsening whose recoverable counts on these two distinct nonconstant Boolean questions fall from 2 to 1 to 0. The comparison class is finite carriers by cardinality. The cost is the number of cases in the carrier.

Cardinality 1 admits no nonconstant Boolean question. On cardinality 2, every nonconstant Boolean question has the discrete kernel, so a presentation recovers both questions or neither. Count 1 cannot occur. The source records `find_210_chain_size(1)` and `find_210_chain_size(2)` as absent, and `find_210_chain_size(3)` as present. That check is the written argument plus enumeration on sizes 1, 2, and 3. It is not a minimum for every question family.

## Left out

Publication volume can rise while recoverability falls or stays unchanged. Volume alone determines neither, and the historical causal thesis is not established. Parity does not factor through the high bit. On this carrier $q_A \wedge q_B$ is identically false. An injective report can have split rate 0 on every nonempty subcarrier. Boolean inversion is its own decoder. Those notes stay in the source paper. They are not claims of this manuscript.

[Institutional Darkening, §3](../../../../../experiments/007_institutional_darkening/paper.md) · [IDA-K01 through IDA-K04](../../../../../experiments/007_institutional_darkening/paper_claim_ledger.md) · [Cut tables](../../../../../experiments/007_institutional_darkening/lean4/InstitutionalCorrectionModel.lean)

## Supporting material

[Survey of record limits](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/TEMP/limits_of_a_verified_record_README.md).
