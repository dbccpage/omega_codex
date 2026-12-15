# A uniform rational gap in dimension six

The [mathematical proof](proof.md) gives $\eta=10^{-6379\cdot9^{156}}$ and a witness procedure with the original basis and column indices. The proof uses the first three bases and one column of the fourth. It uses the known order-three symmetry of exact triples and Sun’s single-ray obstruction for a clock-invariant triple. The quantitative step bounds the positive minimum of an integer residual by hand. It does not use a theorem excluding an exact quartet.

**Omega rule.** Identify the obstruction, remove it with the available structure, and enlarge the structure only when a witness shows why that is necessary. Here one ray suffices to express the obstruction. Positivity alone gives no numerical bound without more information. For example, $x^2+(mx-1)^2$ is positive on $[-1,1]$, but its minimum there is $1/(1+m^2)$ for every positive integer $m$. The extra quantitative input in our construction is the explicit coefficient bound, which bounds the height of a polynomial with the minimum as a root.

## What Lean proves

For a degree-at-most-eight integer polynomial of coefficient absolute sum strictly below $10^9$, strict positivity on the 156-dimensional cube supplies the height bound. For the MUB residual, `q6_global_gap_witness_of_clock` derives this positivity from the two fields of `ExactTripleClockTerms` and returns original basis and column indices. On the published terms this gives $\eta=10^{-6379\cdot9^{156}}$. An independent proof can use the exact zero characterization: a zero would give a mutually unbiased triple and one further unbiased unit vector. Excluding a fourth basis directly is another sufficient route. [Zero characterization](../../implementation/lean4/QuantGapReduction.lean) · [Height proof](../../implementation/lean4/QuantGapHeightProof.lean) · [Witness](../../implementation/lean4/QuantGapWitness.lean)

The preserved [Sun draft](../../implementation/lean4/SunTheorem82.lean) contains intermediate lemmas. Its introduction names `sun_thm82_proved`, but the source contains no declaration of that name. It also defines clock terms separately from [the active module](../../implementation/lean4/QuantGapTriples.lean). It is outside the default build. The [local transfer theorem](../../implementation/lean4/DeltaBandTransfer.lean) takes a region certificate and a global landing hypothesis for its global conclusion. Its concrete check covers one phase corner on the reflected tile for $0\leq\delta\leq1/144$.

## Proof obligations and prompts

The active [program DAG](../../paper/dag/derivations_dag.json) records these nodes, terms and proof dependencies. The existing local cover route has its own obligations.

| Node | Task |
| --- | --- |
| Q6-REDUCE | [Reduce the domain and audit labels](prompts/01_reduction.md). Keep 126 probabilities and bound the residual degree and coefficient sum. |
| Q6-TRIPLES | [Audit the dimension-six source input](prompts/02_triple_agreement.md). Read the symmetry coverage and single-ray result separately. [Review the Fourier bridge](prompts/07_clock_bridge_review.md). |
| Q6-HEIGHT | [Prove a positive-polynomial floor](prompts/03_effective_cube.md). Cover all cube faces, including vertices and degenerate critical points. |
| Q6-SYMMETRY | [Seek a shorter mathematical route](prompts/04_shorter_geometry.md). A proof that every exact triple has the specified order-three symmetry would replace the imported symmetry coverage. |
| Q6-BOUND | [Audit the assembled argument](prompts/06_synthesis.md). Check which implications use published results and which inequalities supply explicit slack. |
| Q6-WITNESS | [Audit the witness procedure](prompts/05_witness_audit.md). Check strictness and termination on exact or certified input. |

## Model runs

Every attempt has a receipt with the provider, requested seat, prompt and request digests, and the observed status. Any returned final text is saved alongside it. Model answers are proposals and audits. The [proof](proof.md) is the mathematical argument.

| Prompt | Model | Recorded outcome |
| --- | --- | --- |
| 07_clock_bridge_review | openai/gpt-oss-120b | Returned text · [Answer](model_records/clock-review/07_clock_bridge_review-groq/answer.md) · [Receipt](model_records/clock-review/07_clock_bridge_review-groq/receipt.json) |
| 01_reduction | openai/gpt-oss-120b | Returned text · [Answer](model_records/groq-review/01_reduction-groq/answer.md) · [Receipt](model_records/groq-review/01_reduction-groq/receipt.json) |
| 05_witness_audit | openai/gpt-oss-120b | Returned text · [Answer](model_records/groq-review/05_witness_audit-groq/answer.md) · [Receipt](model_records/groq-review/05_witness_audit-groq/receipt.json) |
| 06_synthesis | openai/gpt-oss-120b | Returned text · [Answer](model_records/groq-review/06_synthesis-groq/answer.md) · [Receipt](model_records/groq-review/06_synthesis-groq/receipt.json) |
| 01_reduction | moonshotai/kimi-k3.1-pro | Incomplete · [Receipt](model_records/independent-review/01_reduction-kimi/receipt.json) |
| 06_synthesis | moonshotai/kimi-k3.1-pro | HTTP 503 · [Receipt](model_records/independent-review/06_synthesis-kimi/receipt.json) |
| 03_effective_cube | gpt-6.2-astra (max) | Incomplete · [Answer](model_records/initial/03_effective_cube-astra/answer.md) · [Receipt](model_records/initial/03_effective_cube-astra/receipt.json) |
| 04_shorter_geometry | fugu-ultra-v2.0 | Rate limited · [Receipt](model_records/initial/04_shorter_geometry-fugu/receipt.json) |
| 05_witness_audit | nvidia/nemotron-3-ultra-550b-a55b | Incomplete · [Receipt](model_records/initial/05_witness_audit-nemotron/receipt.json) |
| 04_shorter_geometry | deepseek/deepseek-v4.1-flash-1017 | HTTP 402 · [Receipt](model_records/routed-review/04_shorter_geometry-deepseek/receipt.json) |
| 05_witness_audit | deepseek/deepseek-v4.1-flash-1017 | HTTP 402 · [Receipt](model_records/routed-review/05_witness_audit-deepseek/receipt.json) |
| 06_synthesis | anthropic/claude-sonnet-5.5 | HTTP 402 · [Receipt](model_records/routed-review/06_synthesis-sonnet_router/receipt.json) |
| 06_synthesis | claude-sonnet-5-5 | Insufficient API credit · [Receipt](model_records/sonnet-review/06_synthesis-sonnet/receipt.json) |
| 02_triple_agreement | gpt-6.2-astra (max) | Incomplete · [Receipt](model_records/source-and-geometry/02_triple_agreement-astra/receipt.json) |
| 04_shorter_geometry | nvidia/nemotron-3-ultra-550b-a55b | Incomplete · [Receipt](model_records/source-and-geometry/04_shorter_geometry-nemotron/receipt.json) |

Astra’s algebra response gives an independent face and coefficient bound using a fixed number of denominator-clearing rounds. The repo proof uses direct evaluation of reduced monomials to avoid needing a quotient-basis theorem. Astra's signed-coefficient example is a useful negative control, since evaluating a polynomial at one point cannot replace the absolute coefficient sum required in the determinant bound.

The model audit raised two errors in the determinant argument that the displayed construction already handles. Frozen coordinates are substituted before imposing the free-coordinate critical equations, and the coefficient of $z^q$ is visibly $t^{Tq}$. Dividing by the largest common power of $t$ leaves a nonzero specialization. The same audit's apparent boundary counterexample therefore does not apply. One can already see the distinction in $1+(x-2)^2+(3y-1)^2$ on the square. The minimum is on $x=1$. The derivative in $y$ vanishes and the derivative in $x$ does not.

Two other answers proposed much larger gaps. The Welch-bound argument asserts an unsupported positive residual and treats an interval meeting the outside of the strip as a certificate. A valid witness requires the entire interval to lie outside. The clock review used exact triple symmetry for approximate triples and assigned a numerical bound to Sun’s Theorem 8.2 that it does not state. Neither numerical claim is used. [Determinant audit](model_records/groq-review/06_synthesis-groq/answer.md) · [Witness audit](model_records/groq-review/05_witness_audit-groq/answer.md) · [Clock review](model_records/clock-review/07_clock_bridge_review-groq/answer.md)

## Run a seat

From the repository root, use Python with `openai`, `anthropic`, and `python-dotenv` installed, and point the runner at your private credential file and a fresh output directory. It issues each selected request once. Use a new output path to record a new attempt.

~~~powershell
python -B atlas/papers/006_quantum_mechanics_and_gravity/006_mub/research/quantitative-gap/run_swarm.py --env-file /path/to/.env --run-dir /path/to/new/run astra:03_effective_cube groq:05_witness_audit
~~~

The existing classification results and their certificate scope are documented by Cárdenes Wuttig–Tindall. The present work proves the quantitative implication using those source results. The remaining task for removing the computer-assisted input is a proof of the order-three symmetry of exact triples. [Triple classification and certificate scope](https://arxiv.org/html/2611.06917v1)
