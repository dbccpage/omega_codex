# External Search and Provenance Receipt: 2026 Perplexity P=NP Query and Oct–Nov 2026 Complexity Claims

- **AuthorityEffect:** None.
- **Retrieval Window:** `2026-11-23` local (`2026-11-24T00:47Z`–`00:52Z`)
- **Tool:** `search_web` (public web index via Google Vertex AI grounding summaries and domain labels; no unindexed, private, or paywalled content inspected)
- **Target Obligation:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN` — remains `OPEN`)

## 1. Executive Summary

Exhaustive web searches on `2026-11-23` found **no public announcement, preprint, code repository, or proof attempt by Perplexity AI (the company) claiming to resolve or attack `P = NP`**. Public activity in Oct–Nov 2026 splits into three distinct, verifiable threads: (1) the live Lean 4 multi-agent project `pequalnp.com` (Nov 2026, Amichai Mantinband and Lior), (2) OpenAI's `"Perplexity and Intelligence"` essay on language-model log-perplexity scaling (`2026-11-22`, Jakub Pachocki), and (3) OpenAI and Anthropic's Oct 2026 subexponential `3-SAT` / `#k-SAT` Exponential Time Hypothesis (ETH) refutation preprints (`anthropics/formal-math`, still uncertified by independent review). None of these artifacts resolves `OWE-51` or alters any node in `dag/derivation_dag.json`.

## 2. Negative Perplexity AI Search Receipt (Queries Q1–Q13)

| Query ID | Exact `search_web` Query | Observed Result and Surfaced Domains | Status |
|---|---|---|---|
| `Q1` | `Perplexity "P=NP" OR "P = NP" 2026` | Returned that `P vs NP` remains unsolved at Clay Mathematics Institute; highlighted Oct 2026 OpenAI/Anthropic ETH claims and AI agent swarms (`kingy.ai`, `techcrunch.com`, `openai.com`, `computationalcomplexity.org`, `reddit.com`). | No Perplexity AI `P=NP` artifact |
| `Q2` | `Perplexity AI "P vs NP" OR "P!=NP" 2026` | Returned `P vs NP` unsolved as of Nov 2026; summarized Oct 2026 ETH papers (`ransomnews.com`, `mindstudio.ai`, `forklog.com`, `reddit.com`). | No Perplexity AI `P=NP` artifact |
| `Q3` | `Perplexity math "P=NP" November 2026` | Returned Nov 2026 landscape: Oct 2026 ETH claims, Emanuele Viola Nov 2026 *BLOG@CACM* essay, live agent swarms (`ycombinator.com`, `explainx.ai`, `openai.com`). | No Perplexity AI `P=NP` artifact |
| `Q4` | `"Perplexity" "P = NP" arxiv OR github OR blog 2026` | Surfaced `pequalnp.com` on Hacker News (`ycombinator.com`), fall 2026 AI proof commentary (`explainx.ai`), and unrelated `arxiv.org` conditional hardness papers. | No Perplexity AI `P=NP` artifact |
| `Q5` | `Aravind Srinivas Perplexity "P=NP" OR "P vs NP" 2026` | Confirmed Srinivas's ML/RL background and Perplexity AI CEO role; distinguished the LM perplexity metric from Perplexity AI; zero `P=NP` claim. | No Perplexity AI `P=NP` artifact |
| `Q6` | `site:perplexity.ai/hub OR site:perplexity.ai/blog 2026 math OR "P=NP" OR "complexity"` | **Negative domain receipt:** no 2026 article found on `perplexity.ai/hub` or `perplexity.ai/blog` addressing `P=NP` or complexity theory (noted Perplexity Computer as a multi-model workflow product). | Negative receipt |
| `Q7` | `"Perplexity" "P=NP" "solving" OR "attempt" 2026 -openai -"log-perplexity"` | **Negative receipt:** search returned `no summary returned from GenerateContent` once OpenAI and `"log-perplexity"` were excluded. | Negative receipt |
| `Q8` | `"Perplexity" "November 23, 2026" OR "Nov 23, 2026" OR "November 22, 2026"` | Surfaced two distinct items: (1) OpenAI Chief Scientist Jakub Pachocki's `"Perplexity and Intelligence"` (`2026-11-22`, with TechCrunch warning readers not to confuse log-perplexity with Perplexity AI), and (2) Perplexity AI Nov 16–23, 2026 enterprise orchestration/API guides (`perplexity.ai`). | Disambiguated |
| `Q9` | `"Perplexity AI" ("P=NP" OR "P = NP" OR "P vs NP" OR "P vs. NP")` | Returned general explanations of `P vs NP` and how users query Perplexity AI as an answer engine. | No Perplexity AI `P=NP` artifact |
| `Q10` | `"perplexity" "p=np" site:x.com OR site:twitter.com` | **Negative domain receipt:** no indexed posts matched `'perplexity'`, `'p=np'`, and `x.com` / `twitter.com`. | Negative receipt |
| `Q11` | `site:github.com "perplexity" ("P=NP" OR "P vs NP" OR "P = NP") 2026` | **Negative domain receipt:** no 2026 `github.com` repository matched `'perplexity'` as a core component of a `P=NP` effort. | Negative receipt |
| `Q12` | `site:arxiv.org "perplexity" ("P=NP" OR "P vs NP" OR "P = NP") 2026` | **Negative domain receipt:** only unrelated ML papers mentioning LM perplexity alongside standard conditional bounds, plus older withdrawn preprints (`arXiv:2405.08051`). | Negative receipt |
| `Q13` | `site:zenodo.org OR site:osf.io "perplexity" ("P=NP" OR "P vs NP") 2026` | Returned unrelated March/July 2026 Zenodo preprints; zero Perplexity AI `P=NP` artifacts. | Negative receipt |

## 3. Disambiguation of Oct–Nov 2026 Public Developments

### 3.1 OpenAI `"Perplexity and Intelligence"` (`2026-11-22`, Jakub Pachocki)

- **What it is:** A blog/policy essay by OpenAI Chief Scientist Jakub Pachocki (`2026-11-22`) discussing language-model cross-entropy **log-perplexity** scaling and safety/capability governance.
- **Why it is distinct:** TechCrunch explicitly cautioned against conflating the information-theoretic perplexity metric in OpenAI's post with Perplexity AI. It makes no claim regarding `P = NP` or complexity-class separations (`OWE-51`).

### 3.2 `pequalnp.com` (Nov 2026, Amichai Mantinband and Lior): Lean-Agent Contrast

- **What was observed (`Q14`, 6 queries on `pequalnp.com`):** Launched in Nov 2026 by Amichai (Amichai Mantinband) and Lior (with *Brilliant*), [pequalnp.com](https://pequalnp.com) runs a live multi-agent LLM fleet (Claude Opus / Fable) paired with a **Lean 4** formal checker across Circuit Lower Bounds, Proof Complexity, Geometric Complexity Theory, Meta-Complexity, and `P = NP` algorithm search. It maintains a **"Barrier Desk"** screening candidates against Relativization (Baker–Gill–Solovay 1975), Natural Proofs (Razborov–Rudich 1994), and Algebrization (Aaronson–Wigderson 2008), alongside a public **"Graveyard"** of refuted attempts.
- **Status:** No resolved proof of `P = NP` or `P != NP`.
- **Methodological contrast with Omega Codex:** `pequalnp.com` uses Lean 4 as an automated judge and heuristic barrier desk for candidate search. By contrast, Omega Codex's `29_computation/` and `witnessed_difference_erasure/` derivations mechanize concrete structural results directly on stated terms: constructive Baker–Gill–Solovay separation (`DER-44987`, `OracleTapeBGS`, `¬ OraclePEqualsNP bgsOracle`), cost-model independence (`DER-44981`, `DER-44985`), and finite lower bounds on `CountDeriv` and expander reversal (`DER-44983`, `DER-44984`, `DER-44988`, `DER-44989`).

### 3.3 Updated Oct 2026 OpenAI / Anthropic ETH Note (`REPORTED / UNCHECKED`)

- **Baseline in retained source:** `p_vs_np_and_eth_from_genesis.md` (§5.2–5.4, dated `2026-10-27`, consolidated `2026-11-05`) already documents OpenAI's `2026-10-25`/`2026-10-26` ETH refutation announcement (manuscript `2026-10-16`, Lean `2026-10-17`, [OpenAI announcement](https://openai.com/index/building-scientific-understanding-with-academic-communities/)) and `cslib-community/complexitylib` [issue 1226](https://github.com/cslib-community/complexitylib/issues/1226), quoting the deterministic `#k-SAT` bound $C(L+1)^d 2^{A n (\log\log(n+16))^2 / \sqrt{\log(n+16)}}$ and recording three cautions: (i) declared vs. occurring variables gap, (ii) fixed clause density requirement, and (iii) absence of peer review (Lean checks the formal statement, not its match to the intended complexity statement).
- **Nov 2026 update (`Q15`, 3 queries):**
  - Alongside OpenAI's preprint (*"The Exponential Time Hypothesis is False"*, `2026-10-26`), Anthropic released a parallel preprint (*"A $2^{o(n)}$ Time Algorithm for 3-SAT"*) with Lean 4 files in `github.com/anthropics/formal-math` (`eth/Challenge.lean`, `eth/Solution.lean`). Discovery is pinned to `2026-10-16`, with reported crossover sizes $\ge 10^{108}$.
  - The independent review panel (Russell Impagliazzo, Ramamohan Paturi, Ryan Williams) stated explicitly that participation *"should not be taken as certification of the claim"*.
  - Lance Fortnow (*Computational Complexity*) noted that OpenAI's Lean formalization checked a slightly weaker bound than its prose manuscript.
- **Impact on Omega Codex:** Both ETH preprints remain strictly **`REPORTED / UNCHECKED`** and uncompiled locally. Neither claims `P = NP`. In Omega Codex, no DAG theorem assumes ETH/SETH (`OWE-51` stays `OPEN`; `OWE-53` at `DER-16210` records ETH *"recorded and not used"*). As scoped in `p_vs_np_and_eth_from_genesis.md` §5.3–5.4, a verified bounded-density `#4-SAT` subexponential algorithm would affect only conditional counting corollaries of `DER-193` (degree-3 $\mathbb{F}_2$ signed sums $S(p)$ and linear-size Hadamard–CCZ amplitudes).

## 4. Claim Hygiene Summary (4-Part Format)

1. **What this receipt supports:** Public `search_web` queries executed on `2026-11-23` found zero announcements, preprints, or code repositories from Perplexity AI regarding `P = NP`; Oct–Nov 2026 public artifacts consist of `pequalnp.com` (an uncompleted Lean-checked multi-agent harness), OpenAI's `"Perplexity and Intelligence"` log-perplexity post (`2026-11-22`), and the uncertified Oct 2026 OpenAI/Anthropic ETH preprints (`anthropics/formal-math`, `eth/`), none of which resolves `OWE-51` or modifies any node in `dag/derivation_dag.json`.
2. **What this receipt does not support:** It does not establish that Perplexity AI lacks private or unindexed internal work, does not certify or refute the Oct 2026 OpenAI/Anthropic ETH preprints (no external Lean repo was cloned or built here), and does not settle `OWE-51` or `OWE-53`.
3. **Narrowest defensible claim:** Public web searches up to `2026-11-23` find no Perplexity AI `P = NP` proof artifact; the only computationally adjacent 2026 external claims remain the uncertified Oct 2026 ETH preprints already scoped as `REPORTED / UNCHECKED` in `p_vs_np_and_eth_from_genesis.md` §5.2–5.4 (relevant only conditionally to `DER-193` signed-sum counting, leaving `OWE-51` open).
4. **Next tests needed:** (a) If a primary Perplexity AI or `pequalnp.com` proof artifact is published later, inspect its raw Lean/code bytes directly and audit specification fidelity against `StandardTapeClasses` (`DER-16233`); (b) inside Omega Codex, mechanize the collapsing-oracle half (`OraclePEqualsNP A`) of `OracleTapeBGS` (`DER-44987`) and formalize natural-proofs / algebrization checks as concrete computational barriers.

---

## 5. Live Inspection Addendum (`2026-11-24`): `pequalnp.com`, `brilliant-hq/pequalnp-proofs`, and the Wild Lean 4 Radar

Following the `2026-11-23` web-search pass above, direct browser inspection of [pequalnp.com](https://pequalnp.com) and direct read-only GitHub API inspection on `2026-11-24` (`07:15Z`–`07:26Z`) resolved the repository provenance, license, and concrete Lean 4 artifacts:

- **Live `pequalnp.com` & [`brilliant-hq/pequalnp-proofs`](https://github.com/brilliant-hq/pequalnp-proofs) (`Apache-2.0`, Lean `4.36.0` + Mathlib `fc4f59e577`, pushed `2026-11-24T07:15:00Z`):**
  - At inspection (`hour 19 of day 2`, launched `2026-11-22`), the dashboard reported `1,477` of `2,676` lemmas checked (`275` in `library`, `949` in `meta_complexity`, `144` in `gct`, `80` in `proof_complexity`, `29` in `circuit_lower_bounds`, `0` public in `p_eq_np_search`), `10` refuted entries in `/graveyard`, and **`P vs NP` still open** (all headline targets remain open conjectures).
  - Direct inspection of `lean/PEqualNP/` confirmed concrete Apache-2.0 Lean 4 modules across `Defs/` (`Classes`, `Oracle`, `AffinePlane`, `HeptadCover`, `Expanders`, `Peelable`, `ProofComplexity*`, `Search{CP,RUP,SoS}`, `Gct`, `SyntacticMultilinear`), `Library` (`120` files: Cook–Levin `L-lib-031`, 3-SAT `L-lib-032`, Ladner `L-lib-019`, Algebrization query evasion `L-lib-063`–`077`, Natural Proofs `L-lib-035`/`074`/`086`/`087`), `ProofComplexity` (`73`), `Gct` (`102`), `MetaComplexity` (`120`), and `CircuitLowerBounds` (`29`).
  - **Direct source findings:** `Defs/Oracle.lean` uses Mathlib `Turing.FinTM2` with `open Classical in noncomputable def OracleTM2.step`, and `Library/Helpers/QueryEvasion.lean` (`L-lib-063`, Aaronson–Wigderson 2009 Lemma 4.3) relies on Mathlib `MvPolynomial`, `Module.finrank`, and `classical`. The site's `/how` page notes explicitly that kernel checking does not establish equivalence to textbook informal definitions.
  - **Constructive core reconstruction in Omega Codex:** Inspired by `L-lib-063` (`QueryEvasion.lean`, `Apache-2.0`), Omega Codex now reconstructs Aaronson–Wigderson Lemma 4.3 independently in zero-Mathlib, choice-free Lean `4.33.0` via structural row elimination (`FromU0ToComputation.AlgebrizationQueryEvasion`, `73` theorems, `23` zero-axiom `[]`, `[propext, Quot.sound]`).
- **Six-repository Wild Lean 4 Radar & Rust ecosystem catalog:** Verified GitHub metadata, SPDX licenses, and module trees across `brilliant-hq/pequalnp-proofs`, `cslib-community/cslib-frontier` (`Apache-2.0`, superseding `complexitylib`), `leanprover/cslib` (`Apache-2.0`), `leanprover-community/physlib` (`Apache-2.0`, absorbing `Timeroot/Lean-QuantumInfo` `MIT`), `google-deepmind/formal-quantum-computation` (`Apache-2.0`), `inQWIRE/LeanQuantum` (`MIT`), and `anthropics/formal-math` (`Apache-2.0`), plus pure-Rust mathematical/verification crates (`egglog`, `ordeal`, `dashu`, `rustsat`, `lophat`, `tensor4all-rs`, `good_lp`), are cataloged in [`atlas/external_lean_sources.md`](../../../../atlas/external_lean_sources.md).

