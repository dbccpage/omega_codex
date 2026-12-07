# Peek-Day Ballot Resolution: GLM (`D1–D16`) & `genesis_original` Section 6

> **AuthorityEffect: None.**
> **Evidence Provenance:** `Source-Grounded Peek-Day Resolution` (checked directly against existing repository documentation and formalized theorems before wiring [combined/](README.md) into `experiments/0_u0_u1_genesis_results/dag`).
> **Scope Fence:** This ballot records side-by-side semantic resolutions across `Combined.GLM`, `Combined.GenesisOriginal`, `Combined.Cosmos`, and existing repository sources. It modifies zero source archives under `glm/`, `genesis_original/`, or `cosmos/`, leaves `experiments/0_u0_u1_genesis_results/dag/` untouched pending author confirmation of this ballot, and leaves the 10 open items in `experiments/0_u0_u1_genesis_results/dag/derivations/02_genesis_original_open/` open.

---

## 0. Peek-Day Repository Sources Inspected

| Source File | Role in Resolution |
|---|---|
| `experiments/riemann_hypo/docs/mssn_tower_arithmetic_research/README.md` | Quarantine fence for infinite towers, survivor zeta vs. classical Riemann zeta, and rejection of unconditional fixed $\Delta \in \{1, 2\}$ or fixed $|\Sigma_n|$ counts (`CURRENT_STATUS.md` remains `OPEN`). |
| `experiments/riemann_hypo/docs/mssn_tower_arithmetic_research/03_mssn_and_arithmetic.md` | Confirms `MSS-n = (\Sigma_n, R_n)` denotes **Minimum Symbol System** with adjunction $F \dashv U$ and monad $T_n = U_n \circ F_n$, separated into Layer 1 finite core vs. Layer 2/3 speculative bridges. |
| `experiments/riemann_hypo/docs/mssn_tower_arithmetic_research/mssn_infinity_and_riemann_shadow.md` | Explicitly fixes: (1) $S(n)$ is naming pressure, not alphabet size or $\dim H^1$; (2) $\mathrm{MSS}_\infty$ is a filtered diagram / ind-object; (3) survivor zeta $\neq$ tower partition zeta $\neq$ classical Riemann zeta. |
| `dag/derivations/02_genesis/genesis_proofs.md` | Establishes the finite Genesis regime model $R = (n, \mathbf{a}, I, U, Q)$ (§3.0), supply no-op & Reading L vs. Reading F (§3.1–§3.3), non-equivariant least-pair selection (§3.11), `S(n)` carrier table `(0, 1, 2, 2, 4, 5, 6, ...)` vs. $1 + g + 3g^2$ (§5.1), free commutative obligation monoid $\mathbb{N}^k$ (§5.2), and complex balancing (§5.3). |
| `experiments/0_u0_u1_genesis_results/GENESIS.md` | Maps integrated spine nodes `DER-52`, `DER-56` (`OWE-07`), `DER-360`/`DER-361`, `DER-702`/`DER-703`, and open frontier obligations `OWE-01`–`OWE-07`. |
| `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original/03_review_glyph_growth.md` | Separates item counts (`newForm`, `newInst`) from fresh glyph types: `fixed_length_glyph_floor` bounds fixed-length codes under `cap(g) = g`, whereas `a`, `aa`, `aaa` with a length reader add `0` fresh glyph types. |
| `experiments/0_u0_u1_genesis_results/dag/derivations/02_genesis_original_open/README.md` | Records the `10` open arbitration targets in `02_genesis_original_open` (`owe05_occurrence.md` reconstructed on supplied terms; the remaining `9` targets remain open). |

---

## 1. GLM Decision Ledger (`D1–D16`) Resolution Table

| ID | Topic | GLM Default | Peek-Day Repository Reality | Resolved Position for `combined/` & `dag/` Wiring | Disposition |
|---|---|---|---|---|---|
| **D1** | $S(N)$ meaning | Cumulative glyph stock at rung $N$ | Codex $S(n)$ is naming pressure (`mssn_infinity_and_riemann_shadow.md`), and `SnCarrierPfp.lean` declares `carrierCard = (0, 1, 2, 2, 4, 5, 6, ...)` differing from $1 + g + 3g^2$ (`genesis_proofs.md` §5.1). | **Flipped / Scoped.** Treat Codex $S(n)$ as naming pressure / declared carrier index; keep `Combined.GLM.Universe.S` explicitly labeled as GLM's subset-naming schedule count and never equate it with Codex $S(n)$. | Flipped (Scoped) |
| **D2** | Ground value $S(0)$ | $S(0) = 0$ | Declared $S(n)$ carrier at index $0$ is empty (`ground_carrier_empty`, `genesis_proofs.md` §3.3 & §5.1), while §3.1 retains both Reading L (`<>` supplied only, `0` items) and Reading F (`<>` recorded as inert datum `0`, `0` distinctions until instances arrive). | **Kept with dual-reading fence.** Keep $g(0) = 0$ on empty carrier `0`, while preserving Reading L vs. Reading F explicitly across bridges. | Kept |
| **D3** | Rule 1 fate | Eliminate/rename at cost `0`, lift at cost $\ge 1$; `eliminate_floor` shows cost-0 moves never empty backlog | Matches `collapsed_observation_barrier` and §3.9 pruning/renaming bounds (`genesis_proofs.md` §1.1, §3.9). | **Kept (Rev 2).** Retain Rule 1 explicit (`eliminate` cannot dissolve fiber collisions). | Kept |
| **D4** | Backlog law $U(N)$ | $U(N) = 2^{S(N)} - S(N)$ | Codex tracks finite obligations in $\mathbb{N}^k$ (`PG-OBLIGATION-MONOID`, `genesis_proofs.md` §5.2), not a single global $2^{S(N)} - S(N)$ scalar. | **Scoped to `Combined.GLM`.** Retain `Combined.GLM.U` strictly for GLM's subset-naming schedule family; use $\mathbb{N}^k$ obligation vectors at Codex core interfaces. | Scoped |
| **D5** | Patterns ontology | Maximal $2^{S(N)}$ subset ontology | Codex regimes declare explicit finite built lists `(n, \mathbf{a}, I, U, Q)` (`genesis_proofs.md` §3.0) with finite expressions. | **Built/declared finite records at core.** Keep `2^{S(N)}` scoped to `Combined.GLM`; Codex interfaces consume explicitly built finite pattern/context tables. | Scoped |
| **D6** | `MSS-N` expansion | Maximal Self-Speak at $N$ | Repository sources (`03_mssn_and_arithmetic.md`, `mssn_infinity_and_riemann_shadow.md`) define `MSS-N` as **Minimum Symbol System** $(\Sigma_n, R_n)$. | **Flipped in cross-repo prose.** Expand `MSS-N` as **Minimum Symbol System** in shared DAG/design prose; keep `Combined.GLM.MSS` verbatim inside its namespace with an explicit nomenclature note. | Flipped |
| **D7** | Pattern-maker locus | Inside cosmology, no outside viewer | Matches finite observer families linked by `PartialTranslation` (`Coherent`, `DER-360`/`DER-361`) and "no outside viewer" in `AGENTS.md`. | **Kept / aligned with `terms`.** No external viewer; observers are indexed finite carriers connected by coherent partial maps. | Kept |
| **D8** | Glyphs representation in Lean | `Nat` indices (`Fin glyphs`) | `GenesisOriginal.Stage` parameterizes `Expr : Type v` and `glmStageToGenesis` embeds `List (Fin st.glyphs)` cleanly into `Expr : Type 0`. | **Parametric at interface.** Keep `Expr : Type v` at cross-folder interfaces (`Combined.GenesisOriginal.Stage`); retain `Fin glyphs` inside `Combined.GLM`. | Scoped |
| **D9** | Ladder extent | Countable $N \in \mathbb{N}$ vs. $\aleph_0$ limit rung | `mssn_infinity_and_riemann_shadow.md` treats $\mathrm{MSS}_\infty$ as a filtered diagram / ind-object rather than a completed limit rung. | **Finite rungs + filtered ind-object.** Core theorems stay over finite $N \in \mathbb{N}$; any $\infty$ construction is framed strictly as a filtered ind-object requiring convergence terms. | Scoped |
| **D10** | Sayings finiteness | Finite strings per rung | Matches `DER-702`/`DER-703` (`ReachCertificate.lean` finite word encodings over marks). | **Kept.** Finite strings/words only; no completed infinite sayings in core. | Kept |
| **D11** | Canonical universe schedule | Frugal $S(N)=N$ vs. greedy $S(N+1)=2^{S(N)}$ | `genesis_proofs.md` §1.1 records lifts are non-unique and require a declared selection policy; `mssn_tower_arithmetic_research/README.md` rejects any single fixed sequence as general canon. | **Selection-policy relative.** Neither frugal nor greedy is unconditional global canon; keep frugal as minimal-step baseline within GLM's family and require an explicit selection policy whenever fixing a tower. | Scoped |
| **D12** | Riemann hook (`H1/H2/H3`) | Suspended (all 3 open) pending `experiments/riemann_hypo` | `mssn_tower_arithmetic_research/README.md` & `mssn_infinity_and_riemann_shadow.md` quarantine zeta/RH bridges into Layer 3 (`survivor zeta \neq classical Riemann zeta`; `CURRENT_STATUS.md` remains `OPEN`). | **Quarantined (`H1` rejected at core).** Keep finite `GLM`/`GenesisOriginal`/`Cosmos` core strictly disjoint from Layer-3 speculative arithmetic bridges. | Quarantined |
| **D13** | `lift_cap` ($S(N+1) \le 2^{S(N)}$) | Modeling postulate of subset-naming family (`{a}` 3-way counterexample recorded) | `mssn_tower_arithmetic_research/README.md` explicitly rejects global fixed $\Delta \in \{1, 2\}$ laws; `genesis_proofs.md` §1.1 & §5.1 allow arbitrary tag/carrier lifts. | **Kept (Rev 2).** Retain `lift_cap` strictly inside `Combined.GLM.Universe`; do not import it into general Codex or `GenesisOriginal.HasCapacity`. | Kept |
| **D14** | Floor law ($+1$ glyph cost) | Separate Rule 2 postulate; diagonal does not derive it | `03_review_glyph_growth.md` isolates `HasCapacity cap` (`capacity_lower_bound_of_resolves` bounds codes under `cap(g)=g`) from fresh glyph count (`a, aa, aaa` + length reader adds `0` fresh glyph types). | **Kept (Rev 2) + review fence.** Keep diagonal separation (`unnamed saying exists`), fixed-length capacity lower bound, and zero-fresh-glyph word control strictly separated via `Combined.Bridge.glm_unbounded_list_violates_genesis_hasCapacity`. | Kept |
| **D15** | `D` vs. $U(0)$ | Separate (`Ground.D` comparison $\neq U(0) = 1$) | `genesis_proofs.md` §2.1 & §5.1 keep irreflexive `(X, D, Z)` comparisons distinct from table counts; `Combined.Bridge.genesis_diag_failure_blocks_glm_ground` preserves G05 non-reflexive countermodels. | **Kept (Rev 2).** Keep `D : X -> X -> R` strictly distinct from schedule/backlog counts. | Kept |
| **D16** | Frugality extremum | Frugality pointwise minimizes backlog (`U_min_frugal`) | Settled by checked theorem inside `Combined.GLM`. | **Settled by theorem.** Retain `Combined.GLM.U_min_frugal` untouched. | Settled |

---

## 2. `genesis_original` Section 6 Agreement Checklist (`#1–#6`)

| # | Question (`genesis_original/jeremys_insanity.md` §6) | Resolution Aligned with `dag/` & `GENESIS.md` | Impact on Future `dag/` Integration |
|---|---|---|---|
| **1** | **Stage $S(0)$ floor (`g(0)`):** $g(0)=0$ vs. $g(0)=1$ (`<>` inert mark)? | **Use $g(0) = 0$ empty carrier (`ground_carrier_empty`),** while explicitly recording both Reading L (`<>` supplied only, `0` items) and Reading F (`<>` recorded as inert datum `0`, `0` distinctions) per `genesis_proofs.md` §3.1, §3.3, §5.1. | Prevents collapsing `<>` token syntax (two characters) with a `1`-distinct-state carrier. |
| **2** | **Stage budget $E_n$ & cost metric (`addedCost`):** primitive glyph count vs. joint measure? | **Separate multi-axis cost vector:** track item count in $\mathbb{N}^k$ (`obligation_monoid`), fresh glyph types, and `HasCapacity` / framing / reader terms separately (`03_review_glyph_growth.md`, `genesis_proofs.md` §5.2). | Blocks the `03_glyph-growth` ambiguity between unary item cost and fresh glyph types. |
| **3** | **Branching vs. tie-breaking when minimal lifts tie (`Prompt 6`):** frontier vs. symmetry rule? | **Preserve bounded frontier or declare explicit selection policy; do not assume equivariant canonical tie-break** (`genesis_proofs.md` §1.1 lift non-uniqueness & §3.11 least-pair non-equivariance). | Keeps `WitnessTower` sound when distinct minimal lifts diverge at downstream stages. |
| **4** | **Context/patch indexing in `ExtensionClass`:** explicit transition actions & overlap covers (`Prompt 3`)? | **Require explicit context/cover indexing on lifted structures** (`Combined.GenesisOriginal.Carrier`, `cover_refinement_preserves_drift`, matching `DER-52` and `DER-360`). | Compatible directly with `LocalCompatibility.lean` and `FamilyRelations.lean`. |
| **5** | **What drives $N \to N+1$ (`Prompt 7`):** external arrivals vs. Cantor predicate vs. dynamic context trees? | **Keep all three stall-sensitive drivers explicit (`genesis_proofs.md` §3.15, `DER-56` / `OWE-07`)** and interpret `N -> \infty` strictly as a filtered ind-object, never as a closed completed totality (`mssn_infinity_and_riemann_shadow.md`). | Aligns ladder continuation rules with `persistent_inability` and `agent_exact_boundary`. |
| **6** | **Where pattern-makers sit:** inside $X$ or indexed observers $P_i$ with `PartialTranslation`? | **Indexed finite observer spaces $P_i$ linked by `PartialTranslation` (`Coherent`) with no outside viewer** (`DER-360`/`DER-361`, `Combined.GenesisOriginal.Coherent`). | Eliminates meta-container leakage while matching `AGENTS.md` shared-terms rules. |

---

## 3. Pre-Conditions Before Wiring `combined/` into `experiments/0_u0_u1_genesis_results/dag`

1. **Author sign-off on Tables 1–2 above** (notably the flips on `D1` and `D6`, the Layer-3 quarantine on `D12`, and the multi-axis cost/reader separation in `Section 6` `#2`).
2. **Preserve all negative & open fences when wiring `dag/`:**
   - Do not mark any of the `10` targets under `experiments/0_u0_u1_genesis_results/dag/derivations/02_genesis_original_open/` as discharged (`OWE-05` remains contingent on supplied terms; the remaining `9` targets remain open).
   - Keep `Cosmos` `KILL` / `KEEP_AS_KILL` (`G06`, `G39`, `refused_ceiling_n100`), `GenesisOriginal` countermodels (`diag_zero_failure_countermodel`, `non_transitive_blocks_quotient`), and `GLM` fences (`pow2 1 < 3`, `glm_unbounded_list_violates_genesis_hasCapacity`, `glm_lift_allows_off_image_fabrication`) explicitly linked as preserved negative bounds.
3. **Keep `AuthorityEffect: None`** across every DAG node or receipt generated from `combined/`.

---

## 4. Claim Hygiene Summary

1. **What this ballot supports:** Direct source-level reconciliation of all `16` items in GLM Part XI (`D1–D16`) and all `6` items in `genesis_original` §6 against `experiments/riemann_hypo/docs/mssn_tower_arithmetic_research/`, `dag/derivations/02_genesis/genesis_proofs.md`, `GENESIS.md`, and `03_review_glyph_growth.md`, establishing two explicit nomenclature/scope flips (`D1`, `D6`), one quarantine (`D12`), and typed scoping rules across all remaining items.
2. **What it does not support:** Discharging open obligations in `02_genesis_original_open/`, establishing Layer-3 Riemann/zeta conjectures in `experiments/riemann_hypo/`, or automatically updating `experiments/0_u0_u1_genesis_results/dag/` without author approval.
3. **Narrowest defensible claim:** Every item in `D1–D16` and `genesis_original` §6 now has a source-cited default disposition ready for author review before DAG integration.
4. **Next test needed:** Obtain user confirmation (or overrides) on this ballot, then wire `combined/` links and receipts into `experiments/0_u0_u1_genesis_results/dag/` and re-run `verify.py` / `test_combined.py`.
