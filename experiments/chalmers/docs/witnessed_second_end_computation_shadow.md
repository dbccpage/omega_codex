# Witnessed Second-End Erasure, Grammar-vs-Charge `Terms` Independence, and the Two Fano Targets (`CS-01`)

**AuthorityEffect:** None.
**ExecutionAuthority:** NONE

**Claim Ledger Anchor:** [`CS-01`](../paper_claim_ledger.md#cs-01) (`LEAN4_CHECKED`)
**Mechanized Kernel Module:** [`../lean4/WitnessedSecondEndErasure.lean`](../lean4/WitnessedSecondEndErasure.lean) (`import Init`, `import ChalmersCore`, `5` public theorems: `3` `[]`, `1` `[propext]`, `1` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`)
**Exact Zero-Float Verifier & Receipt:** [`../code/python/witnessed_second_end_audit.py`](../code/python/witnessed_second_end_audit.py) · [`../evidence/witnessed_second_end_audit_receipt.json`](../evidence/witnessed_second_end_audit_receipt.json)

---

## 1. Operational Reformulation: A Certificate Is a Witnessed Second End

In the Witnessed Difference reconstruction of computational complexity, **a certificate is a witnessed second end**: a binary relation $R(x, y)$ pairs a primary problem instance $x$ (first end) with an explicit witness word $y$ (second end) whose size is bounded by an explicit polynomial budget $|y| \le B(|x|) = c(|x| + 1)^k$.

Rather than stating loosely that "`P` and `NP` name the same occurrences," Theorem 1 (`Chalmers.WitnessedSecondEndErasure.p_equals_np_iff_second_end_erasure`, checked in Lean `4.33.0` with **zero axioms `[]`**) states the exact operational equivalence inside any constructive `DeclaredCalculus`:

> **For a declared calculus, `P` equals `NP` precisely when erasing a polynomially bounded second end from any polynomially checkable relation leaves a relation decidable in polynomial cost.**

Formally, for any word carrier `W`, `DeclaredCalculus W` (`M`), and polynomial `Pairing M` (`P`),

$$\mathrm{PEqualsNP}(M, P) \;\Longleftrightarrow\; \forall (B : \mathrm{PolyBound})\;(R : W \to W \to \mathrm{Prop}),\; \mathrm{PolyCheckableRel}(M, P, R) \to \mathrm{InP}\bigl(M,\, \mathrm{EraseSecondEnd}(M, B, R)\bigr),$$

where $\mathrm{EraseSecondEnd}(M, B, R)(x) := \exists y : W,\; \mathrm{size}(y) \le B(\mathrm{size}(x)) \wedge R(x, y)$. Neither `propext`, `Quot.sound`, nor `Classical.choice` appears in the dependency footprint of `p_equals_np_iff_second_end_erasure`.

---

## 2. Program Grammar vs. Run Charge Under Identical Output-Length Cost

A recurring temptation in abstract complexity discussions is to treat run charge (`cost`) as the sole `Terms` parameter governing whether `PEqualsNP` holds. Theorems 2 and 3 (`fnModel_inP_and_inNP_iff_nonempty_decidablePred` and `boundedQuery_outputLength_inNP_not_inP`) hold the word carrier (`BitWord = List Bool`), the prefix-free pairing (`tpair x y = dblWord x ++ [true, false] ++ y`), and **the run charge on every run (`cost p w = (eval p w).length`, exact output length)** completely fixed across two models satisfying all four calculus and pairing structures (`DeclaredCalculus`, `PairLen`, `Pairing`, `PairTransport`):

| Model | Admitted programs (grammar) | Charge on every run | Checked result |
|---|---|---|---|
| `fnModel` | Every host function `BitWord -> BitWord` | Output length `(eval e w).length` | `InP fnModel L <-> Nonempty (DecidablePred L)` and `InNP fnModel fnPairing L <-> Nonempty (DecidablePred L)`; **`PEqualsNP fnModel fnPairing` holds** (`L_diag in InP fnModel`) |
| `bqModel diagOracle` | Finite-AST adaptive `BoundedQueryProg` (`<= queryBudget p` queries to computable `diagOracle`) | Output length `(eval p w).length` | `L_diag in InNP` (`1` query, output-length charge `<= 1`) and `L_diag notin InP` (`queryBudget p < 2^n` pigeonhole defeat on `diagInput p`); **`not PEqualsNP (bqModel diagOracle) (bqPairing diagOracle)`** |

### Two Explicit Qualifications

1. **Host-Decidability Qualification on `fnModel` (`0` `Classical.choice`):**
   In constructive Lean `4.33.0`, `fnModel` does **not** collapse arbitrary propositions into `P` without decidability, nor does it collapse distinct words (`[false] != [true]`) or opposite answers (`[] != [true]`). Theorem 2 establishes constructively (`[propext]`, zero `Classical.choice`) that for every language `L : BitWord -> Prop`, both `InP fnModel L` and `InNP fnModel fnPairing L` are equivalent to `Nonempty (DecidablePred L)`. Thus constructive membership in `fnModel` tracks host decidability without invoking Lean's classical choice principle.
2. **Independence of Program Grammar and Run Charge (Relation to PR `#526`):**
   Companion slice `lean4/Computation/CostModelIndependence.lean` (PR `#526`, `DER-44981`) separates `PEqualsNP` across the abstract `PolyTimeClasses.CostModel` structures using an adaptive bounded-query algebra `OProg` with positive syntactic step overhead (`w.length + 1`). Theorem 3 sharpens that separation directly along the grammar-vs-charge axis: even when `bqModel diagOracle` charges **exact output length** on every run—matching `fnModel` run-for-run on cost and `tpair`—supplying the second end `(x, y)` lets `.querySameLen` verify `|y| = |x|` and `diagOracle y = true` in `1` query and output-length charge `<= 1`, whereas erasing `y` leaves any `q`-query program (*task:* decide same-length witness existence `L_diag` from first end `x` alone at diagonal length $n = \mathrm{diagInputLen}(p)$; *comparison class:* all adaptive `BoundedQueryProg` programs of static query budget $q = \mathrm{queryBudget}(p) < 2^n$; *cost/score measure:* worst-case agreement with `L_diag` across binary inputs of length $n$ under exact output-length run charge) with at least $2^n - q \ge 1$ unqueried length-$n$ candidates, defeating `p` on `diagInput p = replicate n false`. Consequently, **(a) admitted program grammar (what a calculation may do)** and **(b) run charge (what it pays for doing it)** are two independent `Terms` choices.

---

## 3. Smallest Ontological Example for the Two Fano Targets (`SharedFirstEndOcc`)

In finite witness-erasure gadgets (such as the punctured Fano 3-occurrence difference patches studied in `DER-44977`–`DER-44980`), two distinct questions must be kept separate whenever witnessed occurrences are projected onto their first end:

- **Fano Target 1 (Lift existence under symmetry):** Does every realized first end admit a compatible witnessed occurrence, and does a symmetry on occurrences preserve lift-existence?
- **Fano Target 2 (Symmetry-equivariant deterministic section):** Does there exist a deterministic section selecting a single witnessed occurrence from the first end alone while commuting with the occurrence symmetry?

Theorem 4 (`shared_first_end_section_exists_no_swap_equivariant_section`, checked with **zero axioms `[]`**) exhibits the minimal two-occurrence witness `SharedFirstEndOcc = {o0, o1}` over `Unit` (`x = ()`):

1. `o0` and `o1` share first end `occFst o0 = () = occFst o1` while carrying distinct second ends `occSnd o0 = false != true = occSnd o1`, and record-exchange involution `occSwap` satisfies `occFst (occSwap o) = occFst o`, `occSwap o0 = o1`, and `occSwap o1 = o0`.
2. **Target 1 holds:** $(\forall x,\; \exists o,\; \mathrm{occFst}(o) = x)$ holds and is invariant under `occSwap`.
3. **Target 2 fails for equivariance despite section existence:** Two deterministic sections $s_0(() ) = o_0$ and $s_1(()) = o_1$ satisfy $\mathrm{occFst}(s(x)) = x$, yet **zero** deterministic sections satisfy $s(\mathrm{occFst}(\mathrm{occSwap}(o))) = \mathrm{occSwap}(s(\mathrm{occFst}(o)))$ (*task:* select a single witnessed occurrence from `{o0, o1}` given first end `()` alone; *comparison class:* all deterministic sections $s : \mathrm{Unit} \to \mathrm{SharedFirstEndOcc}$; *score measure:* count of `occSwap`-equivariant sections $= 0$ out of $2$).

Theorem 5 (`second_end_erasure_instantiates_core_obstruction_schema`, **zero axioms `[]`**) binds both `SharedFirstEndOcc` (`occFst` vs. `occSnd`) and witnessed-pair projection (`Prod.fst` vs. `witnessedPairCheck` on `([false], [false])` and `([false], [true])`) directly to `Chalmers.Core.LocalGlobalObstructionSchema` and `Chalmers.Core.core_schema_fiber_constancy_iff` in [`../lean4/ChalmersCore.lean`](../lean4/ChalmersCore.lean).

---

## 4. Mainline Omega Codex DAG Alignment (`origin/main` @ `04dd962fe`)

To keep this standalone `experiments/chalmers/` shadow note aligned with mainline `Computation/` and `dag/`:

- **Discharged on `origin/main`:** [`../../../dag/terms_ledger.md`](../../../dag/terms_ledger.md) records `OWE-54` (`tm_cost_model_laws`) and `OWE-62` (`standard_complexity_class_equivalence`) as `DISCHARGED_PROOF_OBLIGATION`, mechanized in [`../../../lean4/Computation/StandardTapeClasses.lean`](../../../lean4/Computation/StandardTapeClasses.lean) (`p_iff : InP model lang <-> StandardP lang` and `np_iff : NP model tpair lang <-> StandardNP lang`). Note that [`../../../lean4/Computation/PolyTimeClasses.lean`](../../../lean4/Computation/PolyTimeClasses.lean) retains an older module-header comment referring to `tm_cost_model_laws` prior to its discharge in `StandardTapeClasses.lean`.
- **Remains `OPEN` on `origin/main`:** [`../../../dag/terms_ledger.md`](../../../dag/terms_ledger.md) records `OWE-51` (`p_versus_np_open_question`) as `OPEN_PROOF_OBLIGATION` (`OPEN`). Nothing in `WitnessedSecondEndErasure.lean` or `witnessed_second_end_audit.py` resolves or narrows `OWE-51` for standard clocked Turing machines; the `bqModel` separation applies strictly to the bounded-query-per-program grammar `BoundedQueryProg`.

---

## 5. Claim Hygiene Summary

1. **What it supports:**
   - Axiom-free (`[]`) operational equivalence between `PEqualsNP` and polynomial-cost closure under bounded second-end erasure in any `DeclaredCalculus` (`p_equals_np_iff_second_end_erasure`).
   - Constructive (`0` `Classical.choice`) separation between `fnModel` (`PEqualsNP`) and `bqModel diagOracle` (`not PEqualsNP`) on `L_diag` when word carrier, pairing `tpair`, and exact output-length run charge are held identical across both models.
   - Axiom-free (`[]`) separation of Fano Target 1 (lift preservation) from Fano Target 2 (`occSwap`-equivariant section non-existence) on `SharedFirstEndOcc`, instantiating `Chalmers.Core.LocalGlobalObstructionSchema`.
2. **What it does not support:**
   - Any claim regarding `OWE-51` (`StandardP` vs. `StandardNP` on clocked deterministic Turing machines), any unbounded-loop Turing-machine Baker-Gill-Solovay oracle separation, or any inference from symmetry-equivariant section failure (Target 2) to circuit or time-complexity lower bounds on asymmetric deciders.
3. **Narrowest defensible claim:**
   - Within a `DeclaredCalculus`, `PEqualsNP` coincides (`[]`) with polynomial decidability of polynomially bounded second-end erasure, and holding run charge fixed to exact output length plus `tpair` still leaves `PEqualsNP` sensitive to the admitted program grammar (`fnModel` vs. `BoundedQueryProg`), while `OWE-51` remains open.
4. **Next test needed:**
   - Extend the oracle separation from bounded-query-per-program ASTs (`BoundedQueryProg`) to clocked polynomial-query oracle tape machines over [`StandardTapeClasses.lean`](../../../lean4/Computation/StandardTapeClasses.lean) so polynomial-many adaptive queries in $|x|$ are handled explicitly alongside `OWE-62`.
