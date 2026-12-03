# Witnessed Second-End Erasure, Grammar-vs-Charge `Terms` Independence, and Two Fano Targets (`CS-01`)

**AuthorityEffect:** None. · **ExecutionAuthority:** NONE
**Ledger Anchor:** [`CS-01`](../paper_claim_ledger.md#cs-01) (`LEAN4_CHECKED`)
**Lean `4.33.0`:** [`../lean4/WitnessedSecondEndErasure.lean`](../lean4/WitnessedSecondEndErasure.lean) (`import Init`, `import ChalmersCore`, `5` theorems: `3 []`, `1 [propext]`, `1 [propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`)
**Python & Receipt:** [`../code/python/witnessed_second_end_audit.py`](../code/python/witnessed_second_end_audit.py) · [`../evidence/witnessed_second_end_audit_receipt.json`](../evidence/witnessed_second_end_audit_receipt.json)

---

## 1. Operational Reformulation: A Certificate Is a Witnessed Second End

In the Witnessed Difference complexity model, $R(x, y)$ pairs instance $x$ (first end) with witness $y$ (second end) bounded by $|y| \le B(|x|) = c(|x| + 1)^k$. Theorem 1 (`p_equals_np_iff_second_end_erasure`, zero axioms `[]`) checks inside any constructive `DeclaredCalculus W` (`M`) and polynomial `Pairing M` (`P`):

$$\mathrm{PEqualsNP}(M, P) \;\Longleftrightarrow\; \forall (B : \mathrm{PolyBound})\;(R : W \to W \to \mathrm{Prop}),\; \mathrm{PolyCheckableRel}(M, P, R) \to \mathrm{InP}\bigl(M,\, \mathrm{EraseSecondEnd}(M, B, R)\bigr),$$

where $\mathrm{EraseSecondEnd}(M, B, R)(x) := \exists y : W,\; \mathrm{size}(y) \le B(\mathrm{size}(x)) \wedge R(x, y)$.

---

## 2. Program Grammar vs. Run Charge Under Identical Output-Length Cost

Theorems 2–3 (`fnModel_inP_and_inNP_iff_nonempty_decidablePred`, `boundedQuery_outputLength_inNP_not_inP`) fix word carrier `BitWord = List Bool`, pairing `tpair x y = dblWord x ++ [true, false] ++ y`, and run charge `cost p w = (eval p w).length` (exact output length) across both models:

| Model | Declared programs (grammar) | Run charge | Checked result |
|---|---|---|---|
| `fnModel` | All host `BitWord -> BitWord` | `(eval e w).length` | `InP fnModel L <-> Nonempty (DecidablePred L)` and `InNP <-> Nonempty (DecidablePred L)` (`[propext]`, `0 Classical.choice`); **`PEqualsNP fnModel fnPairing`** (`L_diag in InP fnModel`) |
| `bqModel diagOracle` | Finite-AST `BoundedQueryProg` (`<= queryBudget p` queries) | `(eval p w).length` | `L_diag in InNP` (`1` query, charge `<= 1`) and `L_diag notin InP` (`queryBudget p < 2^n` on `diagInput p = replicate n false`); **`not PEqualsNP (bqModel diagOracle) (bqPairing diagOracle)`** |

- **Lower-bound triple (`boundedQuery_outputLength_inNP_not_inP`):** *Task:* decide same-length witness existence `L_diag x` from `x` alone at diagonal length $n = \mathrm{diagInputLen}(p)$; *Comparison class:* all adaptive `BoundedQueryProg` programs with static budget $q = \mathrm{queryBudget}(p) < 2^n$; *Cost/score:* worst-case agreement on `replicate n false` under exact output-length run charge (`0` succeed since at least $2^n - q \ge 1$ length-$n$ witnesses go unqueried).
- **Grammar-vs-charge independence (cf. PR `#526` `CostModelIndependence.lean`, `DER-44981`):** Even without syntactic step overhead (`w.length + 1`), **(a) declared program grammar** and **(b) run charge** act as independent `Terms` parameters. `fnModel` tracks constructive host `DecidablePred L` without collapsing distinct words or calling `Classical.choice`.

---

## 3. Smallest Ontological Example for the Two Fano Targets (`SharedFirstEndOcc`)

In punctured Fano patches (`DER-44977`–`44980`), Theorem 4 (`shared_first_end_section_exists_no_swap_equivariant_section`, `[]`) uses minimal `SharedFirstEndOcc = {o0, o1}` over `Unit` (`occFst o0 = () = occFst o1`, `occSnd o0 = false != true = occSnd o1`, involution `occSwap` swapping `o0` and `o1`):

1. **Target 1 (Lift existence under symmetry):** `∀ x, ∃ o, occFst o = x` holds and stays invariant under `occSwap`.
2. **Target 2 (Equivariant section obstruction):** *Task:* pick one witnessed occurrence from `{o0, o1}` given `()` alone; *Comparison class:* deterministic sections $s : \mathrm{Unit} \to \mathrm{SharedFirstEndOcc}$; *Score:* `occSwap`-equivariant sections $= 0$ of $2$ ($s_0(())=o_0, s_1(())=o_1$ break $s(\mathrm{occFst}(\mathrm{occSwap}(o))) = \mathrm{occSwap}(s(\mathrm{occFst}(o)))$).

Theorem 5 (`second_end_erasure_instantiates_core_obstruction_schema`, `[]`) binds `SharedFirstEndOcc` and witnessed-pair projection (`Prod.fst` vs `witnessedPairCheck`) to `Chalmers.Core.LocalGlobalObstructionSchema` (`core_schema_fiber_constancy_iff`).

---

## 4. Mainline Omega Codex DAG Alignment (`origin/main` @ `04dd962fe`)

- **Discharged:** [`../../../dag/terms_ledger.md`](../../../dag/terms_ledger.md) marks `OWE-54` and `OWE-62` `DISCHARGED_PROOF_OBLIGATION` in [`../../../lean4/Computation/StandardTapeClasses.lean`](../../../fm/lean/math/Computation/StandardTapeClasses.lean) (`p_iff`, `np_iff`); [`../../../lean4/Computation/PolyTimeClasses.lean`](../../../fm/lean/math/Computation/PolyTimeClasses.lean) keeps an older header comment.
- **Open:** `OWE-51` (`p_versus_np_open_question`) remains `OPEN`. `bqModel` separates strictly bounded-query AST programs and does not narrow `StandardP` vs `StandardNP`.

---

## 5. Claim Hygiene Summary

1. **Supports:** Axiom-free (`[]`) `PEqualsNP` second-end erasure equivalence (`DeclaredCalculus`); constructive (`0 Classical.choice`) separation of `fnModel` vs `bqModel` on `L_diag` under identical `BitWord`, `tpair`, and output-length run charge; axiom-free Fano Target 1 vs Target 2 separation on `SharedFirstEndOcc` bound to `LocalGlobalObstructionSchema`.
2. **Does not support:** `OWE-51` (`StandardP` vs `StandardNP` on clocked Turing machines), unbounded-loop oracle separation, or circuit/time lower bounds on asymmetric deciders from Target 2.
3. **Narrowest claim:** In `DeclaredCalculus`, `PEqualsNP` matches polynomial decidability of bounded second-end erasure (`[]`), and fixing output-length run charge plus `tpair` leaves `PEqualsNP` sensitive to the declared program grammar (`fnModel` vs `BoundedQueryProg`) while `OWE-51` stays open.
4. **Next test needed:** Extend the separation from `BoundedQueryProg` to polynomial-query oracle tape machines over [`StandardTapeClasses.lean`](../../../fm/lean/math/Computation/StandardTapeClasses.lean).
