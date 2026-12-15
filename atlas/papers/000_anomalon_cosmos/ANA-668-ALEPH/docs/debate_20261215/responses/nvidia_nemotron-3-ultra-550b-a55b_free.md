1. Strongest proposed compression, and the derivation that got there

**Compression: Comparison Table Calculus (CTC).**  
A *comparison table* is a finite matrix whose rows are *cases* and whose columns are *reports*. Each entry is a *value*; values are atomic symbols equipped only with equality. A report is a column; it assigns a value to every case. Two cases are *indistinguishable* relative to a set of columns iff they have identical rows across those columns. The calculus has three primitive operations:

- **Join**: given columns `p` and `q`, form the column `s = (p,q)` whose value at a case is the pair of the two values. (Pairing is a fixed syntactic constructor; equality of pairs is componentwise.)
- **Deduplicate**: delete every row that is identical to an earlier row. The remaining rows are the *image* of the table. This identifies cases that are indistinguishable across all current columns.
- **Demand satisfaction**: a *demand* is a distinguished column `d`. The current columns *satisfy* `d` iff `d` is a function of the current columns, i.e., no two rows agree on all current columns but disagree on `d`. If not satisfied, an *obstruction* is a pair of rows witnessing the failure.

A *repertoire* `L` is a set of columns. A *repair* for a demand `d` relative to `L` is a sequence of joins and deduplications using only columns from `L` (or their joins) that yields a table satisfying `d`. If no repair exists inside `L`, the repertoire is *certified empty* for `d`; one must then *admit* a new column (an *extension*) and repair there.

**Derivation from the evidence.**  
The downstream collision four‑case table is the minimal non‑trivial instance. The joint report `s = (p,q)` is exactly the join column. Deduplication identifies `b` and `c` because they have identical `(p,q)` rows, shrinking the carrier from four to three — the evidence’s “image size and case‑carrier size are different comparisons.” The path‑parent split is another table: the flat string column and the parent column; the obstruction is that the flat column does not determine the parent column. The observation equivalence is the limit of closing under all columns `O ∘ w` for `w ∈ G*`; the coarsest stable partition is the deduplicated image of that infinite table. Lift/forget: *lift* = add a join column to meet a demand; *forget* = drop a column that is not needed to satisfy any demand in the current repertoire. The two normal forms are organisations of the column set: `pdnf` (at_rest) is a minimal generating set of columns that separates all rows; `lift_ledger` (in_motion) is a sequence of tables indexed by a scale parameter, where each step adds or removes exactly one column (the “scale index changes by one”). The ship comparison: two ships = two rows; clocks, people, sandwiches = columns; comparisons of comparisons = columns that are functions of other columns (e.g., a column comparing the clock column to the sandwich column). All evidence is reconstructed without geometry, without a fixed carrier, without categories or types — only tables, joins, deduplication, and demands.

2. Strongest rival construction or impossibility

**Rival: Fixed‑Carrier Partition Lattice (FCPL).**  
Take a fixed set `X` of cases (the four cases `a,b,c,d` once and for all). A report is a partition of `X`. The join of two reports is the coarsest partition refining both. A demand is a partition; satisfaction means the current partition refines the demand. Repair is taking the join with the demand. The carrier `X` never shrinks; `b` and `c` remain distinct elements even when they fall in the same block of the join.

**Counterexample separating CTC from FCPL: the four‑case collision itself.**  
In CTC, after joining `p` and `q` and deduplicating, `b` and `c` become a single row — the carrier *has* three cases. In FCPL, the carrier remains four; the join partition has three blocks, but `b` and `c` are still two distinct elements of `X`. The evidence states: “The joint report `s = (p,q)` … identifies `b` with `c`. Image size and case‑carrier size are different comparisons.” FCPL cannot represent this identification without an extra quotient step that is not part of its primitives. CTC’s deduplication *is* that identification. Therefore FCPL fails to capture the evidence’s claim that the carrier shrinks. The smallest counterexample is exactly the four‑case table.

3. Primitive commitments that survive, and why

| Commitment | Status | Justification |
|------------|--------|---------------|
| **Cases as rows with no identity beyond their values** | Survives | Evidence: “identifies `b` with `c`” when rows become identical. Deduplication enacts this. |
| **Reports as total columns** | Survives | Every table in evidence has a value for every case in every column. |
| **Values with decidable equality** | Survives | All obstructions and joins rely on equality of values (clock readings, sandwich states, path strings). |
| **Pairing as a syntactic constructor** | Survives | The joint report `s = (p,q)` is explicitly a pair; the path‑parent split uses structured paths. |
| **Demand satisfaction as functional dependence** | Survives | Obstruction `O(p,q)` is exactly “`q` is not a function of `p`”. |
| **Repertoire `L` as a set of available columns** | Conditional | Evidence supplies `L` but says R1/R2 are a reformulation, not forced. The *existence* of a repertoire is used; its *closure properties* are not derived. |
| **Lift/forget as distinct operations** | Conditional | Given as “Lift when compelled. Forget when permitted.” The finite checker enforces equivalence relations, but that is host code. Whether they are two readings of one operation is open (see §7). |
| **Subject‑predicate grammar (rows = subjects, columns = predicates)** | Smuggled? | The evidence is presented in this grammar. The prompt asks whether it is “already too rich.” CTC inherits it; no evidence forces a richer or poorer grammar. |
| **Normal forms `pdnf` and `lift_ledger` as given seats** | Installed | They are “contract blurbs already in `omega_engine_normal_forms`”, not derived from CTC. |

4. Connection to the collision and to one different existing example

**Collision (downstream four‑case table).**  
CTC reconstructs it directly: initial table with columns `p`, `q`; obstruction witnessed by `(a,b)`; join column `s = (p,q)` added; deduplication merges `b` and `c`; resulting table has three rows and satisfies any demand that is a function of `p` and `q`. The repertoire `L` initially contains `p` and `q`; the repair stays inside `L` (R1). If `L` lacked `p` or `q`, it would be certified empty and require an extension (R2).

**Path‑parent split (module paths).**  
Table: rows = paths `[A, "B.C"]` and `[A, B, C]`; columns = `flat` (both `A.B.C`) and `parent` (`A` vs `A.B`). Obstruction: `flat` does not determine `parent`. Repair: admit a column `unflat` that distinguishes the two paths (e.g., the original list structure). Join `flat` with `unflat` and deduplicate — now `parent` is a function of the columns. This is the same pattern: a demand (`parent`) not met by the current repertoire (`{flat}`), repaired by extending the repertoire and joining. The normal form `pdnf` would be a minimal column set separating the two rows (e.g., `{unflat}` alone). The normal form `lift_ledger` would track the scale step: at scale 0 only `flat`; at scale 1 `unflat` is added (lift); the projection forgetting `unflat` recovers the coarse state (forget). The lawful step changes the scale index by one.

5. Smallest unresolved obstruction

**The uncompelled decision (admission of the first distinction).**  
In the observation equivalence, if `O` is constant and all operations total, every pair agrees — no distinction exists. The evidence states: “The origin of the first contrast remains open.” In CTC, the first column with at least two distinct values must be *admitted*; no operation generates it from an empty table. The lift/forget code starts from “an empty preimage or an uncompelled decision.” Certified emptiness of a repertoire is not incomplete search; the disjunction `A ∨ (¬A ∧ B)` does not supply `B`. Therefore the *source of new columns* (extensions) is not recovered from the calculus — it is only installed. The distinction between *certified impossibility* (no repair exists in `L`) and *incomplete search* (a repair exists but we haven’t found it) is not settled by CTC; it is an external certification. The cardinality argument (that repair cannot shrink the carrier) is already false, but the *reason* the carrier shrinks — deduplication — relies on the prior commitment that cases are their rows. That commitment is not derived; it is the point where the language compresses to its limit. The smallest unresolved obstruction is: **why is there a first column at all?**

6. One worked reconstruction: assumed, recovered, erased

**Reconstruction of the four‑case collision in CTC.**

- **Assumed**: A table `T₀` with rows `a,b,c,d` and columns `p`, `q`:
  ```
  a: p=0, q=0
  b: p=0, q=1
  c: p=0, q=1
  d: p=1, q=0
  ```
  Demand `d = q` (or any column not functionally determined by `p` alone). Repertoire `L = {p, q}`.

- **Recovered**:  
  1. Obstruction `O(p,q)` witnessed by `(a,b)` (same `p`, different `q`).  
  2. Join column `s = (p,q)` added (inside `L` since `s` is a function of `p,q`).  
  3. Deduplicate: rows `b` and `c` have identical `(p,q,s)` → merged.  
  4. Resulting table `T₁` with three rows `a, (b≡c), d` and columns `p,q,s`.  
  5. `q` is now a function of `s` (hence of the current columns). Demand satisfied.

- **Erased**:  
  - The original four‑row carrier (the distinction between `b` and `c` is gone).  
  - The separate columns `p` and `q` are redundant; `s` alone determines both.  
  - The obstruction witness `(a,b)` is no longer a pair of distinct rows in `T₁` (it becomes `(a, b≡c)`).  
  - The repertoire `L` can be reduced to `{s}` without losing any distinction.

7. One adversarial counterexample

**Obstruction: Admission is not determined by demand.**  
Suppose the repertoire `L` is empty (certified empty for a demand `d`). CTC requires admitting a new column `e` such that `d` is a function of `e`. But there are infinitely many such `e` (e.g., `e = d`, or `e = (d, x)` for any extra symbol `x`). The calculus provides *no criterion* to choose among them. The evidence states: “Certified emptiness is not incomplete search and not budget exhaustion. `A ∨ (¬A ∧ B)` does not supply the extension `B` merely by writing the disjunction.” Therefore **representation (the table) and transformation (the repair) cannot be one thing**: the repair step *requires* an external admission that the calculus does not generate. Similarly, **admission and demand are distinct**: a demand specifies *what* must be satisfied; admission supplies *how* (which column). The smallest concrete obstruction: let `d` be a column with two values on two rows. An empty repertoire must admit a column `e` that determines `d`. Both `e = d` and `e = (d, 0)` work. CTC cannot decide which is admitted without an extra principle. This admission is not recovered from the collision or the path‑parent split; it is installed.

8. Self‑attack

- **CTC assumes a global table** — all reports share the same rows. The ship comparison has two ships; what if a report only applies to one ship (e.g., a clock that broke)? The evidence does not cover partial reports. CTC would need a “missing value” symbol, which is a new commitment.
- **Comparisons of comparisons** (e.g., “the clock difference is larger than the sandwich difference”) are columns that compare *other columns*. In CTC, a column is a function from rows to values. A comparison of comparisons would be a function from *pairs of rows* or from *columns* to values — a higher‑order object. CTC does not close under this; it would need a meta‑table whose rows are columns of the base table. The evidence mentions “comparisons of comparisons” but does not formalise them. CTC’s first‑order table may be too weak.
- **Deduplication enacts identity of indiscernibles** for cases. But the prompt asks: “Is subject‑predicate grammar already too rich?” CTC *is* subject‑predicate grammar (rows = subjects, columns = predicates). If the grammar is too rich, CTC smuggles the very richness it should audit. The evidence does not force rows to be subjects; it only shows tables. A rival without subjects (e.g., a graph of witnessed distinctions) might compress further.
- **The normal forms are installed, not derived.** `pdnf` and `lift_ledger` are given as existing seats. CTC can *accommodate* them but does not *explain* why they are the correct normal forms. The “derivation regime” and “transport family” are external labels.
- **The finite checker in `lift_forget.py` rejects non‑equivalence relations.** That rejection is host code. CTC’s deduplication *produces* an equivalence relation (indistinguishability), but the requirement that comparisons *be* equivalence relations is not derived from a more primitive distinction — it is imposed by the checker. CTC does not explain why the checker has that rule.

9. Status of each claim

| Claim | Status |
|-------|--------|
| CTC reconstructs the downstream collision, path‑parent split, observation equivalence, lift/forget, and both normal forms. | **Conditional construction** — works given the commitments in §3; not proved minimal or unique. |
| FCPL fails to capture carrier shrinkage in the four‑case collision. | **Counterexample** — the four‑case table itself separates them. |
| Primitive commitments (rows as cases, columns as reports, equality, pairing, demand as functional dependence) survive. | **Proof** — each is directly used in the reconstruction and not eliminated by any operation in CTC. |
| Repertoire `L`, lift/forget as distinct ops, subject‑predicate grammar, normal forms are conditional/installed. | **Conditional construction** (for `L`, lift/forget) or **Installed** (for normal forms, grammar). |
| The uncompelled decision (first column) is an unresolved obstruction. | **Conjecture** — supported by “origin of the first contrast remains open” and the lift/forget starting condition; not proved unavoidable. |
| Admission is not determined by demand (adversarial counterexample). | **Counterexample** — explicit construction with empty repertoire and demand `d`. |
| CTC assumes global table, first‑order columns, identity of indiscernibles, and does not derive the finite checker’s equivalence requirement. | **Failed investigation** — these are gaps where CTC does not reach; they are not resolved within the calculus. |