# Aleph | What must be erased, preserved or added?

**WOLAND 001–010 · Canonical synthesis and solution to minimum erasure · Lean 4.35.0**

**Break every live proof of every prohibited conclusion. Preserve at least one live proof of each required conclusion.** Among permitted withdrawals satisfying both conditions, minimize the declared cost. Growth can supply a missing witness. Any enlargement preserving a conflict carries it forward.

For the chat’s rules $A\land B\Rightarrow X$ and $C\Rightarrow X$, with $X$ prohibited, the exact minimum is **two seed withdrawals**. Every repair must remove $C$ and break the pair $AB$. Exactly $\{A,C\}$ and $\{B,C\}$ attain the bound. Reversing enumeration selects the other optimum (`sourceMin`).

## 1 · The foundation in nine rounds

| Question | What survives consolidation |
|---|---|
| What does `<>` supply? | An inscription under a supplied reading. Sets merge `A` with `AA`. Bags distinguish these and merge `AB` with `BA`. Lists preserve both distinctions. |
| When must endpoints differ? | A witnessed edge and irreflexivity suffice. Any transport retaining that edge in an irreflexive target keeps its ends distinct (`identified`). A symmetric edge permits a swap. Orientation and counting need further structure. |
| Where does a demand originate? | An admitted $a$, closure under $f$ and $f(a)\ne a$ force a second value. Drop closure and a singleton can suffice. Executing the obligation still needs an operation. |
| What is available? | Distinguish host existence, admission, live support, constructibility, permitted use and fitness for the task. Withdrawal can invalidate current use while leaving a historical proof intact. |
| What can a report recover? | Equal $p$ with unequal $q$ rules out any decoder of $q$ from $p$. The pair $(p,q)$ is least in distinctions among reports decoding both. Unused report values may require extra choices for a total decoder. |
| When can demands merge? | Two rules triggered at 0 can require successors 1 and 2. They agree on current failure and disagree on repairs. Preserve tests on reachable source–target pairs. Preserve history when order matters. |

**Cosmos.** A parity report can merge `[false,true,true]` and `[true,false,true]` while losing the position of the false entry. Likewise three pairwise binary differences with odd XOR cannot come from vertex bits, since each vertex cancels twice. Local witnesses can fail to assemble.

**Minimum symbol system.** With $n\ge2$ cases and actions, compare the smallest subfamily that defeats a common action, the smallest report alphabet for lawful response, and the alphabet for exact recovery.

| Case $i$ allows | Failure certificate | Response | Recovery |
|---|---:|---:|---:|
| Everything except $i$ | $n$ | 2 | $n$ |
| Only $i$ | 2 | $n$ | $n$ |

For any deletion-critical family, let $a_i$ work after deleting case $i$. It must fail at $i$. Choose $i\ne j$. Ask whether the case is $i$. Return $a_j$ on yes and $a_i$ otherwise. One report would give a common action. The two-value result requires the test and actions to be available.

**Extension.** For square evaluation $e$ and fixed-point-free $f$, the demand $q(y)=f(e(y,y))$ differs from every row at its own index. Requiring representation while preserving old entries forces a fresh row. One suffices with fixed argument sort. A total binary square extension has $2^{n+1}$ possible new columns including the corner, absent further constraints. Compatible symmetry and a fixed diagonal settle the choice. Earlier work gave a finite history of row insertion, mirror completion and report refinement that stops once the demands hold.

## 2 · The exact theorem

Let $T$ contain active seed and named rule-instance tokens, $D\subseteq T$ mandatory tokens, $N$ protected negatives, $K$ required positives, and $W\subseteq T\setminus D$ a decidable withdrawal. Let $C(B)$ be least positive closure. A tree is live when all tokens it uses are active.

**Theorem.** $C(T\setminus W)\cap N=\varnothing$ and $K\subseteq C(T\setminus W)$ hold together exactly when every old live tree for every negative meets $W$ and each required positive has an old live tree avoiding $W$.

**Proof.** Induct on a live tree to derive its root. Conversely, induct on derivability, assembling the finitely many premise trees. A tree surviving deletion is exactly an old live tree avoiding the withdrawal. Apply this equivalence separately to each negative and positive. The Boolean mask makes a hit decidable on each tree. `Cl` in `Prop` expresses derivability. A `Tree` in `Type` carries explicit evidence.

```lean
theorem lawful (N K : X → Prop) (W : Sum X R → Bool) :
    (Safe (Cl F (cut A W)) N ∧ (∀ y, K y → Cl F (cut A W) y)) ↔
    (Hits F A N W ∧ ∀ y, K y → ∃ t : Tree F y, Live A t ∧ (used t).any W = false) :=
  ⟨fun h => ⟨(hitting N W).mp h.1,fun y k => (replay W).mp (h.2 y k)⟩,
   fun h => ⟨(hitting N W).mpr h.1,fun y k => (replay W).mpr (h.2 y k)⟩⟩
```

Pin all rule tokens for seed-only repair. A seedless proof defeats every such cut. Pin a specific tree’s tokens if its provenance matters. A revision introducing fresh proofs needs a new closure check. The loop $x\Rightarrow x$ alone derives nothing. With a seed it admits proofs of arbitrary depth (`cycle`, `unboundedTrees`). Finite token stocks permit deduplication by support or direct search over withdrawals.

**Feasibility.** Without positive goals the mandatory closure alone must be safe and suffices. With goals one needs some $S\subseteq T$ supporting all of $K$ with $C(D\cup S)$ safe (`coreTest`). One can trim a feasible stock to mandatory tokens and live positive supports (`trimSafe`). Given feasibility, a token is unavoidable to erase iff making it mandatory destroys feasibility.

## 3 · Which minimum?

For the second system $AB\Rightarrow X$ and $AC\Rightarrow X$, juxtaposition denotes conjunction. Lean exhausts all eight masks and proves the Boolean safety test equivalent to underivability of $X$ (`Prices.link`).

| Constraint | Exact result |
|---|---|
| Unit costs | Minimal cuts are $\{A\}$ and $\{B,C\}$. Keeping $A$ forces both other withdrawals. Only the first cut has size one. |
| Prices $4,1,1$ | Cutting $B,C$ uniquely costs two. Cutting $A$ costs at least four. |
| Protect $A$ | Only $\{B,C\}$ works. |
| Protect $A,B$ | Impossible. One mandatory proof still yields $X$. |
| Keep $H$ via $A$ or $B$ | Cutting $A$ leaves the proof via $B$. Protecting the first proof would change the answer. |
| Allow justification edits | Disable both ground rules and retain every seed. With $C$ absent, disabling only the $AB$ rule suffices. |

Maximum retained count equals minimum deleted count on a fixed finite stock. Positive additive costs make optima inclusion-minimal. Zero prices can admit redundant deletions. A **greatest** retained stock exists, given feasibility, iff the union of all individually retainable tokens is safe (`greatestTest`). In the opening example that union restores $AB$.

**New uniqueness result.** With fixed rules, one seed token per atom and the stated protections, any maximal feasible stock retains exactly the original seeds still derivable. Restore every omitted derivable seed. The old closure remains a model, so closure cannot grow. Maximality forces those seeds already to be present. Thus **two inclusion-minimal withdrawals have identical full closures iff they are identical** (`uniqueFromClosure`). Without minimality, take $A,B,C$, rule $A\Rightarrow B$ and prohibit $C$. Cutting $C$ or $B,C$ leaves the same closure. A coarse safety bit also merges different optimal repairs.

| Repair | What is determined |
|---|---|
| Positive completion | A coherent extension exists iff least closure avoids $N$. Larger coherent models may exist. |
| Negative retraction | For fixed positives $P$, the greatest safe remainder is $N(x)\land\neg P(x)$. Protected clashes block this option. |
| Seed withdrawal | Each cut determines its closure. Optima can tie. |
| Justification withdrawal | Disable one named application. Erasing a saved proof alone permits regeneration. |
| Rule withdrawal | Disable all its instances and recheck required evidence. |
| Revision | Redirecting $A\Rightarrow X$ to $A\Rightarrow Y$ can create a new clash. Recompute closure. |
| Extension | Reflection forces novelty under source failure. A construction and lower bound establish minimum size. Names and free entries can vary. |

## 4 · Common construction calculus

Current positive and negative observations give four combinations. Under ordinary admission a retractable negative becomes a conflict while a prohibition stays negative. Observing before and after separates five states (`Boundary.five`). Missing entries, established underivability and negative judgment answer different questions. A permanent negative holds now and after every permitted history (`persistent`). An empty successor set cannot manufacture a prohibition.

**Forward preservation** of the supporting seeds, rules and conflicting negative carries a clash through any map (`survives`). **Reflection** of success on the old image plus source impossibility puts every successful witness outside that image (`outside`). A finite injective embedding then needs at least one extra point. Reflection supplies no witness on its own.

```lean
structure Step (s t : S) (g : G) (m : M) : Prop where
  blocked : ¬ D.goal g s
  permitted : D.enabled s m
  result : t = D.run s m
  retained : D.retain s t
  solved : D.goal g t
```

Here `D` is a machine. The target must equal the executed result. This corrects the earlier endpoint-only certificates and missing preservation assumptions. `History` joins actual steps. Protect $A$, published evidence once recorded, and safety once achieved. Live $A$ needs a partner among $B,C,D$. That staged goal may lapse. The fresh partner $D$ supplies no rule for $X$.

| Stage | Live objects | Published $A$ | $X$ derivable | Partner goal | Step cost |
|---|---|---|---|---|---:|
| Start | ABC | No | Yes | Met | 0 |
| Publish existing evidence | ABC | Yes | Yes | Met | 0 |
| Erase B and C | A | Yes | No | Open | 2 |
| Add D | AD | Yes | No | Met | 1 |

```lean
theorem trace :
    History (machine holdA) s0 [(record,publish),(safe,erase bc),(partner,extend)] s3 := by
  have h0 : choose holdA s0 record = some publish := by decide
  have h1 : choose holdA s1 safe = some (erase bc) := by decide
  have h2 : choose holdA s2 partner = some extend := by decide
  exact .next (choiceSound h0).1 (.next (choiceSound h1).1 (.next (choiceSound h2).1 (.stop _)))
```

Publishing uses existing evidence. Extension cannot clear the conflict. After erasure only growth works, at exact cost one (`requiredGrowth`). With only unprotected unpublished $A$, deleting it vacuously satisfies the conditional partner goal or one can add $D$. Both cost one. Protecting $A,B$ at the published stage leaves a clash and no certified move (`terminal`). The final state instead has no unmet goal. Swapping the first two repairs yields the same endpoint with another history (`twoOrders`).

**Rule 0** requires witnessed failure. **Rule 1** searches internal actions. **Rule 2** can require their exclusion before extension. `firstInternal` proves this priority. `choose` minimizes work across all actions, breaking ties by enumeration. They disagree in the tied case. `optimal` and `noStep` certify a minimum or refusal for a covered one-step menu. A separate two-choice machine illustrates witness replacement (`replaceWitness`). The three-stage menu excludes rule editing and witness switching.

## 5 · Compression and stopping point

Primitive glyphs, formation rules, operation types and the prohibition stay fixed. Live object counts are 3, 3, 1, 2. Supported positives among $A,B,C,X$ number 4, 4, 1, 1. Partner witnesses drop from two to zero and rise to one. History grows each step. Three messages need three single glyphs or two binary positions with a codec. A scalar can encode a vector, but no total scalar ranking reflects every componentwise comparison, since $(1,0)$ and $(0,1)$ are incomparable (`noScalar`).

**Aleph IR/NF.** Index elaborated declarations with assumptions, supported questions, operations and proof evidence. Check classification, decoding and preservation under each operation separately. The five-state example defeats a detector using current bits alone. Keep the ordered last-literal checker for its existing contract. The earlier 39-file pilot found 12 reflexive equalities in 29 candidate pairs, seven missed by body matching. This sample gives no corpus-wide recall estimate.

**Boundary.** Supported judgments, permitted transitions with retention, and selection under a declared cost suffice here. A common search executes repairs once the goal and operations are supplied. The first demand, available operations, universal pricing, global plan optimality and perpetual continuation do not follow. Absolute minimality of these interfaces remains open.

## Verification

One investigator consolidated WOLAND 001–006, responses 5–7 and the chat’s WOLAND-009 review and WOLAND-010 prompt. Earlier model proposals received static review. The new six-module project builds under Lean 4.35.0. Among 48 audited theorems, 21 use no axioms, 11 only `propext` and 16 `propext` with `Quot.sound`. No custom axioms, proof placeholders or `Classical.choice` appear in these results. Code excerpts use their module contexts.

Both supplied canonical files separately compiled in working copies after replacing `rw [List.take_append]` in `accounting_additive` with `apply List.take_of_length_le` before `simp`. All seven Cosmos checks passed. Originals remain unchanged.

Run in the extracted project directory.

```sh
lake build
lake env lean WolandErasure.lean
```
