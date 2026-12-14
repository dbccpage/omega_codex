# Aleph — continuation prompts

Seven assignments. Each one is meant to be copied alone. Premises are the theorems in [`ALEPH_DEVELOPED.md`](ALEPH_DEVELOPED.md). The open rows in [`ALEPH_INDEX.md`](ALEPH_INDEX.md) are not premises.

Shared rules for every prompt:

- Work in a standalone note or a standalone Lean project. Do not edit `fm/lean` unless a later human assignment says so.
- Mark each claim as excerpt, argument, or open, as the index defines those words.
- A `#print axioms` line counts only if the build that produced it was run for that delivery.
- Host `Nat`, lists, equality, and recursion stay on the host side of the ledger.
- `Admission` means the Woland availability event. Do not rename it to terms.

---

## Prompt 1 — Commitment lattice

### Mission

Mechanize the implication map of reading commitments from developed §2. The deliverable is the map, together with the paired models that show each missing implication is really missing.

### Theorem to prove

For a relation `R` on lists:

1. Reflexivity and `R(x, y) → x = y` together are equivalent to `R` being list equality, and they imply symmetry, transitivity, singleton faithfulness, empty-frame separation, and multiplicity preservation.
2. Reflexivity and transitivity do not imply symmetry. Use `directedR`: equality, or the empty frame related forward to a singleton.
3. Reflexivity and symmetry do not imply transitivity. Use `nontransR` on two distinct glyphs: equality, or exactly one frame empty.
4. An equivalence need not separate singletons. Use the universal relation.
5. The four paired questions stay independent of the commitments named in developed §2.3: repetition versus the set reading, order versus the multiset reading, content versus `mergeR`, and the empty frame versus `bridgeR`.

### Required countermodel

One file, or one section, must contain all four pairs. Each pair agrees on the stated shared commitments and disagrees on the target frames. A comment that says the commitments are independent is a failed delivery.

### Deliverable

A standalone Lean project with one Markdown note naming each theorem and its axiom dependencies from a build you ran. If Lean is unavailable, the Markdown note must contain the proofs in full and say that they were not compiled.

### Do not claim

Do not claim that withholding a commitment forces every weaker reading to drop the distinction. Do not derive the glyphs, the lists, or `Nat` from the bare mark.

---

## Prompt 2 — Certified then, usable now

### Mission

Separate a receipt that was valid of a history prefix from support under the current history. The supplied coherence predicate checks claims against the current complete history. That is one predicate. The assignment is the other one, and the theorem that relates them.

### Theorem to prove

Define two predicates on a recorded claim `c` at a prefix `h₀` of a history `h`:

- `ValidThen(c, h₀)`: the claim met its rule against `h₀` at the step it was recorded.
- `UsableNow(c, h)`: the expressions the claim depends on are supported in the current stock.

Prove a finite example with three conclusions `0`, `1`, `2`, where `1` depends on `0` and `2` depends on nothing. After withdrawing `0`: `0` and `1` lose current support, and `2` keeps it. Prove that a witnessed irreflexive edge survives an admission that does not touch its endpoints, and loses current standing when an endpoint is withdrawn.

Prove that `ValidThen` can hold of a prefix while `UsableNow` fails after a later withdrawal. The current-history coherence predicate is not a substitute for `ValidThen`.

### Required countermodel

An availability bit that is false both for a withdrawn expression and for an expression that was never admitted. The two histories must differ in `ValidThen` or in the withdrawal log, and they must agree on the current availability bit.

### Deliverable

One Markdown note with the definitions, the three-point example, and the withdrawal example. Lean is welcome and must be standalone.

### Do not claim

Do not claim that withdrawal produces an object called nothing. Do not claim that every past certificate remains usable. Do not identify prohibition, negation, erasure, and failure to find a witness.

---

## Prompt 3 — Repairs that remember their obligations

### Mission

The supplied event model permits every finite suffix. Under that permission, sameness, difference, and absence are reachable without reference to the starting history. Build the contract the calculus was aiming at: a repair may change the history only when it preserves a named list of obligations and stays inside a budget.

### Theorem to prove

Fix a reading, a finite list of protected obligations, and a budget. Define `Admissible(h, e)` for an event `e` at history `h`. Prove:

1. If `e` is admissible and the protected list contains a sameness already satisfied, the successor still satisfies it.
2. There exist two demands, each satisfiable by some admissible event, whose conjunction is satisfiable by no admissible event. The supplied example is self-sameness of a frame together with absence of that same frame. Reprove it inside the new contract, or show that the new contract makes the old countermodel inadmissible and supply a replacement pair.
3. Two repairs can have the same minimum cost and disjoint sets of successful actions. One number is not a selector.
4. State the budget so that each of two events is admissible alone and their composite exceeds the budget.

### Required countermodel

A repair that satisfies the target demand and destroys a protected obligation. It must be rejected by `Admissible` and accepted by the old suffix-only satisfiability predicate. That gap is the point of the assignment.

### Deliverable

One Markdown note defining `Admissible`, plus the four theorems. A standalone Lean development is the preferred form. Report axioms only from a build you ran.

### Do not claim

Do not claim a minimum over histories from a minimum over one-step menus. Do not claim that individual satisfiability is history-sensitive until the countermodel in the mission is actually blocked.

---

## Prompt 4 — Joint preservation, mechanized

### Mission

Mechanize developed §4, and prove that an operation-preserving section preserves evaluation of terms in a small signature. Keep the intersection theorem and the report-demand theorem as two theorems until a stated translation carries one onto the other.

### Theorem to prove

Let `G = ℤ/4ℤ × ℤ/2ℤ`, `F(a, b) = ε(a) + b` with `ε` the parity map, and `σ(a, b) = (a + 2b, b)`.

1. `F` is a surjective homomorphism, `σ` is an involutive automorphism, and `F ∘ σ = F`.
2. A homomorphic section exists. One witness is `s(1) = (0, 1)`.
3. A symmetry-preserving section exists. One witness is `s(1) = (1, 0)`.
4. No section is both. The fibre over `1` splits into `{(1, 0), (3, 0)}`, fixed by `σ` and of order `4`, and `{(0, 1), (2, 1)}`, of order `2` and swapped by `σ`.
5. For a set `ℒ` of sections and predicates `A_e`, a section lies in every `A_e` if and only if it preserves every corresponding equation or symmetry. Existence is non-emptiness of the intersection.
6. In a signature with constants, unary operations, and binary operations, a section that preserves every admitted operation preserves evaluation of every term.

### Required countermodel

The fibre split in item 4. Also one equation, or one symmetry, whose preserving set is nonempty, so that a single constraint from this pair does not obstruct.

### Deliverable

A standalone Lean project and one Markdown note. The note must say whether item 6 was proved for the stated signature only. It must record the build command and the axiom output if a build was run.

### Do not claim

Do not claim that joint preservation is the same theorem as report-demand collision. A translation may be proposed as open, with the three admissions listed in developed §4.3 stated as hypotheses. Do not claim a fourth mutually unbiased basis, a period obstruction, or a physical identification.

---

## Prompt 5 — Finite search for a minimum erasure

### Mission

Turn the lawful-withdrawal theorem into a finite search with prices, and state the hypotheses under which the closure determines the withdrawal.

### Theorem to prove

Using the tree, closure, and `lawful` equivalence from developed §3:

1. On the eight masks for seeds `A`, `B`, `C`, with `X` prohibited, compute both systems. System 1: `X` follows from `A` and `B` together, and from `C` alone. The unit-cost minima are `{A, C}` and `{B, C}`. System 2: `X` follows from `A ∧ B` and from `A ∧ C`. The unit-cost minimum is `{A}`. Prices `4, 1, 1` make `{B, C}` the unique cheap cut. Protecting `A` and `B` together leaves no mask.
2. A greatest feasible stock exists if and only if the closure of the union of all tokens that appear in some feasible stock is safe. Show that system 1 fails this test.
3. For maximal feasible stocks that are required to keep every original rule token, equal closures imply equal stocks, and conversely. Give the non-maximal pair `cut C` versus `cut {B, C}` under a rule `A ⇒ B` with `C` prohibited, where the closures can agree and the stocks do not.
4. `best` on a finite list returns a minimum-price success or a refusal when every entry fails. Tie-break by enumeration must be stated as enumeration. System 1's two size-`2` cuts are the witness that the mathematical minimum is a set.

### Required countermodel

The non-maximal pair in item 3. A delivery that states uniqueness of the withdrawal from the closure, without maximality and without frozen rule tokens, is a failed delivery.

### Deliverable

A standalone Lean project that searches the eight masks by evaluation, plus a Markdown note of the four theorems. Replay `lawful` or import its statement. Do not describe a search that was not executed as an executed search.

### Do not claim

Do not claim a globally minimum history from a one-step optimum. Do not claim that erasing a stored proof, while leaving its rule and seeds live, removes the conclusion.

---

## Prompt 6 — Enlargement trichotomy

### Mission

Write the three enlargement claims as three theorems with three witnesses. Use the cyclotomic pair as the worked exclusion and the worked repair.

### Theorem to prove

1. **Transport.** If `i : X → Y` is injective and `q(x) ≠ 0`, and the quantity on `Y` extends `q`, then the image value is nonzero. One witness is enough: a nonzero integer included into a larger ring.
2. **Exclusion.** No `a, b ∈ ℤ` satisfy `a² + ab + b² = 6`. Prove the parity step and the divisibility-by-`4` step.
3. **Repair in a larger carrier.** `z = (1 + i)(ζ₁₂ + ζ₁₂⁻¹)` lies in `ℤ[ζ₁₂]` and has norm `6`. Use `i = ζ₁₂³` and `ζ₁₂ + ζ₁₂⁻¹ = √3`.
4. **Forward clash.** If a map sends old negatives into new negatives and models the old closure by pullback, a derivable clash remains a clash. This is preservation, and it is a different theorem from item 3.
5. **Reflection.** If no point of `X` meets a goal and `i : X → Y` is injective, every successful point of `Y` lies outside the image. This sentence does not construct that point.

The phase-grid estimate `δ_m − 4π/m ≤ δ ≤ δ_m` may appear only with the residual, the complete order-`m` grid, and the rounding bound named. Without a computed `δ_m` from a search you ran, do not conclude `δ > 0`.

### Required countermodel

Item 2 and item 3 together: the same numerical demand, two carriers, exclusion in one and a witness in the other.

### Deliverable

One Markdown note with the five proofs. Lean is optional and must be standalone. A mutually-unbiased-basis claim needs its own equations, stated and proved, or it stays out of the note.

### Do not claim

Do not claim a uniform positive lower bound for a class of extensions unless the class and the margin are defined and the bound is proved. Do not claim that every repaired defect reappears elsewhere. Do not select the Monster group.

---

## Prompt 7 — When a comparison can be a new argument

### Mission

Give a typed rule under which a comparison result can be admitted as a new argument of a later construction. The idempotent singleton, the period-two toggle, and the one-step halt are controls. They must remain non-growing under the rule.

### Theorem to prove

Define a judgement `Novel(c, h)` for a comparison result `c` at a history `h`, with three clauses:

1. `c` is typed as an argument the next constructor accepts;
2. `c` is not identical, under the admitted reading, to an expression already available;
3. admitting `c` preserves a named list of obligations.

Prove that an idempotent singleton, with `C(A, A)` indistinguishable from `A` or ill-typed as a new argument, fails `Novel`. Prove that the period-two toggle (`toggle_period_two` in the successor-growth note) has no unbounded orbit. Prove that the halting step (`halt_reaches_none`) reaches an absorbing `none` in one step. Prove one positive example in which `Novel` holds: name the type, the reading, the new expression, and the obligation that stays.

Successor growth under a strict successor law on host `Nat` may be cited as a host fact. It is not a theorem about the toggle or the halt. `SRC-20261213-024-prf-successor-growth.pdf` is the one-page refusal of that transfer.

### Required countermodel

At least two of the three controls, written out, each failing `Novel` for a stated clause. A rule that declares every comparison result novel is a failed delivery.

### Deliverable

One Markdown note with the judgement, the positive example, and the controls. Standalone Lean is welcome. Quiescence, meaning every recorded demand is satisfied, must stay distinct from absence of a successor. The canonical witness already separates them.

### Do not claim

Do not claim a generator derived from the bare mark. Do not claim a unique sequence named `Sⁿ`. Do not claim that totality of a step function selects growth, a cycle, a halt, or quiescence.
