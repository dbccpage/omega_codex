# Aleph — continuation prompts

## Round 1

Seven assignments. Each one is meant to be copied alone. Premises are the theorems in [`aleph_developed.md`](aleph_developed.md), §§1–6. The open rows in [`archive/aleph_index.md`](archive/aleph_index.md) are not premises.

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

Successor growth under a strict successor law on host `Nat` may be cited as a host fact. It is not a theorem about the toggle or the halt. `archive/archive_aleph/src-20261213-024-prf-successor-growth.pdf` is the one-page refusal of that transfer.

### Required countermodel

At least two of the three controls, written out, each failing `Novel` for a stated clause. A rule that declares every comparison result novel is a failed delivery.

### Deliverable

One Markdown note with the judgement, the positive example, and the controls. Standalone Lean is welcome. Quiescence, meaning every recorded demand is satisfied, must stay distinct from absence of a successor. The canonical witness already separates them.

### Do not claim

Do not claim a generator derived from the bare mark. Do not claim a unique sequence named `Sⁿ`. Do not claim that totality of a step function selects growth, a cycle, a halt, or quiescence.

---

## Round 2

Seven assignments. Each one is meant to be copied alone. Premises are the theorems marked Excerpt or Argument in [`aleph_developed.md`](aleph_developed.md), §§7–13. The open rows in [`archive/aleph_index.md`](archive/aleph_index.md) are not premises. The supplied Lean in `archive/archive_aleph/src-20261213-026-trn-criterion-algebra.md` is not a premise that the file typechecks. Round 1 is unchanged. [`glm_prompts.md`](glm_prompts.md) remains the GLM assignments.

Shared rules for every prompt:

- Work in a standalone note or a standalone Lean project. Do not edit `fm/lean` unless a later human assignment says so.
- Mark each claim as excerpt, argument, supplied, cited, or open, as the index defines those words.
- A `#print axioms` line counts only if the build that produced it was run for that delivery.
- `Admission` is the Woland availability event. Aleph `Terms` is the parameter of what a result holds on. The criterion order `le` is neither.
- Do not identify a nontrivial kernel, an obstruction pair, fibre constancy, and a decoder. Developed §13.3 keeps them apart.

---

## Prompt 1 — Compile the criterion block once

### Mission

The criterion algebra is supplied three times in `archive/archive_aleph/src-20261213-026-trn-criterion-algebra.md` and developed once in §13. Extract one Lean file from the code block in lines 1–304. Compile it, or record that the toolchain is unavailable.

### Theorem to prove

No new theorem. The assignment is the audit of the supplied file. Record which of these five elaboration risks fire:

1. Implicit binders in `SameStruct.mono`.
2. The `Cchain.mono` match on implicit criteria.
3. The `▸` motive in `reflects_forces_same`.
4. The field order in `opaque_example`.
5. Matching on an explicit `Decidable` in `stable_of_decidable`.

### Required countermodel

None. If a declaration the developed note called an argument fails to elaborate, the note and the binary disagree, and the delivery must say so.

### Deliverable

One Markdown note: command, Lean version, exit code, and a table of declaration to axioms for `lossless_iff`, `reflects_forces_same`, `comp_transports`, `comp_reflects`, `comp_lossless`, `transport_comp_needs_refinement`, `lossless_comp_needs_both`, and `stable_of_decidable`. If `lake` cannot run, say that. Do not copy the response's "not a receipt" forward as a new run.

### Do not claim

Do not claim the uncompiled text already typechecks. Do not claim a corpus-wide axiom audit. Restore original GLM filenames from `archive/archive_glm/src-20261213-g00-manifest.md` only if this prompt is combined with a replay of the GLM receipt, and do that replay in a scratch copy.

---

## Prompt 2 — Opaque is two certificates

### Mission

The supplied file exhibits a map that neither transports nor reflects. It does not define `Opaque`.

### Theorem to prove

Define `Opaque` as `Merges ∧ Splits`. Prove that an opaque map fails both transport and reflection. Prove that `¬ Reflects` yields a `Merges` witness from an explicit pair, or from decidable target sameness together with a failure of reflection. Prove that the bare negation `¬ Reflects`, with no pair and no decision, does not by itself display the certificate.

### Required countermodel

Keep `opaque_example`: the identity from `Sasym` to `SasymR` at criterion `true`. Write both pairs, `(true, false)` and `(false, true)`.

### Deliverable

A standalone note or Lean file with the definition, the two implications, and the example.

### Do not claim

Do not claim that every failure of reflection is already a stored merge certificate. Do not add symmetry of `S` to `SameStruct`.

---

## Prompt 3 — Obstruction dictionary

### Mission

Developed §13.3 states the dictionary. Mechanize it, and separate the sentence that is not a decoder.

### Theorem to prove

On one carrier, let `S_π(a, b)` mean `π(a) = π(b)` and `S_ν(a, b)` mean `ν(a) = ν(b)`.

1. A merge certificate of `id` from `S_ν` to `S_π` is an obstruction pair.
2. Reflection of that `id` is fibre constancy.
3. Transport of that `id` is "equal demands imply equal reports."
4. A nontrivial kernel is a merge certificate of `id` from equality on `X` to `S_π`, and that certificate is not an obstruction pair until the demand separates the two points.

### Required countermodel

One example where equal demands imply equal reports, and no total decoder `R → Q` exists. The image of the report may miss a value, and `Q` may be empty only when the domain of the decoder is nonempty. One example where the report is injective, so there is no obstruction pair, and transport from `S_ν` to `S_π` still fails.

### Deliverable

A note with both examples written out. Lean may use `Bool` and `Empty`.

### Do not claim

Do not call transport of that `id` by the name `Factors`. Do not call a nontrivial kernel an obstruction pair.

---

## Prompt 4 — Two lossless steps

### Mission

Replay the composition law and the chain countermodel with the Bool values written out.

### Theorem to prove

1. Transport of a composite uses `le β β'` and monotonicity of the middle sameness.
2. Reflection of a composite uses `le β' β`.
3. Lossless composition uses both inequalities.
4. On `Cchain`, the identity is lossless at `false` against `false` and at `true` against `true`, `false ≤ true`, `true ≰ false`, and the identity is not lossless from `false` to `true`. Name the pair `(true, false)` and which contract fails.

### Required countermodel

The composite in item 4. A comment that one-way refinement is dangerous, without the pair, is a failed delivery.

### Deliverable

One note. For each Bool pair that the proof mentions, write the source sameness and the target sameness as a true or false sentence.

### Do not claim

Do not state an operad associativity law. Do not claim that two-way refinement is necessary for every composite in every same-structure. The theorem is sufficiency, plus this one composite.

---

## Prompt 5 — The double-negation ceiling

### Mission

The criterion file and the descent boundary have the same ceiling. Write both, and keep the decoder step visible.

### Theorem to prove

1. No merge certificate, plus target sameness of the images, yields `¬¬` of source sameness.
2. Decidable source sameness upgrades that to source sameness.
3. No obstruction pair yields `¬¬` of equal demands. Stable equality on `Q` upgrades that to fibre constancy.
4. A total decoder from fibre constancy still requires `Nonempty Q` and a value off the image.

### Required countermodel

A fibre-constant report whose codomain of demands is empty and whose report type is nonempty, if you can inhabit the function types, or a precise statement of why those types cannot be inhabited together. Do not fill the gap by choosing a default that `Q` does not have.

### Deliverable

One note with the four proofs. Quote the footprint of `factors_of_fiberConstant` as source-reported unless you print axioms from a build you ran.

### Do not claim

Do not remove `Classical.choice` from `factors_of_fiberConstant` by citing `stable_of_decidable`. Do not call `no_O_iff_fiberConstant` constructive.

---

## Prompt 6 — Antisymmetry is extra

### Mission

The supplied essay says that in a discrete criterion algebra, two-way refinement is equality of criteria. `SameStruct` does not assume antisymmetry. Prove the missing hypothesis, and test `leChain`.

### Theorem to prove

1. If `le` is reflexive, transitive, and antisymmetric, then `le β β'` and `le β' β` imply `β = β'`. Under that hypothesis, `comp_lossless` asks for equal middle criteria.
2. Decide whether `leChain` on `Bool` is a partial order. Check reflexivity, transitivity, and antisymmetry on all four pairs.
3. State whether `lossless_comp_needs_both` exhibits two distinct mutually related criteria.

### Required countermodel

If you claim that two-way refinement can hold for distinct criteria, give the relation and the two criteria. If every relation you check is antisymmetric, say that the slogan's extra room is not witnessed by `leChain`, and leave a non-antisymmetric model as open.

### Deliverable

One note with the four-pair table for `leChain` and the one-line use of antisymmetry.

### Do not claim

Do not treat the essay's "discrete algebra" sentence as already proved. Do not add antisymmetry to the definition of `SameStruct`.

---

## Prompt 7 — Image is not a merge of kernels

### Mission

The cochain `(1, 1, −2)` separates `d0` from `2 · d0` by image. Their kernels agree. Write that separation in the vocabulary of §13, and stop at the cycle the proof names.

### Theorem to prove

1. `d0 f = d0 g` if and only if `2 · d0 f = 2 · d0 g`, for potentials `Fin 3 → ℤ`.
2. The edge values of `d0` on the potential `v ↦ v.val` are `1`, `1`, and `−2`.
3. No potential has doubled difference equal to that cochain, because edge `0` would be even.
4. The two kernel relations therefore merge the same pairs. The witness is not a merge certificate of one kernel relation against the other. It is an image fact: the cochain is a value of `d0` and not a value of `2 · d0`.

### Required countermodel

The constant potential `1` against the zero potential: equal differences, unequal potentials, before any anchor. This shows what the kernel of `d0` itself contains. It is not the separator between `d0` and `2 · d0`.

### Deliverable

One note with the four edge computations written as integers. Lean may target `Fin 3`.

### Do not claim

Do not claim exactness for a complex other than this cycle. Do not claim that agreement of kernels is losslessness of the two reports as maps into the cochain type. Losslessness would also match images.
