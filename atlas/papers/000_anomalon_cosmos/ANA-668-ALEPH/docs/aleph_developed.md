# Aleph — developed solutions

This note is the handoff for five sources. Sections 1–6 are the Woland solutions. Sections 7–12 are the theorems added by the GLM synthesis witness. Section 13 is the criterion algebra in `archive/archive_aleph/src-20261213-026-trn-criterion-algebra.md`. Section 14 is the reply in `responses_glm.md`. Section 15 is the lift/forget report in `responses_aleph.md`. Definitions and proofs are the content.

Labels:

- **Excerpt.** The statement is a theorem in a file under `archive/`. That build was not rerun here.
- **Receipt.** The claim is the text of `archive/archive_glm/src-20261213-g19-rct-build-receipt.txt`. That `lake build` was not rerun.
- **Argument.** The proof is the one written in this note.
- **Supplied.** The proof text is in `archive/archive_aleph/src-20261213-026-trn-criterion-algebra.md`, in `responses_aleph.md`, or in the Lean probe at the end of `responses_glm.md`. None of those files was compiled. An argument in §13 or §15 is a reading of that text. It is not a receipt that the text typechecks. The arguments in §14 are proved in this note from the definitions written there.
- **Cited.** The synthesis names an owner that is not in the vendored package.
- **Open.** The claim is named and unproved.

`Admission` is the Woland event that changes availability. Aleph `Terms` is the parameter of what a result holds on. The criterion order `le` in §13 is neither of those.

`archive/archive_aleph/src-20261213-026-trn-criterion-algebra.md` repeats one block three times. Lines 1–304 and lines 305–608 are the same text, SHA-256 `4BE10166E52A3D3C61FEF3CB5F3ABA057164D9F977A66F3D5BEE2E5502B458CA`. Lines 609–911 are that text without the trailing blank line. Section 13 develops the block once.

Woland sources are under `archive/archive_aleph/`. The GLM package is under `archive/archive_glm/`. Each manifest maps archive names to the filenames originally read.

---

## 1. Collision, joint repair, and the size of a response

### 1.1 Definitions

Let `X`, `R`, and `Q` be types. A **report** is a function `π : X → R`. A **demand** is a function `ν : X → Q`.

The pair `(a, b)` is an **obstruction** for `(π, ν)` when

\[
\pi(a)=\pi(b)\quad\text{and}\quad\nu(a)\ne\nu(b).
\]

`(π, ν)` **factors** when there exists `d : R → Q` such that `ν = d ∘ π`.

The **joint** is `J(x) = (π(x), ν(x))`, so `J : X → R × Q`.

A **certificate** is the report, the demand, the two points, and the two receipts `π(a) = π(b)` and `ν(a) ≠ ν(b)`.

### 1.2 The collision blocks every decoder

**Theorem (Excerpt, `archive/archive_aleph/src-20261213-015-wit-aleph-canonical.lean`, `obstruction_blocks_factorization`).** An obstruction pair implies that `(π, ν)` does not factor.

**Proof.** Suppose `d ∘ π = ν` and `π(a) = π(b)`. Then `ν(a) = d(π(a)) = d(π(b)) = ν(b)`.

**Theorem (Excerpt, same file, `postprocessing_preserves_collision`).** If `(a, b)` obstructs `(π, ν)` and `f : R → T`, then `(a, b)` obstructs `(f ∘ π, ν)`.

Deterministic postprocessing of the report cannot split a collision that the demand still separates.

**Theorem (Excerpt, `injective_report_has_no_collision`).** If `π(a) = π(b)` implies `a = b`, then `(π, ν)` has no obstruction pair, for every `ν`.

**Theorem (Excerpt, `first_coordinate_loses_second`).** Projection onto the first factor of `Bool × Bool` does not factor the second factor. The certificate is `(false, false)` and `(false, true)`.

### 1.3 The joint is a repair, and it is least on the image

**Theorem (Excerpt, `joint_retains_and_resolves`).** Both `π` and `ν` factor through `J`, by the two product projections.

**Theorem (Excerpt, `joint_kernel`).** `J(a) = J(b)` if and only if `π(a) = π(b)` and `ν(a) = ν(b)`.

**Theorem (Excerpt, `joint_least`).** Let `ρ : X → T` be a report, and suppose there exist `p : T → R` and `q : T → Q` such that `p ∘ ρ = π` and `q ∘ ρ = ν`. Then `J` factors through `ρ`, via `t ↦ (p(t), q(t))`.

This leastness is leastness of retained distinctions: any report that still supports both decoders separates every pair that `J` separates. The decoder `t ↦ (p(t), q(t))` is one total function built from the supplied `p` and `q`. Another pair `(p', q')` that agrees with `(p, q)` on the image of `ρ` and disagrees off that image is a second mediator. The theorem does not force those mediators to agree off the image.

**Theorem (Excerpt, `repeated_demand_adds_no_distinction`).** Replacing `π` by `J` and demanding `ν` again yields the same kernel as `J`. A repeated demand adds a duplicate coordinate.

**Theorem (Excerpt, `strict_refinement_of_certificate`).** On a certificate, `π` merges the two points and `J` separates them.

### 1.4 What the absence of a pair gives

**Theorem (Argument).** If `(π, ν)` has no obstruction pair, then

\[
\pi(a)=\pi(b)\implies\neg\neg\bigl(\nu(a)=\nu(b)\bigr).
\]

**Proof.** `π(a) = π(b)` together with `ν(a) ≠ ν(b)` would be an obstruction pair.

Equality on `Q` is **stable** when `¬¬(u = v)` implies `u = v`. Decidable equality is stable. With stability, absence of an obstruction pair is fibre constancy: equal reports carry equal demands.

Fibre constancy does not by itself exhibit a total decoder `d : R → Q`. On the image of `π` the demand is constant, so a decoder exists there once a preimage can be chosen and the constant value read off. Off the image, `d` needs a value in `Q` for every unrealized report. An empty `Q` with a nonempty set of unrealized reports blocks every total decoder even when `X` itself has no collision. A stored certificate is the pair and the two receipts. The proposition `¬ Factors π ν` does not contain those receipts.

Section 7 is that gap as a proved boundary: a decoder implies fibre constancy with no extra hypothesis, and a total decoder from fibre constancy spends `Nonempty Q`. Section 13 reads an obstruction pair as a merge certificate of `id` from demand-sameness to report-sameness. Fibre constancy is reflection of that `id`. A decoder on report values is a further object.

### 1.5 Response alphabet and recovery alphabet

Let `I` be a set of `n ≥ 2` cases. Let the actions be `{a_i : i ∈ I}`.

**Family E.** Action `a_i` is lawful at case `j` exactly when `j ≠ i`.

**Family O.** Action `a_i` is lawful at case `j` exactly when `j = i`.

A **failure certificate** is a set `S ⊆ I` such that no action is lawful at every case in `S`. A **response** is a function `r` from cases to actions such that `r(j)` is lawful at `j`. Its alphabet is the image of `r`. A **recovery** of the case is an injective report on `I`. Its alphabet has size `n` when the cases are separated.

**Theorem (Argument).** For family E the unique minimum failure certificate is `I`, of size `n`. The minimum response alphabet has size `2`. A response alphabet of size `1` is impossible. A recovery of the case has alphabet `n`.

**Proof.** Action `a_i` fails at `i`, so no action is lawful on all of `I`. For each `k`, the action `a_k` is lawful on `I \ {k}`. Every proper subset is therefore not a failure certificate, and `I` is the unique minimum one.

Fix `i ≠ j`. Define `r(i) = a_j` and `r(k) = a_i` for `k ≠ i`. Then `a_j` is lawful at `i`, and `a_i` is lawful at every `k ≠ i`. The image has two actions. A constant response would be one action lawful on all of `I`, and there is none.

Separating `n` cases takes `n` report values.

**Theorem (Argument).** For family O every two-element set is a failure certificate, and no singleton is. The unique lawful response is `r(i) = a_i`, so the response alphabet has size `n`. That response already recovers the case.

**Proof.** On `{i}` the action `a_i` is lawful. On `{i, j}` with `i ≠ j`, action `a_i` fails at `j`, action `a_j` fails at `i`, and every other action fails at both. At case `i` the only lawful action is `a_i`.

The two-letter response in family E uses the test "is the case equal to `i`?". That test is part of the construction. A function `r` written in the host language is available inside the admitted calculus only when the test and the two actions are admitted.

The same split is recorded in `archive/archive_aleph/src-20261213-014-syn-erasure-report.md`: failure-certificate size, response alphabet, and recovery alphabet are `(n, 2, n)` for family E and `(2, n, n)` for family O. The proofs above are the development of that table.

---

## 2. The commitment lattice for readings

### 2.1 Definitions

A **frame** is a list of glyphs. A **reading** is a relation `R` on frames. The commitments, with the names used in `archive/archive_aleph/src-20261213-015-wit-aleph-canonical.lean`, are:

| Code | Lean name | Content |
|---|---|---|
| K1 | `reflR` | `R(x, x)` |
| K2 | `symmR` | `R(x, y)` implies `R(y, x)` |
| K3 | `transR` | `R(x, y)` and `R(y, z)` imply `R(x, z)` |
| K4a | `distinctive` | `R([a], [b])` implies `a = b` |
| K5 | `frameSeparating` | `x ≠ []` implies `¬ R([], x)` |
| K6 | `multiplicityRespecting` | `R(x, y)` implies equal occurrence counts for every glyph |
| K7 | `orderRespecting` | `R(x, y)` implies `x = y` as host lists |

K7 is full presentation faithfulness. It is stronger than preservation of order alone. The Lean name `orderRespecting` is this K7 predicate as written.

The **faithful** reading is list equality. The **multiset** reading identifies frames with the same occurrence counts. The **set** reading identifies frames that contain the same glyphs, ignoring count and order. The **coarsest** reading relates every pair. The **vacuous** reading relates no pair.

`directedR` relates `x` to `y` when `x = y`, or when `x = []` and `y` is a singleton. `nontransR` relates `x` to `y` when `x = y`, or exactly one of them is empty. `bridgeR a` collapses the singleton `[a]` to `[]` and leaves every other frame fixed. `mergeR` collapses `[A, B]` to `[A, A]` and leaves every other frame of the two-glyph alphabet fixed.

### 2.2 What follows from what

**Theorem (Argument).** K1 and K7 together are list equality: `R(x, y)` if and only if `x = y`. Consequently they imply K2, K3, K4a, K5, and K6.

**Proof.** K7 gives the forward direction. K1 gives `R(x, x)`, hence the backward direction. List equality is symmetric and transitive, separates singletons, sends a related empty frame only to the empty frame, and preserves occurrence counts.

K7 alone is the forward direction. Reflexivity is what puts the diagonal back. The seven rows are therefore not an independent inventory.

**Theorem (Excerpt, `minimalDistinction`).** K1 and K4a give `R([a], [b])` if and only if `a = b`.

**Theorem (Excerpt, `faithfulUnique`).** K1 and K7 give `R(x, y)` if and only if `x = y`. This is the excerpt form of the collapse above.

**Theorem (Excerpt, `symmetryIsACommitment`).** For any glyph `a`, `directedR` satisfies K1 and K3 and fails K2. The witness is `R([], [a])` without `R([a], [])`.

**Theorem (Excerpt, `transitivityIsACommitment`).** For distinct glyphs `a` and `b`, `nontransR` satisfies K1 and K2 and fails K3. The chain is `R([a], [])` and `R([], [b])` without `R([a], [b])`.

**Theorem (Excerpt, `equivalenceAloneDecidesNothing`).** The coarsest reading satisfies K1, K2, and K3, and fails K4a. An equivalence can relate every pair.

**Theorem (Excerpt, `symmetryNeededForQuotients`).** K1 and K3 do not yield the quotient transport law "if `R(x, y)` then `R(x, z)` if and only if `R(y, z)`". `directedR` is the countermodel. **Excerpt `quotientCoherence`:** K2 and K3 do yield that transport law.

**Theorem (Excerpt, `vacuous_negative_commitments`).** The vacuous reading satisfies K2, K3, K4a, K5, and K6, and fails K1. A reading that never says "same" satisfies every implication whose hypothesis is a positive sameness judgment.

### 2.3 Paired models

Each pair agrees on the commitments named in the row and disagrees on the target question. Withholding a commitment leaves that question open. It does not force a weaker reading to drop the distinction.

| Target question | Separates | Identifies | Shared commitments | Excerpt |
|---|---|---|---|---|
| Does `[A]` match `[A, A]`? | faithful | set | K1–K5 (`MinimalDiscipline`) | `multiplicityUnderdetermined` |
| Does `[A, B]` match `[B, A]`? | faithful | multiset | K1–K6 (`MultisetDiscipline`) | `orderUnderdetermined` |
| Does `[A, A]` match `[A, B]`? | multiset | merge | multiset side has K1–K6; merge side has K1–K5 | `contentUnderdetermined` |
| Does `[]` match `[A]`? | faithful | bridge at `A` | both have K1–K4a; faithful also has K5 | `voidUnderdetermined` |

**Theorem (Excerpt, `presentationLosesDistinctness`).** Every faithful identification is a set identification, and the set reading identifies `[A]` with `[A, A]` while the faithful reading does not. Passing to the coarser reading loses a distinction the finer reading had. Singleton frames of different glyphs stay apart under the set reading, because each glyph fails to occur in the other singleton.

### 2.4 Counting

Let `t_n` be the frame of `n` copies of one glyph `A`.

**Theorem (Excerpt, `countingEmerges`, `rep_inj`).** Under the faithful reading, `R(t_n, t_m)` if and only if `n = m`.

**Theorem (Excerpt, `countingDoesNotEmergeWithoutMultiplicity`).** Under the set reading, `R(t_n, t_m)` whenever `n ≥ 1` and `m ≥ 1`.

**Theorem (Excerpt, `appendPresentsAddition`).** Concatenation of these tallies presents addition of the host numbers: `t_{n+m}` is `t_n` followed by `t_m`.

The host supplies `Nat`, list recursion, and addition. The reading decides whether the tally frames keep those numbers apart. A reading that fails K6 can still separate other frames. The set-reading collapse is a collapse of pure repetition of one glyph.

---

## 3. Minimum erasure

### 3.1 Live proofs and lawful withdrawal

The carrier of the calculus is a set `X` of conclusions and a set `R` of rule tokens. A rule has an arity, a premise for each argument slot, and an output. A **tree** is either a leaf labelled by a conclusion or a node labelled by a rule whose children are trees of its premises. The **tokens used** by a tree are its leaves and its rule nodes.

A stock `A` is a predicate on tokens. A tree is **live** for `A` when every token it uses lies in `A`. The **closure** `Cl(A)` is the inductive predicate generated by admitting a conclusion-token in `A` and by firing a rule-token in `A` whose premises are already closed. A predicate `P` is **safe** for a negative predicate `N` when no conclusion lies in both.

**Theorem (Excerpt, `archive/archive_aleph/src-20261213-022-wit-support.lean`, `sound` and `replay`).** A conclusion lies in the closure of the stock cut by a withdrawal `W` when some tree of that conclusion is live for the original stock and uses no token that `W` marks, and conversely.

**Theorem (Excerpt, same file, `lawful`).** For negatives `N` and required positives `K`, the cut stock is safe for `N` and still derives every member of `K` if and only if every live tree of every negative meets `W`, and every positive has a live tree that misses `W`.

The file proves this by rewriting safety of the cut closure as the hitting condition (`hitting`, via `replay`) and applying `replay` to each member of `K`.

A loop rule `x ⇒ x` with no seed derives nothing. With a seed it admits trees of every finite depth (`cycle`, `unboundedTrees` in the same file). Finite token stocks are what make search over withdrawals a finite search. A revision that adds a new proof is a new closure problem. Deleting a stored tree while leaving its tokens live does not remove the conclusion.

**Theorem (Excerpt, `completion`).** Some model of the stock is safe for `N` if and only if the least closure of the stock is already safe for `N`. Extra conclusions beyond the least closure are not required for safety, and they cannot restore safety once the least closure has hit `N`.

**Theorem (Excerpt, `greatestNegative`).** Inside a fixed negative family `N`, relative to a fixed positive predicate `P`, the greatest safe sub-family is `N(x) ∧ ¬P(x)`.

**Theorem (Excerpt, `survives`).** If a clash is derivable, a map sends the old negatives into the new negatives, and the old closure is modelled by pulling a new predicate back along that map, then the new predicate is not safe for the new negatives. An enlargement that preserves the supporting tokens and the conflicting negative carries the clash forward.

The companion reflection principle is elementary. If no point of a carrier `X` satisfies a goal, and `i : X → Y` is injective, then every point of `Y` that satisfies the goal lies outside `i(X)`. That sentence does not construct the outside point.

### 3.2 Two Boolean systems

Tokens are three seeds `A`, `B`, `C`. Masks are Booleans `(cut A, cut B, cut C)`.

**System 1.** Both of the following are available, and `X` is prohibited: a derivation of `X` from `A` and `B` together, and a derivation of `X` from `C`. In `archive/archive_aleph/src-20261213-018-wit-prices.lean` the predicate `source` is `(cut A ∨ cut B) ∧ cut C`.

**Theorem (Excerpt, `sourceMin`).** Every mask in `source` has size at least `2`. The masks of size exactly `2` are `{A, C}` and `{B, C}`. Every such mask cuts `C`. Enumerating the eight masks in the listed order selects `{A, C}`. Enumerating in reverse order selects `{B, C}`.

Both cuts are minimum for unit cost. The enumeration is a tie-break, not a further mathematical constraint.

**System 2.** The two ground rules are `A ∧ B ⇒ X` and `A ∧ C ⇒ X`, both rule tokens kept, and `X` is prohibited. The predicate `clean` is `(cut A ∨ cut B) ∧ (cut A ∨ cut C)`.

**Theorem (Excerpt, `link` and `exact`).** With both rules on, `X` is underivable if and only if the mask is `clean`. The Boolean safety test matches closure.

**Theorem (Excerpt, `tradeoff`).**

| Constraint | Attained masks |
|---|---|
| `clean`, unit cost | minimum size `1`, only `{A}` |
| `clean`, prices `4` on `A` and `1` on `B` and on `C` | unique mask of price at most `2`, namely `{B, C}` |
| protect `A` (so `A` is not cut) and stay `clean` | only `{B, C}` |
| protect `A` and `B` and stay `clean` | no mask (`impossible`) |
| `clean`, and the mask is contained in `{B, C}` | only `{B, C}` |

Keeping `A` forces the cut of both `B` and `C` once `A` itself cannot be cut. Protecting `A` and `B` leaves the rule `A ∧ B ⇒ X` live.

**Theorem (Excerpt, `ruleOnly`).** Turning both rule tokens off, and cutting nothing, leaves `X` underivable. With `C` already cut, turning off only the rule `A ∧ B ⇒ X` also leaves `X` underivable. Justification withdrawal and seed withdrawal are different operations. Erasing a saved proof while leaving the rule and the seeds live permits the proof to be built again.

### 3.3 When the closure determines the withdrawal

A stock `B` is **feasible** for an original stock `A`, mandatory tokens `D`, negatives `N`, and positives `K` when `D ⊆ B ⊆ A`, every rule token of `A` remains in `B`, the closure of `B` is safe for `N`, and the closure of `B` contains `K`. It is **maximal** when no strictly larger feasible stock sits between it and `A`.

**Theorem (Excerpt, `archive/archive_aleph/src-20261213-019-wit-retention.lean`, `retainedExactly`).** In a maximal feasible stock, a seed `x` is retained if and only if `x` belonged to `A` and `x` is still derivable from the stock.

**Theorem (Excerpt, `uniqueFromClosure`).** For two maximal feasible stocks, their closures contain the same conclusions if and only if the stocks contain the same tokens.

The file's proof uses two facts. Rule tokens of `A` sit in every feasible stock, by the `fixed` field. On seeds, `retainedExactly` rewrites membership as derivability. Equal closures give equal derivability and therefore equal seeds.

Equal closures do not determine a non-maximal stock. Illustration from the erasure report: rule `A ⇒ B`, prohibit `C`. Cutting `C` and cutting `{B, C}` can share a closure of the remaining seeds while the withdrawals differ. Maximality is a hypothesis of the uniqueness theorem, and that illustration omits it.

**Theorem (Excerpt, `greatestTest`).** Given one feasible stock, a greatest feasible stock exists if and only if the closure of the union of all tokens that appear in some feasible stock is safe for `N`.

In system 1 the seeds `A` and `B` are each retainable in some size-`2` cut, and their union restores the proof through `A` and `B`. The union test fails, so there is no greatest retained stock. There are two maximal ones.

Positive additive prices make a cost-minimum stock inclusion-minimal among the feasible stocks: a redundant token would add a positive price. A zero price can admit a redundant deletion. On a fixed finite stock with unit costs, maximum retained count and minimum deleted count describe the same cut.

### 3.4 Five statuses, and no scalar ranking

**Excerpt, `archive/archive_aleph/src-20261213-020-wit-boundary.lean`.** The five statuses are `absent`, `positive`, `negative`, `prohibited`, and `clash`. The current bit-pair `read` is:

| Status | read |
|---|---|
| absent | `(false, false)` |
| positive | `(true, false)` |
| negative | `(false, true)` |
| prohibited | `(false, true)` |
| clash | `(true, true)` |

The current bits identify `negative` with `prohibited`. The one-step evolution `add` sends `absent` and `positive` to `positive`, `negative` and `clash` to `clash`, and `prohibited` to `prohibited`. The pair `(read s, read (add s))` separates all five. **Theorem `five`:** equal views imply equal statuses.

Withdrawn and never admitted are the historical forms of this split. An availability bit records whether an expression is live now. It does not record whether a withdrawal occurred. **Excerpt, `availability_alone_loses_history`** in the canonical witness: a sample state has `0` withdrawn and `3` never admitted, and the availability bit is false for both.

**Theorem (Excerpt, `noScalar`).** There is no function `f` from `ℕ × ℕ` to `ℕ` such that `f(x) ≤ f(y)` implies `x₁ ≤ y₁` and `x₂ ≤ y₂`.

**Proof.** Either `f(0, 1) ≤ f(1, 0)` or the reverse. The first alternative forces the second coordinate `1 ≤ 0`. The second alternative forces the first coordinate `1 ≤ 0`.

A scalar can encode a pair. No total scalar ranking reflects every componentwise comparison. Observation cost, repair cost, and admission cost are different coordinates for the same reason: a single optimum number does not select which repair attained it. System 1 has two size-`2` cuts.

### 3.5 The publish, erase, extend trace

The machine in `archive/archive_aleph/src-20261213-023-wit-run.lean` has state `(gone, extra, recorded)`, goals `safe`, `partner`, and `record`, and moves `erase`, `extend`, and `publish`.

From the definitions in that file:

- `safe` holds when the gone-mask is `clean` for system 2.
- `record` holds when the state is recorded and `A` is not gone.
- `partner` holds when `A` is gone, or `B` remains, or `C` remains, or `extra` is set. While `A` is live, the partner goal asks for `B`, `C`, or the fresh partner.
- `erase w` is enabled when `w` strictly contains the current gone-mask.
- `publish` is enabled when `A` is live and the state is not yet recorded.
- `extend` is enabled when `extra` is still false.
- A policy that pins `A` refuses any successor in which `A` is gone. Recorded evidence stays recorded. A state that is already `safe` stays `safe`.

**Theorem (Argument).** Start from seeds `A, B, C` live, nothing recorded, no fresh partner. The following three moves are enabled and meet the stated goals under a policy that pins `A` and does not pin `B`.

1. **Publish.** `A` is live and nothing is recorded, so publish is enabled. The successor is recorded and `A` remains, so `record` holds. No seed is cut. The step changes the recorded bit.
2. **Erase `{B, C}`.** The mask strictly contains the empty gone-mask, so the erase is enabled. The successor is `clean` and still has `A`, so `safe` holds and the pin on `A` holds. `partner` fails: `A` is live, `B` and `C` are gone, and `extra` is false.
3. **Extend.** Publish is now disabled because the state is recorded. Erasing `A` as well is refused by the pin. Extend is enabled. The successor sets `extra`, which meets `partner`, and it does not restore `B` or `C`, so the system-2 derivation of `X` stays blocked.

The extension meets a goal the erasure opened. It does not remove a clash. A policy that also pins `B` refuses the erase of `B`. The file names that dead end `terminal`. **Excerpt `twoOrders`:** another order of the first two repairs reaches the same endpoint. The endpoint does not determine the history.

**Excerpt `changed`:** every step of this machine leaves a state different from its start, because the goal failed before the step and holds after it.

A one-step menu has a certified optimum or a certified refusal. **Excerpt, `archive/archive_aleph/src-20261213-021-wit-search.lean`, `optimal`:** on a finite list, `best` returns a minimum-price success, or `none` when no entry succeeds. **Excerpt `refused`:** if the list contains every candidate and `best` returns `none`, every candidate fails. **Excerpt `persistent`:** a negative preserved by every single step is preserved by every finite history.

Rule 0 is the witnessed failure that makes a step legal: the goal does not hold yet. Rule 1 is search inside the enabled moves. Rule 2 is the demand that internal moves be excluded before an extension is selected. In the trace above, after the erase, the internal erases that remain are refused by the pin, and extend is the remaining enabled move. A minimum over a one-step menu is not a minimum over histories. Two locally cheap steps can form a history that is not cheapest among histories, and `twoOrders` already shows two histories with the same endpoint.

---

## 4. Joint preservation

This section proves the countermodel requested in `archive/archive_aleph/src-20261213-009-trn-joint-obstruction.md`. The proof is an argument of this note. No supplied Lean file contains it.

### 4.1 The maps

Let `G = ℤ/4ℤ × ℤ/2ℤ` and `H = ℤ/2ℤ`, with componentwise addition.

Write `ε : ℤ/4ℤ → ℤ/2ℤ` for the parity map: `ε(0) = ε(2) = 0` and `ε(1) = ε(3) = 1`. It is a homomorphism. Write `2b` for the element of `ℤ/4ℤ` that is `0` when `b = 0` and `2` when `b = 1`.

Define

\[
F(a,b)=\varepsilon(a)+b,\qquad \sigma(a,b)=(a+2b,\, b).
\]

**Theorem (Argument).** `F : G → H` is a surjective homomorphism. `σ` is an automorphism of `G` and an involution. `F ∘ σ = F`. The action induced by `σ` on `H` is the identity.

**Proof.** `F((a, b) + (a', b')) = ε(a + a') + (b + b') = ε(a) + ε(a') + b + b'`. Surjectivity: `F(0, 0) = 0` and `F(1, 0) = 1`.

`σ((a, b) + (a', b')) = (a + a' + 2(b + b'), b + b') = σ(a, b) + σ(a', b')`, because `2(b + b') = 2b + 2b'` in `ℤ/4ℤ`. The second coordinate is copied, and the first is translated by a function of the second, so `σ` is injective. An injective endomorphism of a finite group is an automorphism. Applying `σ` twice adds `2b` twice, and `2b + 2b = 0` in `ℤ/4ℤ`, so `σ` is an involution.

`ε(2b) = 0`, so `F(σ(a, b)) = ε(a) + b = F(a, b)`.

### 4.2 Two sections, and no common section

A **section** of `F` is a function `s : H → G` with `F(s(y)) = y`. It is **homomorphic** when `s` is a homomorphism. It is **symmetry-preserving** when `σ(s(y)) = s(y)` for every `y`. The downstairs action is the identity, so this is the intertwining law `σ ∘ s = s`.

**Theorem (Argument).** The fibre `F⁻¹(1)` is `{(1, 0), (3, 0), (0, 1), (2, 1)}`.

**Proof.** `ε(a) + b = 1`. The four elements are: `(1, 0)` and `(3, 0)`, with `b = 0` and odd `a`; `(0, 1)` and `(2, 1)`, with `b = 1` and even `a`.

**Theorem (Argument).** A homomorphic section exists. A symmetry-preserving section exists. No section is both.

**Proof.** A homomorphism `s` satisfies `s(0) = (0, 0)` and `2 s(1) = (0, 0)`, and `F(s(1)) = 1`. The equation `2(a, b) = (0, 0)` says `2a = 0` in `ℤ/4ℤ`, so `a ∈ {0, 2}`. The elements of order dividing `2` are `(0, 0)`, `(2, 0)`, `(0, 1)`, and `(2, 1)`. Their images under `F` are `0`, `0`, `1`, and `1`. Thus `s(1)` is `(0, 1)` or `(2, 1)`. Both choices extend uniquely to a homomorphic section. In particular `s(1) = (0, 1)` works.

`σ(a, b) = (a, b)` if and only if `2b = 0` in `ℤ/4ℤ`, which holds exactly for `b = 0`. The fixed points are `(0, 0)`, `(1, 0)`, `(2, 0)`, and `(3, 0)`. Those in the fibre of `1` are `(1, 0)` and `(3, 0)`. The function `s(0) = (0, 0)`, `s(1) = (1, 0)` is a symmetry-preserving section. It is not a homomorphism: `2(1, 0) = (2, 0) ≠ (0, 0)`.

Suppose a section is both. Then `s(1)` lies in the fibre, is fixed by `σ`, and has order dividing `2`. The fixed points in the fibre are `(1, 0)` and `(3, 0)`. For both, twice the element is `(2, 0) ≠ (0, 0)`, so the order is `4`. The order-dividing-`2` points in the fibre are `(0, 1)` and `(2, 1)`, and

\[
\sigma(0,1)=(2,1),\qquad \sigma(2,1)=(0,1).
\]

`σ` swaps them. The two subsets of the fibre are disjoint.

**Corollary (Argument).** Two named preservation constraints suffice to witness the failure. Either constraint alone is satisfiable, so one named constraint from this pair does not witness it.

### 4.3 The intersection shape

Let `ℒ` be a set of sections. For each admitted equation or symmetry `e`, let `A_e ⊆ ℒ` be the set of sections that preserve `e`. A section preserves every member of a family `E` exactly when it lies in `⋂_{e ∈ E} A_e`. A joint lawful section exists exactly when that intersection is nonempty. A finite sub-family whose intersection is empty is a certificate. In the example, `E` has two members, each `A_e` is nonempty, and the intersection is empty.

This is the shape of a common lawful response, once the objects being chosen are sections. Report collision is the special case in which the actions are decoders and the cases are pairs of points. Identifying the two theorems requires three admissions that the example does not silently provide:

1. a presentation of the elements and the relations they satisfy;
2. an operation or symmetry signature, together with evaluation of terms;
3. a carrier whose elements are the candidate sections, admitted as objects that the older comparison and obstruction calculus may take as input.

Until those three are admitted, the intersection theorem and the report-demand theorem are two theorems with the same outline. Section 15 supplies an evaluation theorem and an equation that excludes every operation-preserving section. **Open:** a theorem that carries that equation onto the intersection in this section, or onto report-demand collision.

---

## 5. Enlargement, and the price of admission

### 5.1 Three claims

| Claim | What it says | Witness in this note |
|---|---|---|
| Transported residual | An injective embedding carries a nonzero value to a nonzero value | Any nonzero integer, included into a larger ring, remains nonzero |
| Carrier-relative exclusion | No element of this carrier satisfies the stated equation | No element of `ℤ[ζ₆]` has norm `6` |
| Uniform obstruction | Every carrier in a declared class misses the equation by a positive declared margin | Not proved here for any mutually-unbiased-basis problem |

An embedding can do the first and undo the second at once. A uniform obstruction is a further statement about a class of extensions, with a margin named in advance.

### 5.2 The cyclotomic pair

Let `ζ₆ = e^{2πi/6}`, a root of `x² − x + 1`. Then `ζ₆ + ζ₆⁻¹ = 1` and `ζ₆⁻¹ = 1 − ζ₆`. For `a, b ∈ ℤ` the norm of `a + b ζ₆` is

\begin{align*}
(a + b\zeta_6)(a + b\zeta_6^{-1})
&= a^2 + ab(\zeta_6 + \zeta_6^{-1}) + b^2 \\
&= a^2 + ab + b^2.
\end{align*}

**Theorem (Argument).** There is no `a, b ∈ ℤ` with `a² + ab + b² = 6`.

**Proof.** Modulo `2`, squares are the identity, so the form is congruent to `a + ab + b = a(1 + b) + b`. If `a` and `b` have opposite parity the form is odd. If both are odd it is congruent to `1 + 1 + 1 ≡ 1` modulo `2`. An even value therefore forces both `a` and `b` even. Write `a = 2a'` and `b = 2b'`. The form equals `4(a'² + a'b' + b'²)`, hence is divisible by `4`. The integer `6` is congruent to `2` modulo `4`.

**Theorem (Argument).** Let `ζ₁₂ = e^{2πi/12}`. The element

\[
z = (1 + i)(\zeta_{12} + \zeta_{12}^{-1})
\]

lies in `ℤ[ζ₁₂]` and has norm `6`.

**Proof.** Complex conjugation sends `ζ₁₂` to `ζ₁₂⁻¹`, so `ζ₁₂ + ζ₁₂⁻¹` is fixed by conjugation and equals `2\cos(π/6) = \sqrt{3}`. Also `i = ζ₁₂³`, because `ζ₁₂³ = e^{2πi · 3/12} = e^{πi/2}`. Thus `1 + i` and `ζ₁₂ + ζ₁₂⁻¹` both lie in `ℤ[ζ₁₂]`, and so does `z`. Its norm is `|1 + i|² · |\sqrt{3}|² = 2 · 3 = 6`.

The exclusion is real for `ℤ[ζ₆]`. The same numerical demand is met in `ℤ[ζ₁₂]`. Meeting it repairs that one equation. A fourth mutually unbiased basis in dimension `6` imposes further equations. This pair of rings does not settle those equations.

### 5.3 The finite-grid estimate, recorded and unused

For a residual `δ` on a phase torus and its minimum `δ_m` on the complete order-`m` phase grid, the archive states the estimate

\[
\delta_m - \frac{4\pi}{m} \le \delta \le \delta_m,
\]

under a stated rounding of phases. A certified `δ_m > 16/m` would force `δ > 0` for that residual. No computed `δ_m`, no checked residual, and no checked search domain are in the files read here. The estimate is not applied.

### 5.4 The unit is in the price of admission

**Theorem (Argument).** Let `A` be a unital algebra over `ℂ`. The unital subalgebra generated by the empty set contains the line `ℂ · 1`.

**Proof.** The structure map `ℂ → A` sends `1` to the unit of `A` and is part of the unital algebra structure. Closing under that structure map, before any generator is used, produces every scalar multiple of the unit.

**Theorem (Argument).** Suppose a signature has only positive-arity operations and no constants. The set of terms generated from the empty set of inputs is empty.

The two theorems are the precise form of the last lines of `archive/archive_aleph/src-20261213-025-fig-bolshaya-shtuka.jpg`. Withdrawing generators withdraws generators. The unit remains when the unit was part of the algebra structure admitted in order to speak of generation. The poster's chain from the Monster character formula down through brackets and predicates is a mnemonic for that split. Each intermediate line would need its own admitted rules. Those rules are not derived here, and the Monster group is not selected by the mnemonic.

The same split is already visible in glyph accounting. **Excerpt, `glyphAdmitted` and `glyphCount`:** the count adds one for each of the two named glyphs whose singleton frame is available. Availability of the two-glyph frame `[A, B]` is availability of a different expression. It increments neither counter. A live compound frame can sit beside a zero singleton count. **Excerpt `additiveAccountingLaw`:** under retention of singleton availability the count is nondecreasing, by an explicit nonnegative difference. **Excerpt `S_not_monotone`:** withdrawal of a singleton makes the count fall. The accounting law is retention, not a law of every history.

---

## 6. Successor growth does not transfer

`archive/archive_aleph/src-20261213-024-prf-successor-growth.pdf` is one page. Its title is a request: prove that the successor growth result also holds for the toggle and the halting models. Its text refuses the request.

The page states that `toggle_period_two` is a two-cycle, and that `halt_reaches_none` sends every halting state to an absorbing `none` in one step. Neither model has successor-style unbounded growth. The result `successor_growth_necessary` depends on the strict successor law on `Nat`. It does not transfer to `Bool` or to `Option Bool`. The page says that adding the requested proof would contradict those theorems or require a different model.

The useful solution on that page is the separation. Unbounded iteration under a successor law, a period-two toggle, and a one-step halt are three continuation behaviours. Totality of a step function selects none of them. A later assignment that asks for growth has to name the step law, and it has to leave the toggle and the halt in place as controls.

Quiescence is a fourth behaviour, already separated in the canonical witness. **Excerpt `terminationPossible`:** a quiescent history can satisfy every recorded demand. The file's own scope fence says this is quiescence, not the absence of a further event. Coherence-preserving repetition is a fifth behaviour: admitting an already admitted frame can preserve coherence and add no distinction. A sixth is in §15: a total step on `Nat ⊕ Unit` whose orbit from `inl 0` is the `Nat` summand, while `inr ()` is a fixed point outside that orbit.

---

## 7. The descent boundary

The witness is `archive/archive_glm/src-20261213-g15-wit-synthesis.lean`, against the vendored Init-only slice at revision `44c8016b6aeeeac6b95c7d5e09e56a1899dc4950`. The recorded toolchain is `leanprover/lean4:v4.33.0`. Definitions of the obstruction and of factoring are the ones in §1.

**Theorem (Excerpt, `fiberConstant_of_factors`).** If `π` and `ν` factor, then `ν` is fibre-constant.

**Proof.** From `d ∘ π = ν` and `π(a) = π(b)`, conclude `ν(a) = d(π(a)) = d(π(b)) = ν(b)`. The proof uses the decoder and congruence. This is the same one-line argument as `obstruction_blocks_factorization` in §1.2, read in the forward direction. The file does not call `Classical.choice` in this proof.

**Theorem (Excerpt, `factors_of_fiberConstant`).** Assume `Nonempty Q`. If `ν` is fibre-constant, then `π` and `ν` factor.

**Proof as written.** The decoder on a report value `r` is `ν` of a chosen preimage when a preimage exists, and a chosen default element of `Q` otherwise. On an actual `π(a)`, a preimage exists, namely `a`. Fibre constancy says `ν` of the chosen preimage equals `ν(a)`.

The default is why `Nonempty Q` is a hypothesis. The choice of preimage is why this direction is the classical one. The synthesis cites `Aleph.Discovery.FiberDescent.fiberConstant_not_factors_empty_demand` for the empty-demand counterexample. That file is not in the package. The shape of the gap is the one already in §1.4: fibre constancy does not build a function `R → Q` when `Q` has no element to use off the image.

**Theorem (Excerpt, `factors_iff_fiberConstant`).** With `Nonempty Q`, factoring and fibre constancy are equivalent.

**Theorem (Excerpt, `no_O_iff_fiberConstant`).** There is no obstruction pair if and only if `ν` is fibre-constant.

The file's comment calls this direction constructive. The proof does not match that comment. The forward half takes `π(a) = π(b)` and branches with `by_cases` on `ν(a) = ν(b)`. The crosswalk `archive/archive_glm/src-20261213-g18-syn-crosswalk.tsv` records the footprint `propext`, `Classical.choice`, `Quot.sound` for this declaration. What is axiom-free in the descent block is the decoder-to-constancy direction, and the direct blocking argument `O_blocks_factors`: an exhibited pair is incompatible with every decoder.

**Theorem (Argument).** No obstruction pair means that equal reports imply `¬¬(ν(a) = ν(b))` as soon as one refuses to case-split on equality. With stable equality, that is fibre constancy. A total decoder is a further step, and it is the step that spends `Nonempty Q`.

---

## 8. The kernel pattern

**Kernel relation** of `π`: `π(a) = π(b)`.

**Kernel pattern**, when equality on `R` is decidable: the Boolean function `(a, b) ↦ decide (π(a) = π(b))`.

**Theorem (Excerpt, `kernelPattern_eq_iff`).** Two reports have the same kernel pattern if and only if they identify the same pairs.

**Proof.** Equal Boolean functions agree at each pair, and `decide` recovers the proposition. Conversely, if the relations agree, both `decide` calls are `true` together or `false` together, so the Boolean functions are equal.

The pattern is a normal form for the kernel relation. It is not a normal form for the report values. Two reports can identify the same pairs and take different values. Section 9 is the witness.

**Theorem (Excerpt, `factors_congr_kernel`).** Assume `Nonempty Q`. If `π` and `π'` identify the same pairs, then `ν` factors through `π` if and only if `ν` factors through `π'`.

**Proof.** Fibre constancy mentions the report only through equality of values. The two constancy statements are equivalent. Each is equivalent to factoring by §7, and that equivalence spends `Nonempty Q`.

**Refines:** `p` refines `q` when `p(a) = p(b)` implies `q(a) = q(b)`. A finer report has a smaller kernel.

**Theorem (Excerpt, `postprocess_coarsens`).** `π` refines `g ∘ π`.

**Theorem (Excerpt, `obstruction_persists_coarsening`).** An obstruction pair for a finer report remains an obstruction pair for a coarser report, with the same demand.

**Theorem (Excerpt, `joint_repair`, `joint_coarsest`).** The joint `⟨π, ν⟩` factors the demand, by the vendored `joint_adequate`. Any report that refines both `π` and `ν` refines the joint.

The joint in §1.3 is this joint. `joint_least` is leastness of retained distinctions. `joint_coarsest` is that fact read as refinement of kernels. Postprocessing cannot repair a collision. Refinement can.

The synthesis says the pattern matches `Aleph.FiniteReport.canonicalLabels`. **Cited, open as a bridge.** That owner was read by the investigator and is not in this package. `kernelPattern_eq_iff` does not by itself prove the match. Section 14 shows that a word depending only on the kernel relation assigns one word to `id` and to `not` on `Bool`. A word that returns the value at `true` separates those two reports.

---

## 9. The separating witness

Let vertices and edges be `Fin 3`. The cycle is `0 → 1 → 2 → 0`. Source of edge `e` is `e`. Target of edge `0` is `1`, of `1` is `2`, of `2` is `0`.

`C0` and `C1` are `Fin 3 → ℤ`.

\[
(d_0 f)(e) = f(\mathrm{tgt}\, e) - f(\mathrm{src}\, e),
\qquad
(d_0^{\times 2} f)(e) = 2 \cdot (d_0 f)(e).
\]

**Theorem (Excerpt, `d0_d0twice_same_kernel`).** `d0 f = d0 g` if and only if `d0×2 f = d0×2 g`.

**Proof.** Forward: multiply by `2`. Backward: `2x = 2y` in `ℤ` implies `x = y`, edgewise.

**Theorem (Excerpt, `d0_d0twice_same_demand_content`).** For every demand `C0 → ℤ`, factoring through `d0` and factoring through `d0×2` are equivalent.

This is `factors_congr_kernel` applied to the kernel theorem. `ℤ` is nonempty, so the hypothesis of §8 holds. Every decoding question about these two reports has the same answer.

**The cochain.** Let `liftF` send vertex `v` to its integer value `v.val`. Let `witnessG = d0 liftF`.

**Theorem (Argument).** The three edge values of `witnessG` are `1`, `1`, and `−2`.

**Proof.** Edge `0`: `liftF 1 − liftF 0 = 1`. Edge `1`: `2 − 1 = 1`. Edge `2`: `0 − 2 = −2`.

**Theorem (Excerpt, `witnessG_lifts_through_d0`).** `d0 liftF = witnessG`.

**Theorem (Excerpt, `witnessG_not_through_d0twice`).** No potential `f` has `d0×2 f = witnessG`.

**Proof.** Edge `0` of any doubled difference is even. Edge `0` of `witnessG` is `1`.

**Theorem (Excerpt, `ir1_does_not_determine_ir2`).** The two reports pose the same decoding problems for every demand `C0 → ℤ`, and there exists a cochain in the image of `d0` and outside the image of `d0×2`.

Decoding sees the kernel. Lifting sees the image. The kernel can agree while the image does not. Doubling is invisible to every demand-side question and visible to the question "is this cochain a difference?".

The same arithmetic is the division obstruction the synthesis cites from the ladder: there is no `x : ℤ` with `2x = 1`. That ladder file is not vendored. The 3-cycle proof above does not depend on it. Multiplication by `2` on `ℤ` is injective and not surjective.

Section 13's merge certificate compares two sameness relations. It does not detect this image gap. The kernels of `d0` and `d0×2` agree, so neither kernel relation merges a pair the other separates.

---

## 10. Exactness and the anchor

**Period** of a cochain is the sum of its three edge values. The vendored file is `archive/archive_glm/src-20261213-g10-wit-cycle-period.lean`.

**Theorem (Excerpt, `period_comp_d0_zero`).** `period (d0 f) = 0` for every potential `f`.

**Proof.** The sum `(f1 − f0) + (f2 − f1) + (f0 − f2)` cancels.

**Theorem (Excerpt, `exact_iff_period_zero`).** There exists `f` with `d0 f = g` if and only if `period g = 0`.

**Proof.** Forward: the previous theorem. Backward: anchor vertex `0` at `0`, set vertex `1` to `g(0)`, and set vertex `2` to `g(0) + g(1)`. The edge out of `2` closes because the three edges sum to zero, so `g(2) = −g(0) − g(1)`, which is `0 − (g(0) + g(1))`.

**Theorem (Excerpt, `nonzero_period_not_exact`).** The cochain that is `1` on edge `0` and `0` on the other edges has period `1` and is not exact.

**Theorem (Excerpt, `certifyGluing_authority_none`).** The gluing receipt stores the period, stores whether the period is zero, and stores authority `none`.

A green loop sum is an exactness bit on this cycle. The authority field of that receipt is the constant `none`.

**Theorem (Excerpt, `d0_eq_iff_const_shift`).** `d0 f = d0 g` if and only if there is an integer `c` with `f(v) = g(v) + c` at every vertex.

**Proof.** If the differences agree, take `c = f(0) − g(0)`. The two paths around the triangle transport that difference to vertices `1` and `2`. Conversely, a constant shift cancels in every edge difference.

**Theorem (Excerpt, `unanchored_nonunique`).** The zero potential and the constant potential `1` have the same differences and are not equal.

**Theorem (Excerpt, `anchor_unique`).** If `d0 f = d0 g` and `f(0) = g(0)`, then `f = g`.

**Proof.** The constant in the previous theorem is `f(0) − g(0) = 0`.

Equal differences determine the potential once one vertex is fixed. The anchor is that vertex. Without it, the kernel of `d0` is the constant potentials.

The synthesis cites `0.4.1.12.5.AnchoredCycle` as the general owner. **Cited.** The theorem proved in this package is the 3-cycle case. Section 14 proves the same four facts for an oriented cycle of every length `n ≥ 1`. The name `AnchoredCycle` stays cited.

---

## 11. The two round trips

An **observer** is a difference `δ : X → X → A`, a zero predicate `z : A → Prop`, and three laws: `z(δ(x, x))`, symmetry, and transitivity. The zero relation is `z(δ(a, b))`. It is an equivalence, so it has a quotient. The **class report** sends each point to its class.

**Theorem (Excerpt, `classReport_decode_iff`).** A demand factors through the class report if and only if it is constant on zero-related pairs.

**Proof.** A decoder of the class report pulls back along the quotient map, and quotient soundness turns a zero relation into equal classes. In the other direction, constancy on classes is the hypothesis of `Quotient.lift`, which builds the decoder without a default value. The codomain of the class report is the quotient, so this direction does not spend `Nonempty Q`. It spends `Quot.sound`.

**L** sends a report `π` to the observer whose difference is the pair `(π(a), π(b))` and whose zero predicate is equality of the two components.

**Theorem (Excerpt, `ofReport_zeroRel`).** The zero relation of `L(π)` is the kernel relation of `π`.

**Theorem (Excerpt, `UL_factors`).** Assume `Nonempty Q`. A demand factors through `π` if and only if it factors through the class report of `L(π)`.

Decoding survives the round trip. The report values do not: the class report remembers which pairs `π` identified, and it does not remember the elements of `R`.

**Theorem (Excerpt, `LU_same_decode`).** Two observers with the same zero relation pose the same class-report decoding problems, for every demand.

**The Boolean pair.** `obsId` has difference `0` when the Booleans agree and `1` when they differ, with zero predicate `z = 0`. `obsDouble` has difference `0` or `2` on the same split, with the same zero predicate.

**Theorem (Excerpt, `obsId_obsDouble_same_ZeroRel`).** The two observers have the same zero relation. Both say "zero exactly on the diagonal".

**Theorem (Excerpt, `LU_not_injective`).** The zero relations agree and the difference functions do not. At `(false, true)` the values are `1` and `2`.

`L ∘ U` keeps the quotient and drops the scale of the difference. That is the same split as §9, written for observers instead of cochains.

No adjunction is stated. The proved relationship is the pair of round trips plus the separating witness.

---

## 12. Bridges, and the unpriced split

Each of the following is an excerpt in `archive/archive_glm/src-20261213-g15-wit-synthesis.lean`. Each one says that a vendored predicate is `O`, fibre constancy, or the absence of `O`.

| Declaration | What it identifies |
|---|---|
| `auth_adequate_is_fiberConstant` | `Adequate` is fibre constancy, by `Iff.rfl` |
| `auth_incompleteness_is_DOC` | an `O` pair blocks every `FactorsThrough` authorizer, by `O_blocks_factors` |
| `resolves_is_fiberConstant` | `Resolves` is fibre constancy of the stage report, by `Iff.rfl` |
| `capacity_obstruction_is_O` | a capacity obstruction stores `sameRep` and `diffNeed` |
| `ch03_counting_gives_O` | at glyph count `n` on `Fin (n+1)`, with the capacity hypothesis, the stage report against `id` has an `ExistsPair` |
| `teaching_obstruction_is_O` | the teaching equality obstruction is `O` |
| `quotient_welldefined_iff_no_O` | the pushed need-apartness is irreflexive if and only if there is no `O` pair |
| `woland_depthCert_is_O` | a depth certificate's `obstructs` field is an `O` pair |

`ch03_counting_gives_O` extracts the pair from `ch03_counting_obstruction_at_stage`. It does not recompute the pigeonhole. The vendored module also contains `ch03_counting_forces_minimal_lift`. The receipt includes that module in the successful build. This note does not restate the lift-cost proof.

**Theorem (Excerpt, `free_or_paid`).** Assume `Nonempty Q`. Either `π` and `ν` factor, or an obstruction pair exists.

The proof assumes there is no decoder, assumes there is no pair, invokes `no_O_iff_fiberConstant`, and then invokes `factors_of_fiberConstant`, contradicting the first assumption. It uses `Classical.byContradiction`. This is the classical unpriced split. It is not the vendored trichotomy `eliminate | minimalLift | stuck`. That trichotomy is an inductive type of steps, carrying a minimality field on `minimalLift`. Section 14 proves a separate dichotomy for a finite list of reports, once fibre-constancy is decidable on that list. **Open:** a theorem that `eliminate`, `minimalLift`, and `stuck` exhaust the admissible stages of an `ExtensionClass`. The prices and the lawful withdrawals of §3 are a different calculus. `free_or_paid` does not select one of them.

**Replacement identity (Excerpt, `aggregate_replaceFirst`, `archive/archive_glm/src-20261213-g11-wit-additive-repair.lean`).** On a list that contains `old`, replacing the first occurrence by `fresh` changes the sum of a contribution by `contribution fresh − contribution old`.

That is a bookkeeping identity for one edit. It does not select which edit to make, and it does not certify a minimum. The copy `archive/archive_glm/src-20261213-g12-wit-additive-repair-copy.lean` is the same 2094 bytes. SHA-256 `F19E88ACDE9324DCD814E049B58216E82A6B25E6D3E6C86C5ECD6E0A87CBDE5A`.

**Receipt, not replayed.** The build receipt says 104 audited declarations, 78 axiom-free, 26 on `propext`, `Quot.sound`, and `Classical.choice` only, `sorry` count 0, Lean 4.33.0, clean `lake build`, exit 0, 17 jobs. Per-declaration footprints in the crosswalk are the investigator's audit of that build. This pass did not repeat it.

The lakefile's phrase "byte-for-byte" is narrower than the synthesis. Section 0.1 of the synthesis records two statement-preserving edits, a `simp` target in `ReportCapacity` and restored universe binders on `depthReport_depth_add`, and one module left out, `DirectedSystem`, because its `Finite` field is a Mathlib declaration. Local lengths that differ from the coverage table are in `archive/archive_glm/src-20261213-g00-manifest.md`. This pass did not diff the vendored files against the pinned revision.

The following stay outside the proved spine.

- Rung universality for the tally, the signed difference, and the ratio. No universal property of those constructions is proved in the synthesis witness. Section 14 proves uniqueness of a group homomorphism that already agrees on a generating image, proves that `2x = 1` has a solution in `ℚ` and none in `ℤ`, and proves that `ℤ[1/2]` is initial among commutative unital rings in which `2` is a unit. Existence of the Grothendieck extension, and initiality of a localization, stay open.
- Exactness past one cycle. Proved here for `Fin 3` and `ℤ`. Section 14 proves the criterion for every oriented cycle length. A complex that is not one cycle stays open.
- A price computed from the kernel. `FiberWidth.exists_side_fin_recoverable_iff` is cited. It is not vendored and not re-proved.
- Quantum substance. `z_obstruction` is cited from a module this package did not vendor. The obstruction pattern is an `O` pair. Matrices and a trace formula are not in the package.
- The Monster. The synthesis reports that listed algebra constraints leave an `S_n` rival. The paper it points to is not in this folder. The report stands as the investigator's citation. Section 5 already keeps the poster as a mnemonic.
- The mark. Vendored emptiness theorems remain what they were. Nothing in the descent block builds a carrier from the mark.
- A proof that `kernelPattern` is `canonicalLabels`, and a proof that `Observer` matches `DiffObs`. Section 14 separates a kernel word from a word that returns values. The owner declaration is still absent.

---

## 13. Criterion algebra

**Supplied** in `archive/archive_aleph/src-20261213-026-trn-criterion-algebra.md`, developed once. The five elaboration risks named there stay open until a build: implicit binders in `mono`, the `Cchain.mono` match on implicit criteria, the `▸` motive in `reflects_forces_same`, the field order in `opaque_example`, and matching on an explicit `Decidable`.

A **same-structure** supplies a carrier `X`, a criterion carrier `A`, a relation `le` on `A`, a sameness `S` indexed by a criterion, a monotonicity law `le α β → S α x y → S β x y`, and reflexivity `S α x x`. It does not assume symmetry, transitivity, or antisymmetry of `le` or of `S`.

For a map `f : X → Y` and criteria `α`, `β`:

- **Transports** means `S α a b` implies `S β (f a) (f b)`.
- **Reflects** means `S β (f a) (f b)` implies `S α a b`.
- **Lossless** means the two sameness statements are equivalent.
- **Merges** means some pair is target-same and not source-same.
- **Splits** means some pair is source-same and not target-same.

**Theorem (Argument, reading `lossless_iff`).** Losslessness is transport and reflection together. Each direction of the biconditional is one contract.

**Theorem (Argument, reading `merges_breaks_reflection` and `splits_break_transport`).** A merge certificate refutes reflection. A split certificate refutes transport. A reflecting map therefore has no merge certificate, and a transporting map has no split certificate.

**Theorem (Argument, reading `reflects_forces_same`).** If `f` reflects and `f a = f b`, then `a` and `b` are source-same.

**Proof.** Reflexivity gives `S β (f a) (f a)`. Equality `f a = f b` rewrites the second argument, so `S β (f a) (f b)`. Reflection returns `S α a b`.

**Theorem (Argument, reading `comp_transports`, `comp_reflects`, and `comp_lossless`).** Transport composes along `le β β'`: monotonicity moves the middle sameness from `β` to `β'`, and the second transport finishes the step. Reflection composes along the opposite inequality `le β' β`. Lossless composition uses both inequalities, because it uses both contracts.

These are sufficient conditions. The file does not prove that two-way refinement is necessary for every composite. It proves that one direction is not enough for one composite, below.

The sentence "two-way refinement is equality of criteria" needs antisymmetry of `le`. `SameStruct` does not assume antisymmetry. That sentence is not a theorem of the supplied file.

### 13.1 Bool models

Threshold sameness on `Bool`: `Sthr α a b` means `a = b` or `α = true`. At `false` this is equality. At `true` every pair is same. Identity sameness `Sid` is equality at every criterion. Chain order: `leChain a b` means `a = false` or `b = true`. Asymmetric sameness `Sasym` holds when `a = b` or `(a = true` and `b = false)`. `SasymR` is the opposite orientation.

**Theorem (Argument, reading `lossless_id`).** The identity is lossless for `Sid` at criterion `false` against itself. Both sides are equality.

**Theorem (Argument, reading `merge_example`).** The constant map to `true`, from `Sid` at `false` to `Sthr` at `true`, merges `true` and `false`. The images are equal, so they are target-same. The sources are not equal, so they are not source-same.

**Theorem (Argument, reading `split_example`).** The identity, from `Sthr` at `true` to `Sid` at `false`, splits `true` and `false`. The source criterion makes every pair same. The target criterion is equality, and `true ≠ false`.

**Theorem (Argument, reading `opaque_example`).** The identity from `Sasym` to `SasymR`, both at criterion `true`, neither transports nor reflects.

**Proof.** The pair `(true, false)` is `Sasym`-same and not `SasymR`-same, so transport fails. The pair `(false, true)` is `SasymR`-same and not `Sasym`-same, so reflection fails. Both certificates are exhibited. The file does not define a predicate `Opaque`. `Merges` and `Splits` together imply both contract failures, by the refutation theorems. The converse, from the two negations to the two certificates, is not definitional.

**Theorem (Argument, reading `transport_comp_needs_refinement`).** Identity transports `Sthr` at `true` into `Sthr` at `true`, and transports `Sthr` at `false` into `Sid` at `false`. Identity does not transport `Sthr` at `true` into `Sid` at `false`. The threshold structure's `le` is equality, so `true` is not `≤ false`.

**Proof of the failed transport.** `Sthr true true false` holds because the criterion is `true`. `Sid false true false` is `true = false`.

**Theorem (Argument, reading `lossless_comp_needs_both`).** On the chain structure, with threshold sameness, the identity is lossless at `false` against `false`, and lossless at `true` against `true`. The chain has `false ≤ true` and not `true ≤ false`. The identity is not lossless from criterion `false` to criterion `true`.

**Proof.** At a fixed criterion the two sides use the same sameness, so the identity is lossless. `leChain false true` holds because the left criterion is `false`. `leChain true false` would require `true = false` or `false = true`. For the composite, `Sthr true true false` holds, and `Sthr false true false` does not, so the reflection direction from `false` to `true` fails. The missing fact is the opposite inequality. The example does not exhibit two distinct criteria that refine each other.

### 13.2 Certificates and decidable sameness

**Theorem (Argument, reading `no_merge_gives_double_neg`).** If there is no merge certificate, and `f a`, `f b` are target-same, then `¬¬(S α a b)`.

**Proof.** A failure of source sameness, together with the target sameness, would be a merge certificate.

**Theorem (Argument, reading `no_split_gives_double_neg`).** If there is no split certificate, and `a`, `b` are source-same, then `¬¬(S β (f a) (f b))`.

**Theorem (Argument, reading `stable_of_decidable`).** If there is no merge certificate, source sameness of the pair is decidable, and the images are target-same, then the pair is source-same.

**Proof.** On the positive branch the decision is the result. On the negative branch the double negation is contradicted.

The dual `stable_of_decidable'` upgrades a split-free checker when target sameness is decidable. The shape matches §1.4 and §7: absence of an exhibited pair yields double negation, and a decision or a stability law is what returns the positive statement. A total decoder still spends `Nonempty Q`. The criterion theorem does not remove `Classical.choice` from `factors_of_fiberConstant`.

### 13.3 Dictionary with the obstruction

Let `S_π(a, b)` mean `π(a) = π(b)`, and let `S_ν(a, b)` mean `ν(a) = ν(b)`.

**Theorem (Argument).** A merge certificate of `id` from `S_ν` to `S_π` is an obstruction pair. Reflection of that `id` is fibre constancy. Transport of that `id` is the sentence "equal demands imply equal reports."

**Proof.** A merge pair is target-same and not source-same: `π(a) = π(b)` and `ν(a) ≠ ν(b)`. Reflection says target-same implies source-same: equal reports imply equal demands. Transport says source-same implies target-same: equal demands imply equal reports.

**Theorem (Argument).** A nontrivial kernel is a different merge. It is a merge certificate of `id` from equality on `X` to `S_π`: some `a ≠ b` with `π(a) = π(b)`. An obstruction pair needs the demand to separate that pair. An injective report has no obstruction pair for any demand (§1.2) and can still fail transport from `S_ν` to `S_π`, because two points can carry the same demand and different report values.

Factoring is existence of `d : R → Q` with `d ∘ π = ν`. Losslessness of `id` on `X` talks about pairs in `X`. It does not build a function on unrealized report values. The joint of §1.3 remains the repair that retains both coordinates.

---

## 14. Kernels, finite prices, and one cycle of any length

**Source.** `responses_glm.md`. The reply had no Lean toolchain and did not open the archive, so its receipt table, the label-word match, the Grothendieck existence half, the localization property, and the name `AnchoredCycle` stay **cited** or **open** as that file left them. The proofs below are arguments from the definitions in this section. The Lean probe at the end of the reply is **supplied**. It was not compiled. Its one comment offers `Nat.succ_inj` as another spelling of `Nat.succ.inj`.

The reply's ten declaration footprints were not printed. The receipt in §12 stays a receipt that was not rerun. Nothing in this section is a `#print axioms` line.

### 14.1 Kernel agreement is injectivity on the image

Let `π : X → A` and `μ : A → A`. Write `μπ` for `μ ∘ π`.

**Theorem (Argument).** The relations `π x = π y` and `μ(π x) = μ(π y)` agree for all `x, y` if and only if `μ` is injective on the image of `π`.

**Proof.** If the relations agree, equal values of `μ` on the image come from equal values of `π`, which is injectivity on that image. If `μ` is injective on the image, congruence gives one direction and injectivity gives the other. No addition, no group law, and no difference operator enters.

Global injectivity of `μ` is a sufficient special case. The probe's `kernel_iff_of_inj` is that special case. Its `kernel_agrees_iff` is the unpacking of the biconditional above.

**Theorem (Argument).** If `μ a ≠ v` for every `a`, then `μ(π x) ≠ v` for every `x`.

**Proof.** Apply the hypothesis at `a = π x`. The probe's `image_missed` is this line.

**Corollary (Argument).** `Nat.succ` is injective and misses `0`, so `succ ∘ π` has the kernel of `π`, and `0` lies outside its image. Doubling on `ℤ` is injective, and `1` is not in its image. The cochain `(1, 1, −2)` of §9 is therefore a value of `d0` on no potential of the doubled report. The archived declaration `ir1_does_not_determine_ir2` was not reopened for this sentence. The name is descriptive.

**Control.** `μ = id` has the same kernel and the same image. Kernel agreement leaves the image free. It does not force the images to differ.

### 14.2 A kernel word does not return the values

**Theorem (Argument).** Suppose a word `W` on reports satisfies `ker π = ker π' → W(π) = W(π')`. If `μ` is injective on the image of `π`, then `W(π) = W(μπ)`.

**Proof.** The previous theorem gives `ker(μπ) = ker π`.

On `Bool`, `id` and `not` are both injective, so both kernels are equality, and `id true = true` while `not true = false`.

**Corollary (Argument).** A word that returns the value at `true` separates `id` from `not`. A word that depends only on the kernel relation assigns them the same word. Doubling separates image membership from the kernel of `d0` for the same reason: §9 already gives those two reports the same kernel, and `1` lies in one image only.

The synthesis cites `canonicalLabels_eq_iff` as the owner of this pattern. That declaration is not in the archive. Whether the corpus word returns values, or only the kernel relation, is open until its text is on the page. The match stays open. The value-returning reading of a kernel word is the corollary above.

### 14.3 A finite list has a cheapest factoring report, or none

Throughout this subsection, `Factors(r, q)` means fibre-constancy: `r x = r y` implies `q x = q y`. This is the predicate the reply prices. It becomes the existence of a decoder when `Nonempty` of the demand codomain is assumed, and that direction is the choice boundary of §7. The argument here uses the fibre-constancy spelling.

Fix a list `L` of reports `X → R`, a demand `q : X → V`, and a cost `c` taking values in `ℕ`.

- `Eliminate(r)` means `Factors(r, q)`.
- `Minimal(r)` means `r` occurs in `L`, `Factors(r, q)`, and `c(r) ≤ c(r')` whenever `r'` occurs in `L` and factors `q`.
- `Stuck` means no member of `L` factors `q`.

**Theorem (Argument).** Assume `Factors(r, q)` is decidable for every member of `L`. Then either `Stuck` holds, or some member of `L` is `Minimal`. The two alternatives exclude each other.

**Proof.** Induction on `L`. The empty list satisfies `Stuck`, and it has no member to be `Minimal`.

For `r₀ :: L'`, the induction hypothesis gives `Stuck` on `L'` or a `Minimal` member `r*` of `L'`. Decide whether `r₀` factors.

If `r₀` does not factor and `L'` is stuck, the cons list is stuck. If `r₀` does not factor and `r*` is minimal on `L'`, then `r*` is minimal on the cons list: every factoring member of the cons list already lay in `L'`.

If `r₀` factors and `L'` is stuck, `r₀` is the only factoring member, so the cost bound holds vacuously. If `r₀` factors and `r*` is minimal on `L'`, compare the two costs. The order on `ℕ` is total. When `c(r₀) ≤ c(r*)`, transitivity of `≤` moves the bound from `r*` to `r₀`. When `c(r*) ≤ c(r₀)`, the old bound and this comparison make `r*` minimal on the cons list.

A `Minimal` witness factors and lies in `L`, so it excludes `Stuck`.

**What the three names do.** `Eliminate(r)` speaks about one report. `Stuck` speaks about `L`. The empty list is stuck, and a report outside the list may still factor `q`. A current report may factor while every member of `L` fails. Those two sentences can be true together. The exclusive pair is `Stuck` and the existence of a `Minimal` member.

**Equal costs.** Let `X = Bool`, `q = id`, `L = [not, id]`, and let `c` be the constant `3`. Both reports are injective, so both are fibre-constant for `id`. Both cost `3`. Each is `Minimal`. The theorem supplies a cheapest cost. It supplies no unique report. Two tasks with different sole actions of cost `1` have the same cheapest cost and no common choice.

**Decidability is the hypothesis the reply's wording leaves out.** The reply says the induction uses no case split on an arbitrary proposition, and that finiteness of `L` is what removes classical logic. The case split in the proof is whether the head factors. That split is a decision procedure under the hypothesis of the theorem. Without the hypothesis it is excluded middle on fibre-constancy. Finiteness of `L` removes the quantifier over all functions that `free_or_paid` branches on with `Classical.byContradiction`. It does not, by itself, decide fibre-constancy on an arbitrary carrier. On `Bool`, equality is decidable and the countermodels above are covered.

This dichotomy is not the vendored `EvolutionStep`. There `eliminate` is a lawful lift of added-glyph cost `0`, `minimalLift` carries a positive glyph cost and a lower bound, and `stuck` quantifies over admissible lawful lifts. Those lifts are not given as a finite list of functions. Exhaustiveness of the three constructors stays open, as in §12.

A minimum over one list is a minimum over that list. Section 3 and the history prompts already keep a minimum over histories as a separate claim.

### 14.4 One oriented cycle, of length `n`

Vertices `v₀, …, v_{n-1}`, edges `e_i : v_i → v_{i+1}` with `v_n := v₀`, every edge oriented toward increasing index. Potentials take values in `ℤ`. The difference is `(δp)(e_i) = p(v_{i+1}) − p(v_i)`. The period is the sum of the `n` edge values.

**Theorem (Argument).** For every `n ≥ 1`:

1. The period of a difference is `0`.
2. A cochain is a difference if and only if its period is `0`.
3. Equal differences differ by a constant potential.
4. Equal differences and one shared vertex value give equal potentials.

**Proof.** The period of `δp` telescopes to `p(v_n) − p(v₀) = 0`.

If the period of `g` is `0`, set `p(v₀) = 0` and `p(v_k) = ∑_{i < k} g(e_i)`. Interior edges reproduce `g`. The closing edge has difference `−∑_{i < n−1} g(e_i)`, which equals `g(e_{n−1})` because the whole sum is `0`.

If `δp = δp'`, then `p − p'` is constant along each edge, hence constant on the cycle by induction on the vertex index. Anchoring that constant at `v₀` kills it.

**Orientation.** The closing equation uses the chosen direction of `e_{n−1}`. If that edge runs from `v₀` to `v_{n−1}` and its cochain value is still called `g(e_{n−1})`, the closing equation is `∑_{i < n−1} g(e_i) − g(e_{n−1}) = 0`.

**Length 1.** The only edge is a loop. Its difference is `0`. The criterion says the cochain value on that loop is `0`.

**Length 3.** Items 2–4 are the statements excerpted in §10 as `exact_iff_period_zero`, `d0_eq_iff_const_shift`, and `anchor_unique`. The identification with the unopened owner `AnchoredCycle` stays cited. The cochain `(1, 1, −2)` has period `0` and equals `δp` for `p = (0, 1, 2)`. The cochain `(1, 0, 0)` has period `1`.

**Countermodel before the anchor.** The constant potentials `1` and `0` have the same differences and are not equal. This is `unanchored_nonunique` at every `n`.

The telescoping proof is the exactness criterion for this one cycle. On a complex with two independent cycles, the period of one of them is one linear condition. Section 10 already records that a green period on the triangle is an exactness bit for that triangle. The reply's sentence that period zero fails to be sufficient whenever the first cohomology is nonzero is too wide: this cycle's first cohomology is nonzero, and period zero is still sufficient here. Sufficiency for a larger complex is open.

### 14.5 Two universal properties, and one equation

**Theorem (Argument).** Let `M` be a monoid, `G` a group, and `φ : M → G` a monoid homomorphism. Suppose every element of `G` is a finite word in elements `φ(m)` and their inverses. If two group homomorphisms `G → H` agree on the image of `φ`, they are equal.

**Proof.** Induction on word length. A homomorphism preserves products and inverses, so the values on generators determine the values on words.

Uniqueness uses generation. It does not construct `G` or `φ`. The Grothendieck property, existence included, stays open. The reply did not open an owner file for it.

The localization sentence — initial among algebra maps sending a chosen set of elements to units — is stated in the reply and not proved. It stays open.

**Theorem (Argument).** There is no `k ∈ ℤ` with `2k = 1`. In `ℚ` the element `1/2` is a solution.

**Proof.** If `k ≥ 0`, then `2k = 0` or `2k ≥ 2`. If `k < 0`, then `2k ≤ −2`.

**Theorem (Argument).** Under cross-multiplication, `(1, 2)` and `(2, 4)` name one rational: `1 · 4 = 2 · 2`. Both pairs satisfy `2x = 1` after the usual equivalence. The equivalence class is one solution. The pairs are two encodings. Solvability in a larger carrier does not pick an encoding, and it does not state a universal property.

**Theorem (Argument).** Let `R` be a commutative unital ring and `f : ℤ → R` a unital ring homomorphism such that `f(2)` is a unit. There is a unique unital ring homomorphism `φ : ℤ[1/2] → R` extending `f`.

**Proof.** Any such `φ` sends `1/2` to the inverse of `f(2)`, and sends `a / 2^k` to `f(a) · f(2)^(−k)`. That formula is well-defined: `a / 2^k = b / 2^m` in `ℤ[1/2]` means `a · 2^m = b · 2^k` in `ℤ`. It preserves addition and multiplication, and it extends `f`. The ring `ℚ` inverts `3` as well. The inclusion of `ℤ[1/2]` into `ℚ` is a further localization. "Solved in `ℚ`" and "initial among commutative unital rings in which `2` is a unit" are different claims. The second is this theorem.

### 14.6 The authority field

A receipt in the probe stores a period in `ℤ`, a green bit, and an authority of type `Option`. 

**Theorem (Argument, reading `authority_cannot_separate`).** If two receipts store the same authority value, every function of that field agrees on them.

**Proof.** Congruence in the authority coordinate.

On the archive's gluing receipt the authority is the constant `none` (§10). Every function of that field is constant on those receipts. The exact cochain `(1, 1, −2)` and the inexact cochain `(1, 0, 0)` are not separated by it.

**Second shape, prose in the reply, not in the probe.** Store authority as a `Bool`, and let both cochains claim `true`, with periods `0` and `1`. The authority values agree. On this cycle the periods disagree, so one cochain is exact and the other is not.

The bit that matches exactness on this cycle is the period. A green period authorizes no action, no physical readout, and no repair on a larger complex. This Boolean is fibre-constancy of no demand. It is not `Factors` in the sense of §7.

### 14.7 What this reply leaves open

The build was not replayed. The ten footprints named in the reply's first table were not printed. `canonicalLabels_eq_iff` was not opened. Existence of the Grothendieck group, and the localization property, were not opened. The name match with `AnchoredCycle` was not checked. The probe was not compiled.

---

## 15. Lift, forget, and the priced repair

**Supplied** in `responses_aleph.md`. The report says Lean 4.35.0, `import Init` only, and no `sorry`. No `lake build` was run for that report or for this note. The author flags three elaboration points for a first compile: `cases` on a `Sum` equality in `unreachable`, the four-case `decide` checks `g4_sq_no_fixed` and `nonsplit_report_hom`, and definitional `exact` steps in `hom_ev`, `represents_comp`, and `gen_iff_induction`. The five roles in that report are one reasoning process. They are not independent agents.

A **report** is `f : X → Y`. **Represents** means some `s : X → X` has `f ∘ s = t ∘ f`. **Factors** means some `q' : Y → V` has `q = q' ∘ f`. The second is the descent of §1. The first is a demand read as an endomorphism of the report's codomain.

**Theorem (Argument, reading `represents_image` and `represents_of_selector`).** If `t` is representable over `f`, then every `t(f x)` lies in the image of `f`. The converse uses an explicit selector of preimages. It is not inferred from the image condition alone.

**Theorem (Argument, reading `represents_comp`).** Representable endomorphisms are closed under composition.

### 15.1 The two failures are separate

**Image gap.** `gapF : Bool → Bool × Bool` sends `b` to `(b, false)`. `gapT` sends `(a, b)` to `(a, true)`.

**Theorem (Argument, reading `image_without_fiber`).** `gapF` is injective, and `gapT` is not representable over `gapF`.

**Proof.** The first component determines `b`, so `gapF` is injective. Suppose `s` represents `gapT`. The second component of `gapF(s false)` is `false`. The second component of `gapT(gapF false)` is `true`.

**Fibre collision.** `constF : Bool → Unit` is constant. `constQ` is the identity on `Bool`.

**Theorem (Argument, reading `fiber_without_image`).** `constQ` does not factor through `constF`. Every endomorphism of `Unit` is representable over `constF`.

**Proof.** A decoder `Unit → Bool` would send `()` to both `false` and `true`. The only endomorphism of `Unit` is the identity, and any `s : Bool → Bool` satisfies `constF(s x) = t(constF x)` because both sides are `()`.

An injective report can fail to lift an endomorphism. A collapsing report can fail to carry a demand while every endomorphism of its codomain lifts. A collision test does not see the first failure. An image test does not see the second.

### 15.2 An equation is a third shape, and the unit is data

Terms are a variable, a constant, or one application of the unary operation. Evaluation uses the signature's constant and operation.

**Theorem (Argument, reading `hom_ev`).** A map that preserves the constant and the operation commutes with evaluation of every term.

**Theorem (Argument, reading `no_hom_section_of_equation`).** If a term equation holds for every assignment in `B` and fails for every assignment in `A`, then no operation-preserving section of a report `A → B` exists.

**The Bool model.** Identify `Bool × Bool` with `ℤ/4ℤ` by `(false, false) = 0`, `(true, false) = 1`, `(false, true) = 2`, `(true, true) = 3`, and

\[
(a,b)\cdot(a',b') = (a \oplus a',\; b \oplus b' \oplus (a \land a')).
\]

`g4 = (true, false)` is the class of `1`. Downstairs, `z2` is `Bool` with constant `false` and operation `not`. The split operation flips the first bit and keeps the second. The nonsplit operation is left multiplication by `g4`. Both signatures use the constant `(false, false)` and the report `π₁`.

**Theorem (Argument).** Left multiplication by `g4`, done twice, sends `(a, b)` to `(a, ¬b)`.

**Proof.** One step sends `(a, b)` to `(¬a, b ⊕ a)`. The second step sends that pair to `(a, (b ⊕ a) ⊕ ¬a)`. The bit `a ⊕ ¬a` is `true`, so the second coordinate is `¬b`.

So `g4²(x) ≠ x` for every `x`. Downstairs, `not (not b) = b`. The equation `suc(suc(var 0)) = var 0` holds for every assignment downstairs and fails for every assignment upstairs.

**Theorem (Argument, reading `split_has_hom_section` and `nonsplit_no_hom_section`).** `b ↦ (b, false)` is an operation-preserving section of the split signature. The nonsplit signature has none.

The two signatures share the carrier, the constant, and the report. The admitted operation is what the lifting sees. This is the period obstruction of §4 written as one term equation. It does not identify that equation with the intersection of §4.3, and it does not identify it with a report collision.

**The unit, on a different signature.** Let `Y = Bool` with operation `not`, and let `X = Bool × Bool` with operation `(a, b) ↦ (¬a, b)`. The report is the first projection. It preserves the operation. Both

\[
s_\top(b) = (b, \mathsf{true}), \qquad s_\bot(b) = (b, \mathsf{false})
\]

preserve the operation and the report.

**Theorem (Argument, reading `unit_is_data`).** `s_⊤(true) = (true, true)` and `s_⊥(true) = (true, false)`. The two sections are not equal.

**Theorem (Argument, reading `unit_admission_is_single`).** There is no pair `c` equal to both `s_⊤(false)` and `s_⊥(false)`.

Preserving the report and the admitted operation leaves the second coordinate free. That coordinate is the data of the section. These two sections are both homomorphic. The two sections in §4.2 are not: one is homomorphic and the other is fixed by `σ`, and no section is both. The arithmetic `196884 = 196883 + 1` is host arithmetic. Section 5 already keeps the poster as a mnemonic.

### 15.3 A repair that keeps the old action is not a repair

**Theorem (Argument, reading `no_repair_keeps_old_image`).** Suppose `t` is not representable over `f`. Suppose `f'`, `t'`, embeddings `i` and `j`, and a representing `s'` satisfy `f' ∘ i = j ∘ f`, `t' ∘ j = j ∘ t`, and `j` is injective. If there is a function `s : X → X` with `s'(i x) = i(s x)` for every `x`, then `f ∘ s = t ∘ f`.

**Proof.** Representability of `s'` at `i x`, transport along `i`, and the two compatibility equations give `j(f(s x)) = j(t(f x))`. Injectivity of `j` cancels `j`.

Read the other way: a resolution whose action on the old points is the transport of an old function already represented `t` downstairs. The hypothesis supplies `s`. The theorem does not build `s` from the bare statement "every old point lands in the old image."

**The priced repair.** On `X ⊕ Y`, `reedF` is `f` on the left summand and the identity on the right. `reedS` sends `inl x` to `inr (t(f x))` and `inr y` to `inr (t y)`.

**Theorem (Argument, reading `repair_possible` and `repair_moves_old_points`).** `reedF ∘ reedS = t ∘ reedF`, and `reedF(inl x) = f x`. Every old point is sent to the right summand.

This repair exists for every `f` and `t`. It does not preserve an old action on old points. The report's matrix calls it a minimum extension. The same report's closing list refuses a minimality claim. Existence is the theorem. Minimality is not.

A stationary reading remains available. `¬ Represents f t` is a fact about the presentation. It becomes a constraint on the shape of a resolution only together with the commitment that some `s'` must represent the demand and that the old report and the old action stay in place. Drop that commitment and doing nothing still leaves the fact in place.

### 15.4 A step, a stock, and a kept value

**Theorem (Argument, reading `gen_iff_induction`).** A point generates the carrier under iteration of `S` if and only if every predicate that holds at the point and is stable under `S` holds everywhere.

**Theorem (Argument, reading `unreachable`).** Define `Su` on `Nat ⊕ Unit` by `inl n ↦ inl (n+1)` and `inr u ↦ inr u`. The iterate of `Su` from `inl 0`, taken `n` times, is `inl n`. The point `inr ()` is not in that orbit. `Su` does not generate the carrier from `inl 0`, and the induction principle at `inl 0` fails.

`Su(inr ()) = inr ()`. A total step can fix a point and still miss it from the other summand. This is the boundary named in §6, with the orbit written out.

**Freshness.** `Fresh α` says every finite list misses some element of `α`.

**Theorem (Argument, reading `fresh_no_cover`).** A fresh carrier has no finite list that contains every element.

**Theorem (Argument, reading `not_fresh_bool`).** `Bool` is not fresh. The list `[false, true]` contains both elements.

A selector that returns an element outside its argument list yields freshness, and iteration of that selector yields arbitrarily long duplicate-free lists whose length is the iteration count. The report records two converses it does not use: "no finite cover implies fresh" uses excluded middle, and "fresh implies a selector" uses choice. Freshness is not a generator of unbounded stock.

**Hit and Keeps.** `Hit live ev` says some live point is sent to `true`. `Keeps` says the new evaluation agrees with the old one on the old live points.

**Theorem (Argument, reading `resolution_needs_preservation`).** The identity does not hit `true` on the live set `{false}`. Widening the live set to all of `Bool` and keeping the identity does hit `true`, and it keeps the old value at `false`. Restricting to `{false}` and using `not` hits `true` at `false`, and it does not keep the old value there.

Meeting the demand is one contract. Keeping the old evaluation is another. The second resolution meets the demand and drops the retained value.

### 15.5 What remains open

The report does not produce the first report. `Represents`, `Factors`, and the reification commitment are relative to a report already admitted. `edge_gives_two` says a witnessed irreflexive relation has distinct endpoints. It does not supply the relation. The generator of the first demand stays open, as in the index.

The cocycle calculus for a change of section is not in the supplied Lean. The glyph-stock minima of §1 and §3 are not re-proved here. Nothing in §15 depends on them.

---

## 16. Discipline for the next proof

A continuation prompt in `aleph_prompts.md` may use a theorem marked Excerpt or Argument in this note as a premise. It may not upgrade an **Open** row of the index into a premise. Supplied text in `archive/archive_aleph/src-20261213-026-trn-criterion-algebra.md`, in `responses_aleph.md`, and in `responses_glm.md` is not a premise that the Lean typechecks. A mechanization should import the statement it claims to replay, keep host `Nat`, lists, and equality on the host side of the ledger, and report axiom dependencies from a build that was actually run.

Rounds 1–3 of `aleph_prompts.md`, and the seven assignments in `glm_prompts.md`, are retired. Their theorems sit in the sections named above. Their refusals still bind, and they are listed in the truncated prompt files. The one new prompt asks for the text of `canonicalLabels_eq_iff`, which this archive does not contain. Supplied text in `responses_glm.md` is not a premise that the probe typechecks.

The first demand, a unique `Sⁿ`, a history-sensitive repair calculus, a single obstruction theorem covering sections and reports, and a Monster selection remain open. So do the text of `canonicalLabels`, `DiffObs`, existence of the Grothendieck extension, the localization property, exactness past one cycle, exhaustiveness of the vendored `EvolutionStep` constructors, side-width, `OWE-05`, a generator from the bare mark, compilation of §13, compilation of §15, and compilation of the probe in `responses_glm.md`. The solutions above are the part that can be handed on as mathematics.
