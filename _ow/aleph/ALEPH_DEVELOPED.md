# Aleph — developed solutions

This note takes the ideas that survived the Woland rounds and writes the solutions. Definitions and proofs are the content. Broader programme language from the transcripts is left in the archive.

Labels: **Excerpt** means the statement is a theorem in a file under `archive/`. That Lean build was not rerun here. **Argument** means the proof is the one written in this note. **Open** means the claim is named and unproved.

Sources are cited by their archive names. The manifest maps those names to the filenames originally read.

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

**Theorem (Excerpt, `SRC-20261213-015-wit-aleph-canonical.lean`, `obstruction_blocks_factorization`).** An obstruction pair implies that `(π, ν)` does not factor.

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

The same split is recorded in `SRC-20261213-014-syn-erasure-report.md`: failure-certificate size, response alphabet, and recovery alphabet are `(n, 2, n)` for family E and `(2, n, n)` for family O. The proofs above are the development of that table.

---

## 2. The commitment lattice for readings

### 2.1 Definitions

A **frame** is a list of glyphs. A **reading** is a relation `R` on frames. The commitments, with the names used in `SRC-20261213-015-wit-aleph-canonical.lean`, are:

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

**Theorem (Excerpt, `SRC-20261213-022-wit-support.lean`, `sound` and `replay`).** A conclusion lies in the closure of the stock cut by a withdrawal `W` when some tree of that conclusion is live for the original stock and uses no token that `W` marks, and conversely.

**Theorem (Excerpt, same file, `lawful`).** For negatives `N` and required positives `K`, the cut stock is safe for `N` and still derives every member of `K` if and only if every live tree of every negative meets `W`, and every positive has a live tree that misses `W`.

The file proves this by rewriting safety of the cut closure as the hitting condition (`hitting`, via `replay`) and applying `replay` to each member of `K`.

A loop rule `x ⇒ x` with no seed derives nothing. With a seed it admits trees of every finite depth (`cycle`, `unboundedTrees` in the same file). Finite token stocks are what make search over withdrawals a finite search. A revision that adds a new proof is a new closure problem. Deleting a stored tree while leaving its tokens live does not remove the conclusion.

**Theorem (Excerpt, `completion`).** Some model of the stock is safe for `N` if and only if the least closure of the stock is already safe for `N`. Extra conclusions beyond the least closure are not required for safety, and they cannot restore safety once the least closure has hit `N`.

**Theorem (Excerpt, `greatestNegative`).** Inside a fixed negative family `N`, relative to a fixed positive predicate `P`, the greatest safe sub-family is `N(x) ∧ ¬P(x)`.

**Theorem (Excerpt, `survives`).** If a clash is derivable, a map sends the old negatives into the new negatives, and the old closure is modelled by pulling a new predicate back along that map, then the new predicate is not safe for the new negatives. An enlargement that preserves the supporting tokens and the conflicting negative carries the clash forward.

The companion reflection principle is elementary. If no point of a carrier `X` satisfies a goal, and `i : X → Y` is injective, then every point of `Y` that satisfies the goal lies outside `i(X)`. That sentence does not construct the outside point.

### 3.2 Two Boolean systems

Tokens are three seeds `A`, `B`, `C`. Masks are Booleans `(cut A, cut B, cut C)`.

**System 1.** Both of the following are available, and `X` is prohibited: a derivation of `X` from `A` and `B` together, and a derivation of `X` from `C`. In `SRC-20261213-018-wit-prices.lean` the predicate `source` is `(cut A ∨ cut B) ∧ cut C`.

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

**Theorem (Excerpt, `SRC-20261213-019-wit-retention.lean`, `retainedExactly`).** In a maximal feasible stock, a seed `x` is retained if and only if `x` belonged to `A` and `x` is still derivable from the stock.

**Theorem (Excerpt, `uniqueFromClosure`).** For two maximal feasible stocks, their closures contain the same conclusions if and only if the stocks contain the same tokens.

The file's proof uses two facts. Rule tokens of `A` sit in every feasible stock, by the `fixed` field. On seeds, `retainedExactly` rewrites membership as derivability. Equal closures give equal derivability and therefore equal seeds.

Equal closures do not determine a non-maximal stock. Illustration from the erasure report: rule `A ⇒ B`, prohibit `C`. Cutting `C` and cutting `{B, C}` can share a closure of the remaining seeds while the withdrawals differ. Maximality is a hypothesis of the uniqueness theorem, and that illustration omits it.

**Theorem (Excerpt, `greatestTest`).** Given one feasible stock, a greatest feasible stock exists if and only if the closure of the union of all tokens that appear in some feasible stock is safe for `N`.

In system 1 the seeds `A` and `B` are each retainable in some size-`2` cut, and their union restores the proof through `A` and `B`. The union test fails, so there is no greatest retained stock. There are two maximal ones.

Positive additive prices make a cost-minimum stock inclusion-minimal among the feasible stocks: a redundant token would add a positive price. A zero price can admit a redundant deletion. On a fixed finite stock with unit costs, maximum retained count and minimum deleted count describe the same cut.

### 3.4 Five statuses, and no scalar ranking

**Excerpt, `SRC-20261213-020-wit-boundary.lean`.** The five statuses are `absent`, `positive`, `negative`, `prohibited`, and `clash`. The current bit-pair `read` is:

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

The machine in `SRC-20261213-023-wit-run.lean` has state `(gone, extra, recorded)`, goals `safe`, `partner`, and `record`, and moves `erase`, `extend`, and `publish`.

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

A one-step menu has a certified optimum or a certified refusal. **Excerpt, `SRC-20261213-021-wit-search.lean`, `optimal`:** on a finite list, `best` returns a minimum-price success, or `none` when no entry succeeds. **Excerpt `refused`:** if the list contains every candidate and `best` returns `none`, every candidate fails. **Excerpt `persistent`:** a negative preserved by every single step is preserved by every finite history.

Rule 0 is the witnessed failure that makes a step legal: the goal does not hold yet. Rule 1 is search inside the enabled moves. Rule 2 is the demand that internal moves be excluded before an extension is selected. In the trace above, after the erase, the internal erases that remain are refused by the pin, and extend is the remaining enabled move. A minimum over a one-step menu is not a minimum over histories. Two locally cheap steps can form a history that is not cheapest among histories, and `twoOrders` already shows two histories with the same endpoint.

---

## 4. Joint preservation

This section proves the countermodel requested in `SRC-20261213-009-trn-joint-obstruction.md`. The proof is an argument of this note. No supplied Lean file contains it.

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

Until those three are admitted, the intersection theorem and the report-demand theorem are two theorems with the same outline. **Open:** a theorem that carries one onto the other.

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

The two theorems are the precise form of the last lines of `SRC-20261213-025-fig-bolshaya-shtuka.jpg`. Withdrawing generators withdraws generators. The unit remains when the unit was part of the algebra structure admitted in order to speak of generation. The poster's chain from the Monster character formula down through brackets and predicates is a mnemonic for that split. Each intermediate line would need its own admitted rules. Those rules are not derived here, and the Monster group is not selected by the mnemonic.

The same split is already visible in glyph accounting. **Excerpt, `glyphAdmitted` and `glyphCount`:** the count adds one for each of the two named glyphs whose singleton frame is available. Availability of the two-glyph frame `[A, B]` is availability of a different expression. It increments neither counter. A live compound frame can sit beside a zero singleton count. **Excerpt `additiveAccountingLaw`:** under retention of singleton availability the count is nondecreasing, by an explicit nonnegative difference. **Excerpt `S_not_monotone`:** withdrawal of a singleton makes the count fall. The accounting law is retention, not a law of every history.

---

## 6. Successor growth does not transfer

`SRC-20261213-024-prf-successor-growth.pdf` is one page. Its title is a request: prove that the successor growth result also holds for the toggle and the halting models. Its text refuses the request.

The page states that `toggle_period_two` is a two-cycle, and that `halt_reaches_none` sends every halting state to an absorbing `none` in one step. Neither model has successor-style unbounded growth. The result `successor_growth_necessary` depends on the strict successor law on `Nat`. It does not transfer to `Bool` or to `Option Bool`. The page says that adding the requested proof would contradict those theorems or require a different model.

The useful solution on that page is the separation. Unbounded iteration under a successor law, a period-two toggle, and a one-step halt are three continuation behaviours. Totality of a step function selects none of them. A later assignment that asks for growth has to name the step law, and it has to leave the toggle and the halt in place as controls.

Quiescence is a fourth behaviour, already separated in the canonical witness. **Excerpt `terminationPossible`:** a quiescent history can satisfy every recorded demand. The file's own scope fence says this is quiescence, not the absence of a further event. Coherence-preserving repetition is a fifth behaviour: admitting an already admitted frame can preserve coherence and add no distinction.

---

## 7. Discipline for the next proof

A continuation prompt in `ALEPH_PROMPTS.md` may use a theorem from this note as a premise. It may not upgrade an **Open** row of the index into a premise. A mechanization should import the statement it claims to replay, keep host `Nat`, lists, and equality on the host side of the ledger, and report axiom dependencies from a build that was actually run.

The first demand, a unique `Sⁿ`, a history-sensitive repair calculus, a single obstruction theorem covering sections and reports, and a Monster selection remain open. The solutions above are the part that can be handed on as mathematics.
