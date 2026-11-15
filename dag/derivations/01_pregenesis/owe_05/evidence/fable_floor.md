# Memorandum — Scenario A: where the first formal claim starts

## 1. Answer and strongest objection

**Answer.**

- **No theorem starts at the token.** `<>` is opaque, so the token-to-mathematics connection can only be a stipulated interpretation rule plus adequacy checks. OWE-05 is closed by adoption, not by proof.
- **Earliest checkable claim (L0):** for a supplied carrier `X`, `Two X := ∃ a b : X, a ≠ b ∧ ∀ x, x = a ∨ x = b`. This is constructively equivalent to the covered symmetric irreflexive edge claim.
- **DER-800's free orbit is one step above L0.** It adds `swap` as data.
- **Strongest defensible connection:** `<>` denotes the unordered occurrence (the proposition, or the single class of labels modulo exchange). It does not denote an end, an ordered pair, a function or a bit.

**Strongest objection.** The L0-versus-DER-800 gap is an artifact of the Lean host. `Two X` already proves `∀ x y, x = y ∨ x ≠ y`, and any free covering swap is unique. So the gap is only Lean's ban on eliminating `Prop` into `Type` (no unique choice), and in a host with unique choice the two collapse. Host features may not become primitives, so the ranking looks illegitimate. A second objection is that L0 already imports a carrier and host equality, which the token lacks.

**Reply.** I claim only the provable direction, free orbit ⇒ `Two`, with no extra assumptions. I do not claim strictness as a fact about `<>`. L0 is chosen because it assumes least, not because it is "primitively weaker". The carrier and equality are costs of the rule and are stated as such in §7.

## 2. Comparison classes and the meaning of "weaker"

- **Class P (assertions).** These are propositions about a supplied `(X, =)`. "A weaker than B" means an axiom-free Lean 4 proof of `B → A`. "Strictly weaker" also requires that no axiom-free proof of `A → B` exists.
- **Class D (data tasks).** "A weaker than B" means there is a uniform axiom-free term building A's data from B's, for all `X`. Strictness means no uniform term exists in the other direction.

| Level | Content | Kind |
|---|---|---|
| L0 | `Two X` ⇔ `Edge X` | Prop |
| L1 | `swap : X → X` with freeness and coverage (DER-800) | partner data |
| L2 | a selected end `a : X` (DER-802) | end data |
| L3 | `DecidableEq X` (Boolean readout) | decision data |

## 3. Results and their status

**Proved constructively, no decidable equality needed:**

1. **L1 ⇒ L0.** Take `b := swap a`.
2. **`Two X ↔ Edge X`.** Forward, take `R := (· ≠ ·)`. Backward, irreflexivity and `R a b` give `a ≠ b`.
3. **`R` is forced.** In any covered symmetric irreflexive edge, `R x y ↔ x ≠ y`, by four cases on the cover using symmetry. The relation adds nothing over L0.
4. **Swap is unique.** Two free swaps under one cover agree pointwise, so L1's data is propositionally determined.
5. **Decidability holds only propositionally.** `Two X → ∀ x y, x = y ∨ x ≠ y`. This is not `DecidableEq X`.
6. **No invariant end.** `¬ ∃ s : X, swap s = s`, which is just freeness. This is the internal form of "no deterministic end selection is invariant under self-swap".
7. **Labels modulo exchange.** The quotient of `X` by `x ~ swap x` is a subsingleton and `Nonempty`, so there is one occurrence.

**Requires `DecidableEq X` (or unique choice):**

- **L0 ⇒ ∃ L1.** The swap is `fun x => if x = a then b else a`. Without the instance, defining it needs `Or`-elimination into `X`, which Lean blocks.
- **Oriented readouts.** `X → Bool` answering "is this the selected end?" needs L3, as DER-802 separates.
- **`X ≃ Bool`.** This needs L1, L2 and L3 together: `x ↦ decide (x = a)`, with inverse `true ↦ a`, `false ↦ swap a`. L0, L2 and L3 alone do not suffice, because the partner is still under `∃`.

**Strictness actually established:**

- Result 6, as an internal theorem about equivariant selection.
- Semantic separations by finite countermodels: `Unit`, a three-element carrier, and `Bool` with `id` each fail the claims.
- The binary-selection price for ordered extraction, as given by DER-800.

**Strictness that is an unproved metatheorem (do not print as proved):**

- **(M1)** No axiom-free uniform term `Two X → ∃ swap, …`. This amounts to unique choice being underivable in Lean 4 with `Quot` and `propext`.
- **(M2)** No axiom-free uniform term from L1 to an end `X`. The argument is naturality under the automorphism `swap`, but Lean has no internal parametricity theorem. With `Classical.choice` the term exists trivially, so this is relative to the axiom set.
- **(M3)** No uniform `DecidableEq X` from L1 and L2.

These are syntactic non-derivability claims. A failed elaboration is a tripwire for them, not evidence.

## 4. Lean 4 (core only; I have not compiled it)

```lean
def Two (X : Type) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x, x = a ∨ x = b

def Edge (X : Type) : Prop :=
  ∃ R : X → X → Prop, (∀ x y, R x y → R y x) ∧ (∀ x, ¬ R x x) ∧
    ∃ a b, R a b ∧ ∀ x, x = a ∨ x = b

theorem free_two (X : Type) (swap : X → X) (free : ∀ x, swap x ≠ x)
    (cover : ∃ a, ∀ x, x = a ∨ x = swap a) : Two X :=
  let ⟨a, h⟩ := cover
  ⟨a, swap a, fun e => free a e.symm, h⟩

theorem two_iff_edge (X : Type) : Two X ↔ Edge X :=
  ⟨fun ⟨a, b, hab, hc⟩ =>
     ⟨fun x y => x ≠ y, fun _ _ h => Ne.symm h, fun _ h => h rfl, a, b, hab, hc⟩,
   fun ⟨_, _, hirr, a, b, hR, hc⟩ =>
     ⟨a, b, by intro h; subst h; exact hirr _ hR, hc⟩⟩
```

**Assumptions consumed:** a supplied `X : Type`, host `Eq`, and intuitionistic logic. It uses no `DecidableEq`, no `Classical`, no `Quot`, and I expect no `propext`. The expected `#print axioms` result is empty.

**Sketch of the converse:** `theorem two_free (X) [DecidableEq X] : Two X → ∃ swap : X → X, (∀ x, swap x ≠ x) ∧ ∃ a, ∀ x, x = a ∨ x = swap a`, using the `if` definition above. The instance is the only extra input.

## 5. Smallest justified controls

- **Positive:** `Bool` with `not` satisfies L1, `Two` and `Edge`.
- **Negative, one per hypothesis:**
  - `Unit` fails `a ≠ b`.
  - A three-element carrier fails coverage.
  - `Bool` with `id` fails freeness.
  - A reflexive `R` on `Bool` fails irreflexivity.
- **Axiom audit:** run `#print axioms` on every theorem. Any appearance of `Classical.choice` fails the build.
- **Tripwire:** `two_free` with `[DecidableEq X]` deleted must fail to elaborate. Record this as a regression signal only.
- **Symmetry:** prove `Two` is invariant under exchanging witnesses and under transport along any `X ≃ Y`.

## 6. Finite Rust census (independent; `std` only; no code shared with Lean)

For n = 0..=4, the carrier is `{0..n-1}`. Indices are fixture labels only.

1. **Functions.** Enumerate all nⁿ maps `f`. Test freeness, coverage and involution. Expected pass counts for n = 0..4 are `0, 0, 1, 0, 0`, out of `1, 1, 4, 27, 256`. Every pass must be involutive.
2. **Relations.** Enumerate all 2^(n²) relations. Test symmetric, irreflexive, and existence of a covering edge. Expected pass counts are `0, 0, 1, 0, 0`, out of `1, 2, 16, 512, 65536`. Every pass must equal `≠`.
3. **`Two`.** By direct search it holds iff n = 2. Assert agreement with (1) and (2).
4. **Automorphisms.** For each passing structure, enumerate the permutations that preserve it. Assert:
   - the group has order 2;
   - no point is fixed by all of it (0 invariant end selections);
   - there are exactly 2 ordered extractions, exchanged by the automorphism;
   - there is 1 orbit of labels modulo exchange.
5. **Relabeling.** Rerun under every permutation of indices and assert identical counts.
6. **Output.** Print a deterministic table and exit nonzero on any mismatch.

**What the census cannot decide:**

- M1–M3, or anything about `Prop` versus `Type`. Every Rust carrier has decidable `==` and an enumeration order.
- Uniformity or parametricity.
- Infinite or non-discrete carriers.
- Axiom-freeness of the Lean terms.
- Whether any interpretation rule is faithful to `<>`.

It confirms the finite semantics only.

## 7. Interpretation rule, if authorized

> **IR-0.** Relative to a supplied carrier `X` with host equality, the token `<>` denotes the proposition `Two X` (equivalently `Edge X`). It denotes no element of `X`, no ordered pair, no function, and no Boolean. The carrier and its equality are inputs of the rule, not content of the token.

**Licenses:**

- asserting the unordered occurrence;
- results 2–7 of §3 that do not mention `swap`;
- DER-800 as a conditional theorem "given a supplied `swap`";
- DER-802 as "given additionally a selected end, and `DecidableEq` for readouts".

**Does not license:**

- extracting a partner function or picking an end;
- left/right, first/second, 0/1 or `Bool` as token-derived;
- any claim that DER-800 is "derived from `<>`".

**What remains below the rule:**

- **Adequacy.** IR-0 is a stipulation. It adds a carrier and equality that the token lacks. Faithfulness to "difference primary, identities secondary" is argued, not proved.
- **An untested alternative.** An equality-free variant would take an apartness-style `R` as primitive and identity as `¬R`. That is closer to the stated intent, but it needs an added cotransitivity-type axiom to make `¬R` an equivalence. I have not established which form is right.
- **Standing check.** Every result citing IR-0 must be invariant under carrier equivalence and witness exchange.
- **M1–M3** remain unproved.

**What Atlas may print while OWE-05 is open:**

> "`<>` is uninterpreted. DER-800 and DER-802 are theorems about a supplied `(X, swap)`, and a selected end, in Lean 4. IR-0 is proposed, not adopted. The strictness claims M1–M3 are conjectural."

Atlas may not print "root", "derived from the token", or any host term (`Prop`, `Type`, `Bool`, `Fin` indices) as a Genesis primitive.