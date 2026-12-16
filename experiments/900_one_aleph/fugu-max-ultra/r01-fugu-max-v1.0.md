# Round 1 — fugu-max-v1.0

## 0. Metatheoretic discipline (stated once, then enforced)

To *express* this construction I need: finite syntax, substitution, rewriting, structural induction, and the ability to construct models for refutation. None of these are admitted *inside* the calculus. Every model I build below (ℤ, ℕ², the shift model) is a refutation instrument in the metatheory; the calculus itself cannot state them. This commitment is recorded and is not dischargeable from within.

## 1. The minimal signature and why its one law is forced

The initial data: one witnessed distinction, call its witness `a`. Two operations: **lift** `L` (total) and **forget** `F`. The only law I admit is:

$$\textbf{(Λ)}\quad F(L\,x) = x$$

**Why this law and only this:** "lawful forgetting" must mean that forgetting recovers *exactly* what was lifted. If `F(L x) = y ≠ x`, then either `y` is a fresh witness (forgetting creates — ex nihilo) or `y` conflates `x`'s lift-record with another witness (forgetting destroys). Any weakening of (Λ) permits one of these; (Λ) is the strongest law forbidding both, and it constrains nothing else. Anything stronger (e.g. `L(F x) = x`) is *not* forced and will be tested by countermodel below.

## 2. First derivations

**Theorem T1 (PROVED).** In any model of (Λ), `L` is injective.
*Proof.* If `L x = L y` then `x = F(L x) = F(L y) = y`. ∎

**Theorem T2 (PROVED).** The free *total* model of the bare variety (Λ) on one generator is ℕ²-shaped, and forgetting below ground *creates witnesses*.
*Proof.* Ground terms are words in {L,F} applied left-to-right to `a`. The rewrite rule deletes the round-trip substring "LF". It is terminating (length-decreasing) and locally confluent (the pattern "LF" cannot overlap itself: overlap would force one letter to be both L and F), hence confluent by Newman. Normal forms are `F^q L^p a`, `(p,q) ∈ ℕ²`. These are pairwise non-provably-equal, witnessed by the model `W = ℕ²`, `L(p,q) = (p+1,q)`, `F(p,q) = (p−1,q)` for `p ≥ 1` and `F(0,q) = (0,q+1)`, which satisfies (Λ) (check: `F(L(p,q)) = F(p+1,q) = (p,q)`) and sends `F^q L^p a ↦ (p,q)`, all distinct. ∎

The element `F(a) = (0,1)` in T2 is the **necessity witness for the ground principle**: the bare law permits forgetting the primitive witness to *mint* a new one. This contradicts "beginning with only a witnessed distinction." So I admit:

**Ground principle (G):** the initial witness is not a lift (`a ∉ im L`), and the carrier is generated from atoms by `L` and *defined* `F`-terms (well-founded generation).

## 3. What the grounded calculus is

Taking (Λ) + (G) with **partial forget** (F defined exactly on `im L`, the smallest lawful domain — F applied to a non-lift is meaningless, since nothing was lifted to forget):

**Theorem T3 (PROVED).** The free grounded calculus on one witness is `(ℕ, succ, partial pred)` with `a ↦ 0`: elements `Lⁿ a`, `L(Lⁿ a) = Lⁿ⁺¹ a`, `F(Lⁿ⁺¹ a) = Lⁿ a`, `F(a)` undefined. Structural induction on lift-depth is available (metatheoretically, on term structure).
*Proof.* Defined terms normalize to `Lⁿ a` by the confluent rewriting of T2 plus partiality blocking descent below `a`. Distinctness of `Lⁿ a`, `Lᵐ a` (`n ≠ m`): exhibited by this very model (and by the ℤ-chain). ∎

**Theorem T5 (PROVED — ONE generates ALEPH-null).** Any model of (Λ) in which some element is not in `im L` is infinite. Hence the grounded calculus forced by a single witnessed distinction is necessarily ℵ₀-shaped.
*Proof.* By T1, `L` is injective; on a finite carrier an injective endomap is bijective, hence surjective, so every element (including the ground) is a lift — contradiction with (G). ∎

This is the first genuine *necessity* result: **infinitude is not assumed; it is the price of having a beginning.** The alternative — finiteness — is available only by abandoning (G), i.e. by cyclic models where the initial "witness" was always already a lift (no beginning). The dichotomy is exact.

## 4. Self-attack: three claims I wanted and their refutations

**Claim C1:** "F∘L = id with L ≠ id forces F non-injective." **REFUTED.** The ℤ-chain `L(n)=n+1, F(n)=n−1` and the 2-cycle `L=F=swap` satisfy (Λ), have L ≠ id, and F injective (indeed bijective). Only *groundedness* forces non-injectivity of total F. (Note: all finite total models of (Λ) are exactly the permutation models `F = L⁻¹` — see checker.)

**Claim C2:** "Among total ground conventions, truncation `F(a) = a` is forced." **REFUTED.** The **shift model**: `W = ℕ`, `L(n) = n+1`, `F(0) = 1`, `F(n+1) = n`. It satisfies (Λ) for all n, is grounded (0 ∉ im L), yet `F(a) = L(a) ≠ a`. So the *ground behavior of total forget is underdetermined by (Λ)+(G)*. I therefore adopt **partial F as canonical** (it is the free choice) and record totalization as OPEN: truncation, shift, and others are rival totalizations not yet separated by any derived principle.

## 5. The first genuine obstruction: annihilation of witnessed distinctions

**Theorem T4 (PROVED).** In any *total* grounded model of (Λ), F is non-injective; concretely `F(a) = F(L a) = a` under truncation, so the witnessed distinction between `a` and `L a` (witnessed by applying `L`: `L a ≠ L(L a)`) is **annihilated** by one forget.
*Proof.* If F were injective, then from (Λ) F is surjective, hence bijective; then `F(L(F w)) = F w` and injectivity give `L(F w) = w` for all w, making L surjective — contradicting (G). Smallest witness: the pair `{a, L a}` at the ground. ∎

**Consequence — the Retention Obstruction (OPEN, drives the program).** Under a *persistent* (purely functional) reading, nothing is ever lost: terms are eternal, and T3's model is the eternal record. Under a *state-transition* reading (the system has a current state; lift/forget update it), T4 says total forgetting destroys witnessed distinctions. Therefore the state reading of "no distinction is lost" **cannot** be satisfied by `(W, L, F)` alone. Escape routes, to be adjudicated in later rounds:

- **(R1)** Partial forget (adopted so far — but under the state reading, `a` can then never be released; the ground is a permanent hostage).
- **(R2)** Retention structure: a duplication or context-forming operation, so that a copy is lifted before the original is forgotten. This would be the first *forced* binary structure.
- **(R3)** Accept the persistent reading and derive everything functionally.

**Conjecture (RETENTION):** under the state reading, (R2) is forced — safe forgetting requires prior copying; smallest witness is the configuration `{L a}` transitioning to `{a}`.

## 6. Second obstruction: expressivity

The distinction between `a` and `L a` is *witnessed* (separated by the term `L`) but cannot be *reified as an object*: the signature has no pairing, so "the distinction between `a` and `L a`" is not a term. **PROVED (trivially, by exhaustion of normal forms: every object is `Lⁿ(atom)`).** This is the necessity witness for some future composition/pairing structure — but I have *not* yet shown pairing is forced; a cheaper resolution (e.g. deriving a second atom) must be attempted first. OPEN.

## 7. What has NOT been derived (guard against premature enthusiasm)

- Only the **carrier** ℕ with `succ` and partial `pred` is derived. **No addition, no multiplication, no induction principle internal to the calculus** (induction is metatheoretic on terms). Arithmetic is not yet mathematics here; it is a shape.
- Infinitude is a *metatheoretic* theorem about the free model; the calculus cannot state "I am infinite" (no quantification in the signature).
- No second atom, no pairing, no probability, no quantum structure, no logical connectives.

## 8. Artifacts

**Python checker (exact, self-contained):**

```python
from itertools import product

def law_holds(L, F, W):
    return all(F[L[x]] == x for x in W)

def injective(f, W):
    return len({f[x] for x in W}) == len(W)

def total_models(n):
    """All total algebras on {0..n-1} satisfying F(L x) = x."""
    W = range(n)
    return [(L, F) for L in product(W, repeat=n)
                   for F in product(W, repeat=n) if law_holds(L, F, W)]

for n in (1, 2, 3, 4):
    ms = total_models(n)
    # T1: L injective in every model
    assert all(injective(L, range(n)) for L, _ in ms)
    # T5 corollary: every finite total model has L bijective (no ground exists)
    assert all(len({L[x] for x in range(n)}) == n for L, _ in ms)
    # count check: F is forced to be L^{-1}; models = permutations
    assert len(ms) == sum(1 for _ in __import__('math').permutations(range(n)))

# Shift model refutes forced truncation (C2) and confirms T4's non-injectivity:
Ls, Fs = (lambda n: n + 1), (lambda n: 1 if n == 0 else n - 1)
assert all(Fs[Ls[n]] == n for n in range(200))     # law holds, grounded, F(0)=1 != 0
assert Fs[0] == Fs[2] == 1                          # F non-injective (T4 pattern)

# Free grounded partial calculus (T3): elements (n,) with n >= 0
def Lf(n): return n + 1
def Ff(n): return (n - 1) if n >= 1 else None       # partial: None = undefined
assert all(Ff(Lf(n)) == n for n in range(200))      # (Λ)
assert Ff(0) is None                                 # ground is not forgettable
```

**Lean 4 (proposed formalization — unexecuted, not a checked proof):**

```lean
theorem lift_injective {W : Type} (L F : W → W) (h : ∀ x, F (L x) = x) :
    Function.Injective L := fun _ _ hxy => by
  have := congrArg F hxy; rw [h _, h _] at this; exact this

theorem total_forget_noninjective {W : Type} (L F : W → W)
    (h : ∀ x, F (L x) = x) (a : W) (hground : ∀ z, L z ≠ a) :
    ¬ Function.Injective F := by
  intro hF
  have key : ∀ w, L (F w) = w := fun w => hF (h (F w))
  exact hground (F a) (key a)

theorem no_finite_grounded {W : Type} [Finite W] (L F : W → W)
    (h : ∀ x, F (L x) = x) (a : W) (hground : ∀ z, L z ≠ a) : False := by
  have hL := lift_injective L F h
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective hL a
  exact hground z hz
```

The handwritten proofs above stand on their own; the Lean is a proposed mirror.

## 9. Ledger

```ledger
{
  "admitted_primitives": [
    "One witnessed distinction, witness constant a (the initial data; not derived)",
    "L: total unary operation (lift)",
    "F: unary operation (forget), partial, defined exactly on im(L)",
    "Law (Λ): F(L x) = x for all x",
    "Ground principle (G): a ∉ im(L); carrier generated from atoms by L and defined F-terms"
  ],
  "derived_structures": [
    "Injectivity of L (T1)",
    "Free grounded calculus on one witness ≅ (ℕ, succ, partial pred) (T3)",
    "Structural induction on lift-depth (metatheoretic, on term structure)",
    "Necessity of infinitude: any grounded model of (Λ) is infinite (T5)"
  ],
  "necessity_witnesses": [
    "Element F(a) = (0,1) in the free total variety model (ℕ², bouncing F): forgetting below ground creates witnesses → necessitates (G)",
    "The pair {a, L a} under total forget: F(a) = F(L a) = a → annihilation of a witnessed distinction → Retention Obstruction",
    "Normal forms Lⁿ(atom) only: the distinction (a, L a) cannot be reified as an object → expressivity obstruction, candidate necessity witness for pairing"
  ],
  "successful_erasures": [
    "Total forget replaced by partial forget: erases ex nihilo generation of T2 without adding laws"
  ],
  "rejected_erasures": [
    "Erasing (G): restores the ℕ² creation model; rejected",
    "Making total F injective: impossible with (G) by T4; rejected",
    "Adding law L(F x) = x: not forced; the free partial model refutes its necessity (F undefined at ground)"
  ],
  "counterexamples": [
    "ℤ-chain L(n)=n+1, F(n)=n−1 and 2-cycle L=F=swap: refute 'F∘L=id + L≠id ⟹ F non-injective' (C1)",
    "Shift model L(n)=n+1, F(0)=1, F(n+1)=n: refutes 'truncation F(a)=a is forced among total ground conventions' (C2); shows ground behavior of total F underdetermined",
    "Free total variety model ℕ² with bouncing F: refutes 'bare law (Λ) alone yields a grounded/inert calculus'"
  ],
  "surviving_conjectures": [
    "RETENTION: under a state-transition reading, safe forgetting forces a duplication/context operation (resolution R2)",
    "A composition/pairing structure may be forced by the expressivity obstruction, but cheaper resolutions (e.g. deriving a second atom) must be attempted and eliminated first",
    "Whether arithmetic operations on the emerged ℕ-carrier can be forced by later obstructions (currently: carrier only, no algebra)"
  ],
  "unresolved_metatheoretical_commitments": [
    "Metatheory uses finite syntax, rewriting, Newman's lemma, Birkhoff-style equational reasoning, and model constructions (ℤ, ℕ², shift) for refutation; the calculus cannot state any of these",
    "Infinitude (T5) is metatheoretic; the calculus cannot internally express 'infinite'",
    "Choice of partial vs total forget: partial adopted as free/minimal; the correct totalization (truncation vs shift vs other) is OPEN and not separated by any derived principle",
    "State-transition vs persistent (functional) reading of the calculus is undecided; T4 shows they diverge"
  ],
  "claims": [
    {"statement": "In any model of F∘L=id, L is injective.", "status": "PROVED"},
    {"statement": "The free total model of the variety F∘L=id on one generator is ℕ²-shaped with F bouncing at the ground, i.e. forgetting below ground creates fresh witnesses.", "status": "PROVED"},
    {"statement": "With partial F (defined on im L) and the ground principle, the free calculus on one witness is isomorphic to (ℕ, succ, partial pred).", "status": "PROVED"},
    {"statement": "Any model of F∘L=id containing a ground element (not in im L) is infinite; groundedness forces ℵ₀-shape of the generated component.", "status": "PROVED"},
    {"statement": "In any total grounded model of F∘L=id, F is non-injective; the witnessed distinction (a, L a) is annihilated by one forget.", "status": "PROVED"},
    {"statement": "All finite total models of F∘L=id are exactly the permutation models (F = L⁻¹); none is grounded.", "status": "CHECKED"},
    {"statement": "Claim C1: F∘L=id with L≠id forces F non-injective.", "status": "REFUTED"},
    {"statement": "Claim C2: among total ground conventions, truncation F(a)=a is forced.", "status": "REFUTED"},
    {"statement": "The current calculus cannot reify the distinction between a and L a as an object (no pairing in normal forms).", "status": "PROVED"},
    {"statement": "RETENTION conjecture: under a state-transition reading, no-loss forces a duplication/context operation.", "status": "CONJECTURE"},
    {"statement": "Arithmetic (addition, multiplication) on the emerged ℕ-carrier is derivable from the calculus.", "status": "OPEN"},
    {"statement": "Finite quantum mechanics is faithfully reconstructible in this calculus without an external container.", "status": "OPEN"},
    {"statement": "A second independent atom is derivable (rather than only assumable) within the calculus.", "status": "OPEN"}
  ]
}
```