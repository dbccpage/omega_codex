# Memorandum — Scenario A (Genesis `<>`, OWE-05)

## Answer (recommended)  
**Earliest checkable claim:** treat `<>` as licensing only an **unordered single occurrence** in `Prop`, not endpoint data.

A conservative rule over a supplied carrier `X : Type` is:

\[
\mathrm{Occ}(X) :\equiv \exists a\, b : X,\; a \neq b \land \forall x : X,\; x=a \lor x=b.
\]

This is the earliest useful claim that captures “difference is primary, identities secondary, no privileged side.”

**Strongest defensible connection from token to math root:**  
`DER-800` is a valid **refinement witness** of this rule, because:

\[
\mathrm{DER800}(X) \;\Rightarrow\; \mathrm{Occ}(X)
\]

constructively in Lean 4.

Do **not** license deterministic endpoint selection, partner extraction as data, or Boolean-oriented readouts unless separately assumed (DER-802-style controls).

---

## Strongest objection  
This interpretation may still be too strong: `Occ(X)` quantifies over all of externally supplied `X` and collapses it to two points. An opaque token alone does not derive that; this is still an interpretation policy, not a theorem from syntax.  
**Reply:** agreed. Therefore the rule must be marked as an explicit interpretation axiom/scheme, with refinement checks beneath it and no claim that checker labels (`DER-800`, fixture indices) are primitives.

---

## Assumptions (explicit)

1. Host logic: constructive Lean 4 (CIC-like), no classical choice/LEM unless stated.
2. Given DER-800 floor (as provided):
   - `X : Type`
   - `swap : X → X`
   - `free : ∀ x, swap x ≠ x`
   - `cover : ∃ a, ∀ x, x = a ∨ x = swap a`
3. Given result: DER-800 assumptions force involution.
4. “Weaker/stronger” comparisons are by **uniform construction** in the host (definition below).

---

## Comparison class and “weaker” definition

Let \(A(X), B(X)\) be specifications over the same `X`.

- **Prop-level weaker**: \(A \preceq_{\text{Prop}} B\) iff Lean term exists for `∀ X, B X → A X`.
- **Data-level weaker**: \(A \preceq_{\text{Data}} B\) iff a uniform program extracts required `Type`-level data.
- **Strictness established** if one direction is proved and the reverse is refuted by theorem/counterexample.
- **Strictness metatheorem (open)** if reverse non-derivability is only argued by host-theoretic limits (e.g., Prop→Type elimination), not yet formalized as an internal theorem.

---

## Three roots to compare

### 1) Free orbit (DER-800 style)
\[
\mathrm{FO}(X) := \exists swap,\;(\forall x,\ swap\,x\neq x)\land(\exists a,\forall x,\ x=a\lor x=swap\,a).
\]

### 2) Two-point proposition
\[
\mathrm{TP}(X) := \exists a b,\ a\neq b \land \forall x,\ x=a\lor x=b.
\]

### 3) Symmetric irreflexive edge covering carrier
\[
\mathrm{ER}(X) := \exists R,\ \mathrm{Symm}(R)\land \mathrm{Irrefl}(R)\land
\exists u v,\ R\,u\,v \land \forall x,\ x=u\lor x=v.
\]

---

## Implications and where `DecidableEq` matters

### Constructively available (no `DecidableEq` needed)
- `FO → TP` (direct witnesses `a`, `swap a`).
- `TP → ER` (define edge relation between `a,b` and `b,a`).
- `ER → TP` (edge endpoints plus irrefl give distinctness).
- `FO → ER` (using involution result, relation `R x y := y = swap x`).

So at **Prop-only observational level**, these are tightly connected.

### Where extra assumptions are needed
- `TP → FO` as **data extraction** needs extra control:
  - either `DecidableEq X` (to define a computable swap by branching),
  - or classical choice,
  - or stronger Type-level coverage data (not just `Prop` disjunction).
- `ER → FO` similarly needs endpoint/branching data.
- Boolean/oriented readouts (`Bool`) require:
  1) selected end (DER-802-style),
  2) `DecidableEq X`.

### Strictness status
- **Established strictness**: no deterministic end selection invariant under self-swap (already listed in DER-800 summary).
- **Likely strict but metatheorem-open**: pure `TP`/`ER` (Prop) do not uniformly yield computational `swap` in constructive Lean without added controls.

---

## One concrete Lean 4 proof (constructive)

```lean
theorem fo_implies_tp
  {X : Type}
  (swap : X → X)
  (free : ∀ x, swap x ≠ x)
  (cover : ∃ a, ∀ x, x = a ∨ x = swap a) :
  ∃ a b : X, a ≠ b ∧ ∀ x, x = a ∨ x = b := by
  rcases cover with ⟨a, hcov⟩
  refine ⟨a, swap a, ?_, ?_⟩
  · intro h
    exact free a h.symm
  · intro x
    rcases hcov x with hx | hx
    · exact Or.inl hx
    · exact Or.inr hx
```

**Assumptions consumed:** exactly DER-800 primitives (`swap`, `free`, `cover`).  
**No** classical axioms, no `DecidableEq`.

---

## Smallest justified controls (separated duties)

1. **Assert unordered occurrence only:** `Occ(X)` in `Prop`.
2. **Partner data extraction (computable):** add endpoint data in `Type` (or equivalent).
3. **Pick a side (orientation):** add explicit selected end (DER-802).
4. **Boolean readouts:** add `DecidableEq X` (or explicit decidable predicates).

This separation prevents silently paying the binary-selection cost too early.

---

## Independent finite Rust census spec

### Goal
Empirically census finite carriers and verify implication lattice extensionally.

### Spec (executable outline)
- Carrier: `X = {0..n-1}` for `n ≤ N`.
- Enumerate:
  1. all functions `swap: X→X` (`n^n`) and test `free`, `cover` (FO),
  2. all pairs `(a,b)` and test TP,
  3. all symmetric irreflexive relations via upper-triangle bitmasks (`2^(n(n-1)/2)`) and test ER.
- Record counts per `n`:
  - number of FO-structures,
  - TP witnesses,
  - ER relations,
  - implication checks (`FO⇒TP`, `TP⇒ER`, etc.) by brute-force truth over each `X`.

### CLI sketch
```text
cargo run --release -- --max-n 6 --check fo-tp tp-er er-tp fo-er
```

### What finite census cannot decide
- Constructive **non-derivability** (Prop→Type extraction limits in Lean).
- Universe-polymorphic theorems.
- “No uniform invariant selector exists in all models” as a metatheorem.
- Soundness of token interpretation policy itself (normative layer).

It can only find finite counterexamples (or absence thereof up to tested `N`).

---

## Recommended interpretation rule (exact)

If authorized, I would adopt:

> **Rule R-`<>`**  
> In any context where a carrier `X : Type` is already supplied, `<>` may introduce only  
> \[
> \mathrm{Occ}(X) := \exists a b : X,\ a \neq b \land \forall x,\ x=a \lor x=b
> \]
> understood modulo exchanging `a` and `b`.  
> It introduces **no** endpoint constants, **no** orientation, **no** `swap` function as data, **no** decidable equality, and **no** Boolean readout.

### What this licenses
- Unordered single-pair occurrence claims.
- Proof that DER-800 instances refine this root (`DER800 → Occ`).
- Symmetry-first statements.

### Check that remains below this rule
- A checker-level proof artifact that each stronger fixture (DER-800, DER-802, ordered extraction) is a declared extension/refinement, not primitive meaning of `<>`.

### While OWE-05 is open, Atlas may print
- “`<>` interpreted under Rule R-`<>` as unordered occurrence only.”
- “DER-800 is a verified refinement of that interpretation.”
- “Orientation/Boolean outputs require additional declared controls.”

Atlas must **not** print that fixture names, host terms, or index labels are primitives merely because they appear in checker scripts.