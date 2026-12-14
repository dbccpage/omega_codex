## The two directions meet at one point

Read the essay top-down, and everything you can say about a structure is already in the signature you declared: a section of a report cannot manufacture what the report forgets, and the unit of any adjunction is *data*, not a consequence. Read it bottom-up, and the only thing an obstruction ever forces is that a resolution must be **structurally new** — it never forces that a resolution happen. The two readings meet in exactly one theorem pair, and that pair is what I mechanize below: *no repair can preserve the old action* (necessity, conditional) together with *a repair always exists once you adjoin a copy of the codomain* (sufficiency, priced). The gap between them is the thing the poem calls the price of admission, and in this development it is a theorem rather than a slogan: two lawful sections agree on every admitted operation and on the report, and differ at the unit.

---

# WOLAND-VOID — Lift, Forget, and the Price of Admission

**Project:** `WolandVoid` · Lean 4.35.0 · `import Init` only · no `sorry`, no axioms
**Status of this document:** mathematical report + complete source. **No compiler was available in this session; §15 states exactly what is and is not a receipt.**

---

## 1. Executive verdict

1. **One rule, not several.** A presentation is a report $f:X\to Y$. A demand is either a function $q:X\to V$ that must be carried by $f$ (descent), or an endomorphism $t:Y\to Y$ that must be realised upstairs (lifting). Both are the same condition — *carried structure* — read in dual directions.
2. **Two genuinely inequivalent failure modes, and no reduction between them.** Descent fails by a collision ($f\,a=f\,b$, $q\,a\neq q\,b$); lifting fails by an image gap ($t(f x)\notin\operatorname{im}f$). Each is exhibited without the other (`fiber_without_image`, `image_without_fiber`). This settles the question "can every composition obstruction be reduced to a projection obstruction?" — **no**, and the failure is not a technicality: it is the difference between a bad quotient and an unreachable value.
3. **A third shape exists and needs its own theorem.** Law obstruction (no operation-preserving section) is *not* an instance of either: in $\mathbb{Z}/4\to\mathbb{Z}/2$ every generator *is* representable, and only the composite $g^2$ obstructs. It requires the term-evaluation theorem (`hom_ev`) and the equation form (`no_hom_section_of_equation`).
4. **Obstruction does not mandate structure.** `no_repair_keeps_old_image` says: if a resolution preserves the old action on old points, the old report already worked. Hence *any* resolution must relocate at least one old point off the old image. `repair_possible` says a resolution always exists at the price of one copy of the codomain. Together: necessity is **conditional on the reification commitment**, never intrinsic.
5. **The unit is not generated.** `unit_is_data`: two homomorphic sections of the same report, agreeing on every admitted operation and on the report itself, disagree at the unit. The unit's lift is an *admission*. Every "derive the universe from lift/forget" claim that does not declare its signature is therefore smuggling the unit — the poem's joke is a theorem here.
6. **Anti-saturation is the conclusion wearing the clothes of a premise.** `Fresh` ($\forall$ finite stock $\exists$ outsider) is *equivalent to* the existence of a selection function only with choice; and on any finite host it is false. Replacing it by a local rule (`build`, `dist_build`) gives arbitrarily long distinguishable stocks while remaining a strictly stronger, supplied operation. It founds nothing.
7. **Counting:** generation from a base is *equivalent* to full induction (`gen_iff_induction`) — and a successor-like map is not enough, since a carrier may contain an unreachable fixed point (`unreachable`, `induction_fails`).
8. **Smallest foundation for necessity:** *report + demand + reification*. Drop reification and stationary models survive; keep it and continuation is forced to be structural, though not forced to occur.

---

## 2. Method and disclosure

This investigation ran in **one reasoning process**. The five roles below are role-based exercises, **not independent agents**; no independent proposals, reviews, or votes are claimed.

| Role | What it actually contributed |
|---|---|
| Architect | The report/representability framing; the two projection theorems. |
| Adversary | The dual separations: it attacked "collision explains everything" with the injective-gap model. |
| Minimalist | Deleted the adjunction; kept only section + preservation + evaluation. This is what made `hom_ev` possible. |
| Mechanizer | Forced every claim into `Init`-only Lean; killed three proposed lemmas that needed choice. |
| Arbitrator | Refused to certify "obstruction ⇒ extension" and split it into the conditional theorem + the priced theorem. |

Prior material (WOLAND-001…009, Aleph 001–006, Coherent Lift) is cited as *supplied context*, never as a premise. Where this document disagrees with it, the disagreement is stated.

---

## 3. Top-down: the signature is the price

Declare only what is needed: a carrier, one unary operation, a report that is a homomorphism, and a section.

`SigU α := ⟨s : α → α⟩`, `HomU f A B := ∀ x, f (A.s x) = B.s (f x)`.

Take $Y=\mathrm{Bool}$ with $s=\lnot$, $X=\mathrm{Bool}\times\mathrm{Bool}$ with $s(a,b)=(\lnot a,b)$, report $f=\pi_1$. Then `report_is_hom : HomU f xU yU` holds by `rfl`, and the two maps
$$s_\top(b)=(b,\top),\qquad s_\bot(b)=(b,\bot)$$
are **both** homomorphic sections (`secT_hom`, `secF_hom`, `secT_section`, `secF_section`), yet `sections_differ_on_unit : s_⊤ ⊤ ≠ s_⊥ ⊤`.

That is the whole top-down content:

> **Theorem (`unit_is_data`).** Preserving the report and every admitted operation does not determine the lift of the unit. The unit is admitted, not derived.

And its negative twin, `unit_admission_is_single`: there is no single value $c$ with $s_\top\bot=c=s_\bot\bot$. So the unit is *one* commitment — admitting two incompatible ones is already an obstruction, with no obstruction theory required.

**The audit rule this licenses.** For any system claiming to derive structure from Lift/Forget, ask for the declared signature and the value of the unit. If the signature is absent, the unit is being smuggled. `unit_is_data` is the certificate that this question is not pedantic.

**Side note on the poem's arithmetic.** $196884=196883+1$ is the arithmetic shadow of the same fact: the vacuum is the $+1$, not a generator. Marked as host arithmetic, not a native admission.

---

## 4. Bottom-up: from the void to the first demand

| Step | What is admitted | Lean | What it does **not** give |
|---|---|---|---|
| Void | nothing | `Void`, `void_permits_nothing` | no use, no distinction |
| Supply | host has both bits | `supply_not_admission` | admission |
| One admission | $x$ admitted | `admission_not_distinction` | sameness, difference, order |
| A witnessed edge | $R(a,b)$, $\forall x\,\neg R(x,x)$ | `edge_gives_two` | cardinality, successor, continuation |
| A singleton carrier | at most one element | `subsingleton_no_edge` | any witnessed distinction |

`edge_gives_two` is the honest first-distinction result: a witnessed irreflexive edge *yields* two distinct admitted endpoints — it does not presuppose a binary carrier. `subsingleton_no_edge` is its dual: a carrier with at most one admitted element admits no such edge. Distinction therefore costs **one relation plus two endpoints**, and no numeral, no successor, no order.

What is *not* obtained at any of these steps is a **demand**. That requires a report: something whose forgetting is observable.

---

## 5. One rule, two dualities, three shapes

```lean
def Represents (f : X → Y) (t : Y → Y) : Prop := ∃ s : X → X, ∀ x, f (s x) = t (f x)
def Factors    (f : X → Y) (q : X → V) : Prop := ∃ q' : Y → V, ∀ x, q x = q' (f x)
```

`Represents` is the lifting condition (an endomorphism descends to the report); `Factors` is the descent condition (a demand is carried by the report). They compose (`represents_comp`), and the lifting condition is *exactly* an image condition:

> **`represents_image`** $f\circ s = t\circ f \Rightarrow \forall x\,\exists z,\ f z = t(f x)$.
> **`represents_of_selector`** the converse, given an explicit selector — not given by choice.

The dual failure modes are separated by countermodels, not by vocabulary:

| Shape | Witness | Certificate |
|---|---|---|
| **Descent / fiber** | $f=\lambda\_\,.\,\mathtt{()}$, $q=\mathrm{id}$: every fiber collapses, the demand does not descend | `constQ_not_factors` |
| **Lifting / image** | $f(b)=(b,\bot)$, $t(a,b)=(a,\top)$: the report is injective, so *no collision exists at all*, yet $t(f x)\notin\operatorname{im}f$ | `gap_not_represents`, `gapF_injective` |
| **Law / expression** | $\mathbb{Z}/4\to\mathbb{Z}/2$ with unary signature | `nonsplit_no_hom_section` |

The separations are theorems:

```lean
image_without_fiber : (¬ Represents gapF gapT) ∧ Function.Injective gapF
fiber_without_image (t) : (¬ Factors constF constQ) ∧ Represents constF t
```

A collision detector can never see the second; an image-gap detector can never see the first. Any "single obstruction IR" that keeps only one of the two is provably insufficient — this is the separating counterexample demanded by the Coherent Lift prompt §8.

### 5.1 The law shape, and why it is not reducible

Terms over a signature with a constant and a unary operation (`Tm`, `ev`), and:

> **`hom_ev`.** If $f$ preserves the constant and the operation, then $f(\mathrm{ev}_A(\rho,t))=\mathrm{ev}_B(f\circ\rho,t)$ for every term $t$.

> **`no_hom_section_of_equation`.** If a term equation holds in $B$ for every assignment and fails in $A$ for every assignment, then no operation-preserving section $B\to A$ exists.

Two signatures on the **same carrier**, with the **same constant** and the **same report** $f=\pi_1$, differing in exactly one unary operation:

$$X_{\text{split}}: s(a,b)=(\lnot a,b) \qquad X_{\text{non}}: s(a,b)=g\cdot(a,b),\quad g=(\top,\bot),\quad (a,b)(a',b')=(a\oplus a',\,b\oplus b'\oplus aa')$$

```lean
split_has_hom_section   : ∃ s, Hom1 s z2 splitA   ∧ ∀ y, π₁ (s y) = y
nonsplit_no_hom_section : ¬ ∃ s, Hom1 s z2 nonsplitA ∧ ∀ y, π₁ (s y) = y
period_obstruction :
    (∀ ρ, ev z2 ρ (suc (suc (var 0))) = ev z2 ρ (var 0)) ∧
    (∀ σ, ev nonsplitA σ (suc (suc (var 0))) ≠ ev nonsplitA σ (var 0))
```

Carrier cardinality, fiber cardinality, report equality, and existence of a set-theoretic section are **identical** in the two cases. The only distinguishing observation is the successor law on the total space — i.e. the admitted operation. Period obstruction is recovered as the specialization $t^2=e$ of the general equation theorem; idempotence, commutation and inverse laws are the same specialization with a different term.

---

## 6. The reification pair (flagship)

Adjoin nothing; just ask what a resolution can look like.

> **`no_repair_keeps_old_image`.** Let $f:X\to Y$, $t:Y\to Y$ with $\neg\text{Represents}(f,t)$. Suppose a bigger presentation $f':X'\to Y'$, $t'$, embeddings $i,j$ with $f'\circ i=j\circ f$ and $t'\circ j=j\circ t$, and a representing $s'$ with $f'\circ s'=t'\circ f'$. If $s'$ agrees with *some* endomorphism $s$ of $X$ on the old image ($s'(ix)=i(sx)$), then $f\circ s=t\circ f$, contradicting the hypothesis.

Read contrapositively: **any resolution must move at least one old point off the old image.** Not "may": must. That is the strongest necessity statement available, and it is choice-free.

> **`repair_possible`.** On $X\oplus Y$ with $f'(x)=fx$, $f'(y)=y$ and $s'(x)=t(fx)$, $s'(y)=ty$, we get $f'\circ s'=t'\circ f'$ and $f'\circ\mathrm{inl}=f$.

So resolution **always** exists, at the price of a copy of the codomain, and `repair_moves_old_points` records the payment: every old point's representative lands in the new summand.

Together these are the whole answer to "does a witnessed failure of self-representation generate a necessary new admission?"

> **No — it generates a conditional necessity.** Given the commitment *"the demand must be met while the old report and old action are preserved"*, the extension must be structurally new. Absent that commitment, the obstruction is a fact about a presentation, not an imperative: the same obstruction is satisfied by the stationary model (do nothing) and by the extending model.

This is the exact formal content of "the mechanism that discovers an obstruction is not the mechanism that generates structure." Discovery = `¬Represents`. Generation = the reification admission, whose price is now proved.

---

## 7. Continuation implication matrix

| # | Proposition | Verdict | Basis |
|---|---|---|---|
| 1 | A successor is permitted | not implied by anything here | permissive rule ≠ necessity |
| 2 | A successor exists | countermodel: `Void` | `void_permits_nothing` |
| 3 | A successor is constructible | needs a supplied operation | `build`, `Selector` |
| 4 | Every permitted successor is a genuine extension | **false** | `Su_fixed`: an identity step |
| 5 | Some genuine extension is necessary | **false unconditionally** | §6 stationary model |
| 6 | A minimum genuine extension exists | yes, priced | `repair_possible` |
| 7 | The minimum extension is unique | **false** | `secT ≠ secF` on the unit |
| 8 | Unique up to justified equivalence | yes, relative to declared preservation | §3 |
| 9 | Further continuation is necessary | only under a renewed demand | §6 again |
| 10 | Unbounded continuation is possible | yes, with a selector | `dist_build` |
| 11 | Unbounded continuation is necessary | **false** | finite hosts; `not_fresh_bool` |
| 12 | A completed infinite construction exists | not established; needs choice | §8 |

The two rows that matter for the coda: **(4)** kills "total transition function ⇒ progress" and **(7)** kills "canonical extension" without an equivalence contract.

---

## 8. Anti-saturation audit

`Fresh α := ∀ xs, ∃ y, ¬Mem y xs`.

- `fresh_no_cover`: `Fresh α → ¬∃ xs, Cover xs` — constructive.
- `not_fresh_bool`: `¬Fresh Bool` — no finite host satisfies it.
- `selector_gives_fresh`, `build`, `dist_build`, `length_build`: **a supplied selection function** yields arbitrarily long pairwise-distinguishable stocks. This is the only route to unboundedness in the development.
- The converse (`¬∃ cover → Fresh`) is **excluded middle**; the converse of `Selector → Fresh` is **choice**. Neither is used; both are recorded in §13.

**Verdict.** Anti-saturation does not found unboundedness; it *restates* it, and in the constructive direction it silently upgrades a $\forall\exists$ into a function. Read as a local rule (`sel : List α → α` avoiding its argument) it is honest but strictly stronger than what it was meant to explain. Read as a global axiom it assumes the supply it was introduced to establish.

---

## 9. Counting and induction boundary

```lean
def it (S) (n) (a) := Nat.rec a (fun _ ih => S ih) n
def Gen (S) (z) : Prop := ∀ a, ∃ n, it S n z = a

gen_iff_induction : Gen S z ↔ ∀ P, P z → (∀ x, P x → P (S x)) → ∀ a, P a
```

Generation from a base **is** full induction — neither is weaker, and the proof is a two-line induction in each direction. But a successor-like law is not enough:

`Su : Nat ⊕ Unit → Nat ⊕ Unit` with `inl n ↦ inl (n+1)`, `inr u ↦ inr u`:

- `Su_reaches : it Su n (inl 0) = inl n`
- `unreachable : ¬ Gen Su (inl 0)` — the fixed point is never reached
- `induction_fails` — the carrier satisfies "there is a step" and "the step has a fixed point", yet fails full induction

This is the precise boundary requested in WOLAND-002 §10: **successor structure < generated successor structure = induction principle**. Recursion is a further construction and was not needed here.

---

## 10. Certified transition and preservation

Two resolutions of the same failing demand, one lawful, one not:

```lean
resolution_needs_preservation :
  (¬ Hit (only false) id) ∧
  (Hit (fun _ => True) id ∧ Keeps (only false) id (fun _ => True) id) ∧
  (Hit (only false) not ∧ ¬ Keeps (only false) id (only false) not)
```

The second resolution satisfies the target and destroys a retained evaluation; the first satisfies the target and keeps it. **A relation between a failing endpoint and a succeeding endpoint is insufficient** — exactly the failure mode the prompt warns about, now with a witness. Note the honest limit: `Keeps` here is one declared contract, not a universal notion of preservation.

---

## 11. Countermodel inventory

| # | Countermodel | Refutes |
|---|---|---|
| 1 | `Void` | "admission is implied by supply/availability" |
| 2 | `admission_not_distinction` | "admitted ⇒ distinguishable" |
| 3 | `subsingleton_no_edge` | "distinction needs only a carrier" |
| 4 | `gapF/gapT` (injective, gap) | "every obstruction is a collision" |
| 5 | `constF/constQ` (collapsing, no gap) | "every obstruction is an image gap" |
| 6 | `nonsplit` vs `split` (same carrier/report/fibers) | "carrier + report + fibers determine lifting" |
| 7 | `secT ≠ secF` | "the unit is determined by the laws" |
| 8 | `unlawful_repair` | "success at the target is enough for admissibility" |
| 9 | `not_fresh_bool` | "anti-saturation is a foundation" |
| 10 | `unreachable`, `induction_fails` | "a successor law gives generation/induction" |
| 11 | `Su_fixed` | "a total step function makes progress" |

---

## 12. Disputes and resolutions

**D1. Is obstruction one thing or many?** The Architect proposed one rule. The Adversary produced countermodel 4 and forced the split into dual forms; then countermodel 6 forced a third (law) shape, because in $\mathbb{Z}/4\to\mathbb{Z}/2$ every generator is representable. *Resolution:* one rule (carried structure), two dual failure modes, one derived mode requiring term evaluation. Rows 4 and 5 are the theorems that keep the modes apart.

**D2. Does obstruction force extension?** The Minimalist demanded the distinction between "a resolution must be new" and "a resolution must occur". *Resolution:* §6. The necessity claim survives only in the conditional form; the priced form is separate. This is the principal correction to the earlier corpus's drift toward a continuation mandate.

**D3. Is the unit generated?** Resolved by `unit_is_data`, negatively. Consequence accepted: the coda of the poem is the correct mathematical statement, and any claim to derive structure without a signature is unsound.

**D4. Is anti-saturation acceptable as a primitive?** Rejected. It is either a supplied selector (strictly stronger than needed and presupposing supply) or a global axiom restating the conclusion.

**D5. Is a period obstruction a separate phenomenon?** No: it is the equation instance $t^2=e$ of `no_hom_section_of_equation` (`period_obstruction`). But it is *not* an image or fiber obstruction — that is the point of §5.1.

**Unresolved (kept open, not papered over):** the cocycle/change-of-section calculus for central extensions (associativity constraint, obstruction class vs numerical residual) is argued in the prior corpus but **not mechanized here**; the minimal-cost analyses (glyph stock, critical families) are likewise not re-mechanized. Nothing in this report depends on them.

---

## 13. Host-metatheory debt

| Host commitment | Where used | Native? |
|---|---|---|
| `Bool`, `Bool.xor`, `&&`, `not` | every finite model | host |
| `Nat`, `Nat.rec` | `it`, `build` | host |
| `List`, `Sum`, `Prod`, `Function.Injective` | carriers | host |
| `Subsingleton.elim` | `subsingleton_no_edge`, unit lemmas | host |
| `decide` (kernel reduction) | 4-element checks | host |
| functional extensionality | *not used* | — |
| `propext`, `Quot.sound` | *not used* | — |
| `Classical.choice`, excluded middle | **not used** | — |

**Recorded but unused choice principles:** the converse `¬∃cover → Fresh` (excluded middle), and `Fresh → Selector` (choice). The report does **not** claim these converses, so no axiom is imported.

---

## 14. What is not claimed

- No claim that every obstruction has a resolution that *preserves the old action* — the opposite is proved.
- No claim that the priced repair is minimum; only that it exists and that its old points leave the image.
- No claim of uniqueness of extensions, canonical or otherwise, beyond `unit_is_data`.
- No derivation of arithmetic, geometry, or an infinite tower.
- No claim that `Keeps` is the unique preservation contract.
- No claim that roles above were independent agents.

---

## 15. Verification status — actual receipts

**No `lake build` was run in this session. No `#print axioms` output is reported. Nothing below is a compiler receipt.**

What is true: the source is complete, uses only `import Init`, contains no `sorry`/`admit`/`axiom`, and by source inspection invokes no classical reasoning or choice. Three steps are flagged for the first compile:

1. `cases`/`nomatch` on `Sum.inl _ = Sum.inr _` in `Count.lean` (`unreachable`).
2. The four-case `decide` checks in `Signature.lean` (`g4_sq_no_fixed`, `nonsplit_report_hom`).
3. Defeq-based `exact` steps in `hom_ev`, `represents_comp`, and `gen_iff_induction` (definitional unfolding of `ev`, `Function.comp`, and `Nat.rec`).

Commands, once a toolchain is present:

```sh
lake build
lake env lean WolandVoid.lean
```

The audit list at the end of `WolandVoid.lean` covers every principal theorem. Treat any output as a receipt **only** if produced by that build.

---

## 16. Remaining foundational obstruction

The conditional structure of §6 is stable, but one obligation is untouched: **nothing here generates the first demand.** `Represents`, `Factors`, and the reification commitment are all relative to a report that someone admitted. The development shows that *given* a report and a reification commitment, structure is forced and priced; it does not show why a report is admitted. Attempts to close this by anti-saturation, by "nature removes obstruction", or by "construct the minimum" all fail for the same reason: each presupposes a demand. The honest statement is that the generator is an admission, and `unit_is_data` shows that this is not a defect peculiar to the void — it is the general condition of every unit in every signature.

---

## 17. Final answer

> **Smallest defensible foundation:** a *report* (a carried distinction), a *demand* (a function that must be carried, or an endomorphism that must be realised), and *reification* (the commitment that the demand must be met while the old report and old action are preserved). From these three, genuine continuation is **necessary** — and the necessity is a theorem, not an imperative: any resolution must move at least one old point off the old image (`no_repair_keeps_old_image`), and a resolution exists at the price of a copy of the codomain (`repair_possible`). Drop reification and stationary models remain; keep it and continuation is forced to be structural.

> **What generates the generator:** nothing inside the construction. Every generator is a unit, every unit is admitted, and two lawful sections that differ only there prove it. That is the price of admission, and it is the only thing the mathematics will not derive.

---

## Appendix — complete project

Each heading is a file relative to `WolandVoid/`.

<details>
<summary>lean-toolchain</summary>

```text
leanprover/lean4:v4.35.0
```

</details>

<details>
<summary>lakefile.lean</summary>

```lean
import Lake
open Lake DSL

package wolandVoid

@[default_target]
lean_lib WolandVoid
```

</details>

<details>
<summary>WolandVoid/Void.lean · admission, supply, first distinction</summary>

```lean
import Init

/-!
# WolandVoid.Void

The void inscription, supply versus admission, and the first witnessed distinction.
-/

namespace Woland

/-- A presentation on a host carrier: the predicate of what has been admitted. -/
structure Pres (α : Type) where
  adm : α → Prop

/-- The void: a host carrier with nothing admitted. -/
def Void (α : Type) : Pres α := ⟨fun _ => False⟩

/-- A use is permitted only on admitted material. -/
def Uses (P : Pres α) (p : α → Prop) : Prop := ∀ x, p x → P.adm x

theorem void_permits_nothing (p : α → Prop) :
    Uses (Void α) p ↔ ∀ x, ¬ p x :=
  ⟨fun h x hx => h x hx, fun h x hx => h x hx⟩

/-- The host supplies both bits; the presentation admits one. -/
theorem supply_not_admission :
    ∃ P : Pres Bool, P.adm false ∧ ¬ P.adm true :=
  ⟨⟨fun b => b = false⟩, rfl, fun h => Bool.false_ne_true h.symm⟩

/-- An admitted thing is not yet a distinction. -/
theorem admission_not_distinction (P : Pres Bool) (h : P.adm false) :
    ¬ ∃ R : Bool → Bool → Prop, (∀ x, ¬ R x x) ∧ R false false := by
  rintro ⟨R, ir, hR⟩
  exact ir false hR

/-- A witnessed irreflexive edge forces two distinct endpoints. -/
theorem edge_gives_two (R : α → α → Prop) (ir : ∀ x, ¬ R x x)
    {a b : α} (h : R a b) : a ≠ b := by
  intro e
  rw [e] at h
  exact ir b h

/-- On a carrier with at most one admitted element, no witnessed irreflexive edge exists. -/
theorem subsingleton_no_edge [Subsingleton α] (R : α → α → Prop) (ir : ∀ x, ¬ R x x) :
    ¬ ∃ a b, R a b := by
  rintro ⟨a, b, h⟩
  have e : a = b := Subsingleton.elim a b
  rw [e] at h
  exact ir b h

end Woland
```

</details>

<details>
<summary>WolandVoid/Report.lean · representability, the two dual forms, separations</summary>

```lean
import Init

/-!
# WolandVoid.Report

One rule: carried structure. Two dual failure modes, separated by countermodels.
-/

namespace Woland

variable {X Y V : Type}

/-- `t` is representable over the report `f` when some endomorphism of `X` descends to `t`. -/
def Represents (f : X → Y) (t : Y → Y) : Prop :=
  ∃ s : X → X, ∀ x, f (s x) = t (f x)

/-- The demand `q` is carried by the report `f`. -/
def Factors (f : X → Y) (q : X → V) : Prop :=
  ∃ q' : Y → V, ∀ x, q x = q' (f x)

theorem represents_comp {f : X → Y} {t t' : Y → Y}
    (h : Represents f t) (h' : Represents f t') : Represents f (t' ∘ t) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  refine ⟨s' ∘ s, fun x => ?_⟩
  show f (s' (s x)) = t' (t (f x))
  rw [hs' (s x), hs x]

theorem represents_image (f : X → Y) (t : Y → Y) (h : Represents f t) :
    ∀ x, ∃ z, f z = t (f x) := by
  obtain ⟨s, hs⟩ := h
  exact fun x => ⟨s x, hs x⟩

theorem represents_of_selector (f : X → Y) (t : Y → Y)
    (sel : (y : Y) → (∃ z, f z = y) → X)
    (spec : ∀ y h, f (sel y h) = y)
    (h : ∀ x, ∃ z, f z = t (f x)) : Represents f t :=
  ⟨fun x => sel _ (h x), fun x => spec _ (h x)⟩

/-! ## An image gap with no collision -/

def gapF : Bool → Bool × Bool := fun b => (b, false)
def gapT : Bool × Bool → Bool × Bool := fun p => (p.1, true)

theorem gapF_injective : Function.Injective gapF := by
  intro a b h
  exact congrArg Prod.fst h

theorem gap_not_represents : ¬ Represents gapF gapT := by
  rintro ⟨s, hs⟩
  have h := congrArg Prod.snd (hs false)
  exact Bool.false_ne_true h

/-! ## A collapsing report with a fiber obstruction and no image gap -/

def constF : Bool → Unit := fun _ => ()
def constQ : Bool → Bool := fun b => b

theorem constQ_not_factors : ¬ Factors constF constQ := by
  rintro ⟨q', hq⟩
  have h1 := hq false
  have h2 := hq true
  exact Bool.false_ne_true (h1.trans h2.symm)

theorem constQ_trivial_represents (t : Unit → Unit) : Represents constF t :=
  ⟨fun _ => (), fun x => Subsingleton.elim _ _⟩

/-! ## The separations -/

theorem image_without_fiber :
    (¬ Represents gapF gapT) ∧ Function.Injective gapF :=
  ⟨gap_not_represents, gapF_injective⟩

theorem fiber_without_image (t : Unit → Unit) :
    (¬ Factors constF constQ) ∧ Represents constF t :=
  ⟨constQ_not_factors, constQ_trivial_represents t⟩

end Woland
```

</details>

<details>
<summary>WolandVoid/Signature.lean · terms, evaluation, the unit, the law obstruction</summary>

```lean
import Init

/-!
# WolandVoid.Signature

Top-down: the unit is admitted data. Bottom-up: an equation obstruction that is
neither a collision nor an image gap.
-/

namespace Woland

/-! ## The unit is not generated -/

structure SigU (α : Type) where
  s : α → α

def HomU {α β : Type} (f : α → β) (A : SigU α) (B : SigU β) : Prop :=
  ∀ x, f (A.s x) = B.s (f x)

def yU : SigU Bool := ⟨not⟩
def xU : SigU (Bool × Bool) := ⟨fun p => (!p.1, p.2)⟩

def secT : Bool → Bool × Bool := fun b => (b, true)
def secF : Bool → Bool × Bool := fun b => (b, false)

theorem report_is_hom : HomU Prod.fst xU yU := fun p => rfl
theorem secT_hom : HomU secT yU xU := fun b => rfl
theorem secF_hom : HomU secF yU xU := fun b => rfl
theorem secT_section : ∀ b, Prod.fst (secT b) = b := fun b => rfl
theorem secF_section : ∀ b, Prod.fst (secF b) = b := fun b => rfl

/-- Two lawful sections differ at the unit. -/
theorem sections_differ_on_unit : secT true ≠ secF true := by
  intro h
  exact Bool.false_ne_true (congrArg Prod.snd h.symm)

theorem unit_is_data :
    HomU Prod.fst xU yU ∧ HomU secT yU xU ∧ HomU secF yU xU ∧
    (∀ b, Prod.fst (secT b) = b) ∧ (∀ b, Prod.fst (secF b) = b) ∧
    secT true ≠ secF true :=
  ⟨report_is_hom, secT_hom, secF_hom, secT_section, secF_section, sections_differ_on_unit⟩

/-- The lift of the unit is a single admitted value; two incompatible admissions are an obstruction. -/
theorem unit_admission_is_single :
    ¬ ∃ c : Bool × Bool, secT false = c ∧ secF false = c := by
  rintro ⟨c, h1, h2⟩
  exact Bool.false_ne_true (congrArg Prod.snd (h1.trans h2.symm)).symm

/-! ## Terms over a constant-and-successor signature -/

structure Sig1 (α : Type) where
  e : α
  s : α → α

def Hom1 {α β : Type} (f : α → β) (A : Sig1 α) (B : Sig1 β) : Prop :=
  f A.e = B.e ∧ ∀ x, f (A.s x) = B.s (f x)

inductive Tm : Type
  | var : Nat → Tm
  | nil : Tm
  | suc : Tm → Tm

def ev {α : Type} (A : Sig1 α) (ρ : Nat → α) : Tm → α
  | .var n => ρ n
  | .nil => A.e
  | .suc t => A.s (ev A ρ t)

/-- An operation-preserving map commutes with evaluation of every term. -/
theorem hom_ev {α β : Type} (A : Sig1 α) (B : Sig1 β) (f : α → β)
    (hf : Hom1 f A B) (ρ : Nat → α) (t : Tm) :
    f (ev A ρ t) = ev B (fun n => f (ρ n)) t := by
  induction t with
  | var n => rfl
  | nil => exact hf.1
  | suc t ih => exact (hf.2 (ev A ρ t)).trans (congrArg B.s ih)

/-- An equation that holds downstairs everywhere and fails upstairs everywhere
    excludes every operation-preserving section. -/
theorem no_hom_section_of_equation
    {α β : Type} (A : Sig1 α) (B : Sig1 β) (f : α → β)
    (t₁ t₂ : Tm)
    (down : ∀ ρ : Nat → β, ev B ρ t₁ = ev B ρ t₂)
    (up : ∀ σ : Nat → α, ev A σ t₁ ≠ ev A σ t₂) :
    ¬ ∃ sec : β → α, Hom1 sec B A ∧ ∀ y, f (sec y) = y := by
  rintro ⟨sec, hsec, -⟩
  have key : ∀ (t : Tm) (ρ : Nat → β),
      ev A (fun n => sec (ρ n)) t = sec (ev B ρ t) :=
    fun t ρ => (hom_ev B A sec hsec ρ t).symm
  let ρ₀ : Nat → β := fun _ => B.e
  have heq : ev A (fun n => sec (ρ₀ n)) t₁ = ev A (fun n => sec (ρ₀ n)) t₂ := by
    rw [key t₁ ρ₀, key t₂ ρ₀, down ρ₀]
  exact up (fun n => sec (ρ₀ n)) heq

/-! ## The split and nonsplit extensions share carrier, constant and report -/

theorem not_not (b : Bool) : !(!b) = b := by cases b <;> rfl

def z2 : Sig1 Bool := ⟨false, not⟩

def splitA : Sig1 (Bool × Bool) := ⟨(false, false), fun p => (!p.1, p.2)⟩

def mul4 (x y : Bool × Bool) : Bool × Bool :=
  (Bool.xor x.1 y.1, Bool.xor x.2 (Bool.xor y.2 (x.1 && y.1)))

def g4 : Bool × Bool := (true, false)

def nonsplitA : Sig1 (Bool × Bool) := ⟨(false, false), fun p => mul4 g4 p⟩

theorem split_report_hom : Hom1 Prod.fst splitA z2 := by
  refine ⟨rfl, fun p => ?_⟩
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> decide

theorem nonsplit_report_hom : Hom1 Prod.fst nonsplitA z2 := by
  refine ⟨rfl, fun p => ?_⟩
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> decide

/-- Every lift of the downstairs generator has order four. -/
theorem g4_sq_no_fixed (x : Bool × Bool) : mul4 g4 (mul4 g4 x) ≠ x := by
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> decide

theorem split_has_hom_section :
    ∃ sec : Bool → Bool × Bool, Hom1 sec z2 splitA ∧ ∀ y, Prod.fst (sec y) = y :=
  ⟨fun b => (b, false), ⟨rfl, fun b => rfl⟩, fun b => rfl⟩

theorem nonsplit_no_hom_section :
    ¬ ∃ sec : Bool → Bool × Bool, Hom1 sec z2 nonsplitA ∧ ∀ y, Prod.fst (sec y) = y :=
  no_hom_section_of_equation nonsplitA z2 Prod.fst
    (Tm.suc (Tm.suc (Tm.var 0))) (Tm.var 0)
    (fun ρ => not_not (ρ 0))
    (fun σ => g4_sq_no_fixed (σ 0))

/-- Period obstruction recovered as the equation instance `suc (suc x) = x`. -/
theorem period_obstruction :
    (∀ ρ : Nat → Bool, ev z2 ρ (Tm.suc (Tm.suc (Tm.var 0))) = ev z2 ρ (Tm.var 0)) ∧
    (∀ σ : Nat → Bool × Bool,
      ev nonsplitA σ (Tm.suc (Tm.suc (Tm.var 0))) ≠ ev nonsplitA σ (Tm.var 0)) :=
  ⟨fun ρ => not_not (ρ 0), fun σ => g4_sq_no_fixed (σ 0)⟩

/-- Same carrier, same constant, same report; different lifting behaviour. -/
theorem signatures_same_data_different_lifts :
    splitA.e = nonsplitA.e ∧
    (∃ sec : Bool → Bool × Bool, Hom1 sec z2 splitA ∧ ∀ y, Prod.fst (sec y) = y) ∧
    (¬ ∃ sec : Bool → Bool × Bool, Hom1 sec z2 nonsplitA ∧ ∀ y, Prod.fst (sec y) = y) :=
  ⟨rfl, split_has_hom_section, nonsplit_no_hom_section⟩

end Woland
```

</details>

<details>
<summary>WolandVoid/Reify.lean · the reification pair</summary>

```lean
import WolandVoid.Report

/-!
# WolandVoid.Reify

Necessity is conditional; resolution is priced.
-/

namespace Woland

/-- If a resolution preserves the old action on old points, the old report already worked.
    Hence any resolution must move an old point off the old image. -/
theorem no_repair_keeps_old_image
    {X Y : Type} (f : X → Y) (t : Y → Y) (h : ¬ Represents f t)
    {X' Y' : Type} (f' : X' → Y') (t' : Y' → Y') (i : X → X') (j : Y → Y')
    (compat : ∀ x, f' (i x) = j (f x))
    (tcompat : ∀ y, t' (j y) = j (t y))
    (inj : Function.Injective j)
    (s' : X' → X') (hs' : ∀ z, f' (s' z) = t' (f' z))
    (s : X → X) (hs : ∀ x, s' (i x) = i (s x)) : False := by
  apply h
  refine ⟨s, fun x => ?_⟩
  have h1 : f' (s' (i x)) = t' (f' (i x)) := hs' (i x)
  rw [hs x] at h1
  rw [compat (s x)] at h1
  rw [compat x, tcompat (f x)] at h1
  exact inj h1

/-! ## A resolution that always exists, at a declared price -/

def reedF {X Y : Type} (f : X → Y) : X ⊕ Y → Y
  | .inl x => f x
  | .inr y => y

def reedS {X Y : Type} (f : X → Y) (t : Y → Y) : X ⊕ Y → X ⊕ Y
  | .inl x => .inr (t (f x))
  | .inr y => .inr (t y)

theorem reed_represents {X Y : Type} (f : X → Y) (t : Y → Y) :
    ∀ z, reedF f (reedS f t z) = t (reedF f z) := by
  intro z
  cases z with
  | inl x => rfl
  | inr y => rfl

theorem repair_possible {X Y : Type} (f : X → Y) (t : Y → Y) :
    (∀ x, reedF f (Sum.inl x) = f x) ∧ ∀ z, reedF f (reedS f t z) = t (reedF f z) :=
  ⟨fun x => rfl, reed_represents f t⟩

/-- The price is paid by moving every old point outside the old image. -/
theorem repair_moves_old_points {X Y : Type} (f : X → Y) (t : Y → Y) :
    ∀ x, ∃ y, reedS f t (Sum.inl x) = Sum.inr y :=
  fun x => ⟨t (f x), rfl⟩

end Woland
```

</details>

<details>
<summary>WolandVoid/Transition.lean · success is not admissibility</summary>

```lean
import Init

/-!
# WolandVoid.Transition

Two resolutions of one failing demand; a preservation contract separates them.
-/

namespace Woland

def Hit (live : Bool → Prop) (ev : Bool → Bool) : Prop :=
  ∃ x, live x ∧ ev x = true

def Keeps (live : Bool → Prop) (ev : Bool → Bool)
    (live' : Bool → Prop) (ev' : Bool → Bool) : Prop :=
  ∀ x, live x → ev' x = ev x

theorem failing_task : ¬ Hit (fun b => b = false) id := by
  rintro ⟨x, hx, h⟩
  exact Bool.false_ne_true (hx.symm.trans h)

theorem lawful_repair :
    Hit (fun _ => True) id ∧ Keeps (fun b => b = false) id (fun _ => True) id :=
  ⟨⟨true, trivial, rfl⟩, fun x _ => rfl⟩

theorem unlawful_repair :
    Hit (fun b => b = false) Bool.not ∧
    ¬ Keeps (fun b => b = false) id (fun b => b = false) Bool.not := by
  refine ⟨⟨false, rfl, rfl⟩, ?_⟩
  intro h
  exact Bool.false_ne_true (h false rfl).symm

theorem resolution_needs_preservation :
    (¬ Hit (fun b => b = false) id) ∧
    (Hit (fun _ => True) id ∧ Keeps (fun b => b = false) id (fun _ => True) id) ∧
    (Hit (fun b => b = false) Bool.not ∧
      ¬ Keeps (fun b => b = false) id (fun b => b = false) Bool.not) :=
  ⟨failing_task, lawful_repair, unlawful_repair⟩

end Woland
```

</details>

<details>
<summary>WolandVoid/Count.lean · generation is induction; successor laws are not enough</summary>

```lean
import Init

/-!
# WolandVoid.Count

Generation from a base is equivalent to full induction; a step law is not enough.
-/

namespace Woland

def it (S : α → α) (n : Nat) (a : α) : α :=
  Nat.rec a (fun _ ih => S ih) n

def Gen (S : α → α) (z : α) : Prop := ∀ a, ∃ n, it S n z = a

theorem gen_iff_induction (S : α → α) (z : α) :
    Gen S z ↔ ∀ P : α → Prop, P z → (∀ x, P x → P (S x)) → ∀ a, P a := by
  constructor
  · intro h P hz hs a
    obtain ⟨n, hn⟩ := h a
    rw [← hn]
    clear hn a
    induction n with
    | zero => exact hz
    | succ n ih => exact hs _ ih
  · intro h a
    exact h (fun a => ∃ n, it S n z = a) ⟨0, rfl⟩
      (fun x hx => by obtain ⟨n, hn⟩ := hx; exact ⟨n+1, congrArg S hn⟩) a

/-! ## An injective step with an unreachable fixed point -/

def Su (x : Nat ⊕ Unit) : Nat ⊕ Unit
  | .inl n => .inl (n+1)
  | .inr u => .inr u

theorem Su_reaches (n : Nat) : it Su n (Sum.inl 0) = Sum.inl n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Su ih

theorem Su_fixed : Su (Sum.inr ()) = Sum.inr () := rfl

theorem unreachable : ¬ Gen Su (Sum.inl 0) := by
  intro h
  obtain ⟨n, hn⟩ := h (Sum.inr ())
  rw [Su_reaches n] at hn
  cases hn

theorem induction_fails :
    ¬ (∀ P : (Nat ⊕ Unit) → Prop,
        P (Sum.inl 0) → (∀ x, P x → P (Su x)) → ∀ a, P a) := by
  intro h
  exact unreachable ((gen_iff_induction Su (Sum.inl 0)).mpr h)

end Woland
```

</details>

<details>
<summary>WolandVoid/Fresh.lean · anti-saturation audit</summary>

```lean
import Init

/-!
# WolandVoid.Fresh

Anti-saturation, its local replacement, and what each presupposes.
-/

namespace Woland

def Mem (a : α) : List α → Prop
  | [] => False
  | b :: bs => a = b ∨ Mem a bs

def Cover (xs : List α) : Prop := ∀ y, Mem y xs

def Fresh (α : Type) : Prop := ∀ xs : List α, ∃ y, ¬ Mem y xs

theorem fresh_no_cover (h : Fresh α) : ¬ ∃ xs : List α, Cover xs := by
  rintro ⟨xs, hall⟩
  obtain ⟨y, hy⟩ := h xs
  exact hy (hall y)

theorem not_fresh_bool : ¬ Fresh Bool := by
  intro h
  obtain ⟨y, hy⟩ := h [false, true]
  cases y with
  | false => exact hy (Or.inl rfl)
  | true => exact hy (Or.inr (Or.inl rfl))

/-! ## A local rule, and what it buys -/

def Selector (α : Type) := (xs : List α) → { y : α // ¬ Mem y xs }

theorem selector_gives_fresh (S : Selector α) : Fresh α :=
  fun xs => ⟨(S xs).1, (S xs).2⟩

def Dist : List α → Prop
  | [] => True
  | a :: as => ¬ Mem a as ∧ Dist as

def build (sel : List α → α) : Nat → List α
  | 0 => []
  | n+1 => sel (build sel n) :: build sel n

theorem dist_build (sel : List α → α) (h : ∀ xs, ¬ Mem (sel xs) xs) :
    ∀ n, Dist (build sel n) := by
  intro n
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨h (build sel n), ih⟩

theorem length_build (sel : List α → α) : ∀ n, (build sel n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show (build sel n).length + 1 = n + 1
      rw [ih]

end Woland
```

</details>

<details>
<summary>WolandVoid.lean · entry point and axiom audit</summary>

```lean
import WolandVoid.Void
import WolandVoid.Report
import WolandVoid.Signature
import WolandVoid.Reify
import WolandVoid.Transition
import WolandVoid.Count
import WolandVoid.Fresh

open Woland

-- admission and first distinction
#print axioms edge_gives_two
#print axioms subsingleton_no_edge
#print axioms supply_not_admission

-- one rule, two dual forms, separations
#print axioms represents_image
#print axioms represents_comp
#print axioms gap_not_represents
#print axioms constQ_not_factors
#print axioms image_without_fiber
#print axioms fiber_without_image

-- the unit is admitted data
#print axioms unit_is_data
#print axioms unit_admission_is_single
#print axioms hom_ev
#print axioms no_hom_section_of_equation
#print axioms period_obstruction
#print axioms signatures_same_data_different_lifts
#print axioms split_has_hom_section
#print axioms nonsplit_no_hom_section

-- reification pair
#print axioms no_repair_keeps_old_image
#print axioms repair_possible
#print axioms repair_moves_old_points

-- transition
#print axioms resolution_needs_preservation

-- counting
#print axioms gen_iff_induction
#print axioms unreachable
#print axioms induction_fails

-- anti-saturation
#print axioms fresh_no_cover
#print axioms not_fresh_bool
#print axioms dist_build
#print axioms length_build
```

</details>

---

**Bottom line.** Lift and forget are one condition: *carried structure over a report*. Composition is not a new operation — it is where the same condition is finally tested against a law rather than against a single value, which is why it is the only place the unit shows up as a cost rather than a convenience. The obstruction discovers; it does not generate. What generates is the admission that a discovered distinction must be represented — and that admission is never free, never unique, and never among the generators.