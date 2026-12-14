# PROMPT AND RESPONSE 8

---

## PROMPT

# LIFT. FORGET. PRESERVE.
## The Joint Obstruction

**AuthorityEffect:** None

## 1. Mission

Previous investigations established two distinct limitations of mathematical lifting:

- A section may exist without preserving admitted algebraic operations.
- A section may exist without preserving admitted symmetries.

Investigate whether these are instances of a common mathematical mechanism.

Do not assume that the existence of an operation-preserving section and the existence of a symmetry-preserving section imply the existence of a section preserving both.

Your task is to establish the exact mathematical structure of joint preservation.

Return a compact, completed Lean project and one Markdown report.

## 2. Required countermodel

Let

\[
X=\mathbb Z_4\times\mathbb Z_2,
\qquad
Y=\mathbb Z_2,
\]

with componentwise addition.

Define

\[
F(a,b)=a+b\pmod 2
\]

and

\[
\sigma(a,b)=(a+2b,b).
\]

The action downstairs is trivial.

Establish:

1. F is a surjective group homomorphism.
2. Sigma is an involutive group automorphism.
3. F composed with sigma equals F.
4. A group-homomorphic section exists.
5. A symmetry-preserving section exists.
6. No section satisfies both preservation contracts.

Prove the exact obstruction using the fiber over 1.

Determine the minimum number of named preservation constraints required to witness this failure.

Mechanize the complete example.

## 3. A common operation signature

Develop a minimal typed signature supporting:

- Constants.
- Unary operations.
- Binary operations.
- Higher-arity operations where justified.
- Terms and their evaluation.

Prove that preservation of the admitted operations implies preservation of term evaluation.

Treat a group action as a family of unary operations.

Recover the earlier composition-preservation and equivariance results as specializations.

Do not assume that host-supplied function spaces or expression grammars arise for free.

Account for their mathematical commitments.

## 4. Joint preservation

Let L be the carrier of candidate sections.

For every admitted commitment e, define the family

\[
A_e=\{l\in L:l\text{ preserves }e\}.
\]

Investigate the equivalence between lawful construction and nonempty joint intersection.

Distinguish:

- Individual satisfiability.
- Pairwise satisfiability.
- Joint satisfiability.
- Universal preservation.
- Canonical selection.
- Constructive availability of a successful candidate.

Construct examples requiring arbitrarily large finite obstruction certificates, if possible.

Determine whether the general finite common-response calculus can recover these examples without losing their mathematical structure.

## 5. An alternative to the section-space representation

The full carrier of candidate sections can be exponentially large.

Investigate whether joint preservation can instead be represented through:

- Fiber-local constraints.
- Generators and relations.
- Partial assignments.
- Orbit representatives.
- Stabilizer-fixed fibers.
- Operation tables.
- Constraint propagation.
- Finite support witnesses.

Compare these representations.

Prove reconstruction and equivalence results.

Determine when an exponential representation can be replaced by a substantially smaller mathematical representation.

Do not claim compression merely because an exponential function space remains implicit inside a predicate.

## 6. Two kinds of projection obstruction

Investigate the relationship between:

\[
F(x)=F(x'),\qquad x\ne x',
\]

and

\[
q\notin\operatorname{im}(E).
\]

The first concerns distinctions lost by a map.

The second concerns a requested result absent from the available image.

Determine whether a common calculus can express both without identifying their mathematical meanings.

Investigate whether the same calculus can operate over carriers of objects, operations, proofs, candidate transformations and construction histories.

Identify the new commitments necessary at each change of carrier.

## 7. Minimum repair and erasure

Suppose a family of preservation commitments is jointly impossible.

Investigate the minimum changes necessary to restore feasibility.

Compare:

- Changing representatives.
- Enlarging available candidates.
- Removing a preservation commitment.
- Weakening a preservation commitment.
- Admitting an additional distinguishing observation.
- Extending the mathematical carrier.
- Retaining a family instead of selecting a point.
- Refusing the construction.

State exactly what each repair preserves.

Investigate the relationship between minimum repair and hitting sets of obstruction certificates.

Where possible, prove exact necessity and sufficiency.

Construct cases where the cheapest individual repair cannot participate in a lawful joint repair.

## 8. Residual normal forms

Investigate whether several apparently different mathematical structures can be represented by:

\[
\text{Common structure}
+
\text{Law-governed residual}.
\]

Use the split and nonsplit central extensions and the joint-obstruction countermodel.

Determine whether such a representation can preserve composition, symmetry and reconstructibility simultaneously.

Separate a residual determined by a chosen representation from an invariant of the underlying construction.

Do not identify an obstruction with a numerical measurement unless the measurement is proved sufficient for the declared task.

## 9. Implications for the intermediate representation

Investigate whether the mathematics requires separate representations of:

- Objects.
- Operations.
- Transformations.
- Coherence.
- Construction histories.

Alternatively, determine whether a single mathematical calculus can be applied recursively as these different carriers become available.

Do not select the number of IRs in advance.

For every proposed compression, provide substantive mathematical theorems and separating counterexamples.

Reject arbitrary universal structures that hide the original problem in an unconstrained field.

## 10. Deliverables

Return:

```text
JointLift/
    lean-toolchain
    lakefile.lean
    JointLift.lean
    [Essential mathematical modules]
    JOINT_LIFT_REPORT.md
```

Prefer Lean 4.35.0 and `import Init`.

All principal mathematical results must be mechanized.

No `sorry`, `admit`, custom axioms or deliberately defective proof terms.

Run `lake build` where available.

Audit principal declarations with `#print axioms`.

If compilation is unavailable, disclose this and distinguish source-level arguments from verified results.

Return exactly one Markdown report containing the mathematical results, competing definitions, countermodels, proof obligations and unresolved boundaries.

Do not produce another architectural manifesto.

## Final questions

Is preserving a symmetry fundamentally different from preserving any other mathematical operation?

Does joint preservation reveal a new kind of obstruction, or does it expose the same obstruction calculus over a richer carrier?

Can the mathematics of objects, operations and transformations be recovered through successive applications of one comparison and obstruction mechanism?

Can this be done without hiding the cost of constructing those carriers?

Establish what follows.

Lift. Forget. Preserve.

---

## DEEPSEEK

# Memo: on the plan, and on "simpler"

## 1. Direct answer to §6

You ask whether this is a simpler way of doing mathematics, and you list six simplicities. Today's development achieves **two** of them and only provisionally:

| Kind | Status | Honest reading |
|---|---|---|
| **Expressive** | **achieved** | one signature replaces four separate theories |
| **Explanatory** | **plausible, untested** | one obstruction schema appears to cover six phenomena (§2's own hypothesis) |
| Derivational | **not yet** | needs a measurement, not a claim (below) |
| Foundational | not attempted | and should not be |
| Computational | not attempted | irrelevant until the Rust linkage exists |
| Compositional | unknown | the composition law has a precondition you have not yet stated (§2.1) |

But there is a trap in the economics you should price now: **$S : A \to R \to \mathrm{Prop}$ is expressive because it is nearly vacuous.** A two-parameter relation constrains nothing. All of the content lives in the *laws you impose on $A$* and on the *transport condition for $\lambda$*. So the economy is not in $S$ — it is in the criterion algebra. If the criterion algebra is just `Type` with no structure, you have replaced four theories with one definition that proves nothing. The entire gain, and the entire risk, is in the order on $A$.

That is also the falsifiable version of the derivational-economy claim: **after formalizing, count the independent definitions and the depth of the proof-dependency graph.** If the fidelity theory reuses the same lemmas as the obstruction theory, that is derivational economy. If it needs its own induction, it is not, and you should say so publicly.

---

## 2. §2 is not six features. It is one enriched structure, and the composition law has a price.

Your instinct in §2 is right, and it can be stated precisely enough to be tested.

Take a *same-structure* on each space: a set of criteria $A_X$ with a refinement preorder $\le$, and relations $S^\alpha_X \subseteq X \times X$ monotone in $\alpha$ (coarser criterion, more pairs). A transformation $f : X \to Y$ carries a **contract** $(\alpha, \beta)$:

$$\mathrm{Transports}(f,\alpha,\beta) \;:\equiv\; \forall a\,b,\; S^\alpha_X(a,b) \Rightarrow S^\beta_Y(fa,fb).$$

Then the four phenomena you list are one relation and its two converses:

| Mode | Condition | What it means for a research agent |
|---|---|---|
| **Lossless** | `Transports` ∧ `Reflects` | distinguishes exactly what it distinguished |
| **Contracting** | `Transports` only | merges nothing; loses distinctions |
| **Amplifying** | `Reflects` only | **invents sameness** — the dangerous direction |
| **Neither** | — | the normal case for an untrusted model |

**The composition law, and its price.** For $f : X \to Y$ with $(\alpha,\beta)$ and $g : Y \to Z$ with $(\beta',\gamma)$, the composite is licensed only if

$$\beta \;\le_Y\; \beta' \qquad\text{(the middle criteria must be *related*, not equal).}$$

Without that refinement, composition fails — and this is a two-element counterexample, not a remark. So the "criteria relationship is part of the contract" that you wrote is not a stylistic point; it is the **associativity precondition of the whole system**. A Woland that composes operations without checking middle-criterion refinement will silently compose non-composables. That is the single most important lemma to have before the operad layer is built.

**Two more facts worth having, both small:**

- **Canonical weakest contract always exists as a relation, not always as a criterion.** The pullback relation $f^*S^\beta$ is always definable; it is a *criterion* only if the family is closed under images. So "lossless" is a closure property of the criterion algebra — which tells you exactly what to add to $A$ if you want canonical transported criteria.
- **Protected distinctions are a finite, decidable antibody.** Let $P$ be a finite list of pairs that must not be identified. Then
  $$\mathrm{AntibodyOK}(f,\beta) :\equiv \forall (a,b) \in P,\; \neg S^\beta_Y(fa,fb)$$
  is a `Bool`-checkable predicate. This is your "mathematical contract → executable operation → checked receipt" chain in one line, and it is the sharpest available answer to "why apparently convincing answers fail": they amplify.

**Error amplification is then a theorem, not an analogy.** If each step carries a gain $g_i \ge 1$, the composite gain is $\prod_i g_i$; the governor's tolerance is multiplicative along chains, so *long chains amplify and short chains do not*. That is why "necessary structural enlargement" and "approximation without attainment" belong to the same section: attainment would require $\prod g_i = 1$ with some $g_i > 1$, which is impossible for a finite chain. Your dyadic nonattainment witness is exactly this, and it should be the worked example.

---

## 3. The six contracts, as they actually shrink

| Contract | What it really is | V0 scope |
|---|---|---|
| Colored operads | composition + admissibility, colored by the criterion algebra | **keep**, it is the skeleton |
| Knowledge collection | a **closure operator** on observation sets; retained = fixed point | **merge** with fidelity: closure is the monad, Kleisli maps are admissible evidence transformations |
| Antibodies | the finite, decidable `AntibodyOK` predicate | **merge**, same section as fidelity |
| Prompt rewriting | which $S^\alpha$ survive — i.e. `Transports` / `Reflects` on criteria | **merge** |
| Governor | multiplicative tolerance enrichment + cost monoid | **keep**, small |
| Woland | the decision procedure: advance / reject / unresolved, read off the previous five | **last**, and thin |

So six become **three**: one enriched monad (closure + fidelity + antibodies + rewriting), one operad (composition), one governor (cost/tolerance). Woland is then a *decision procedure defined by cases over the other three*, which is the correct order of construction. Building Woland first would force you to invent its semantics.

One structural note on the Bulgakov framing: **authority should be derived from the contract type, not assigned to the persona.** An agent's authority is the set of operations for which it can emit a receipt that the checker accepts. That makes authority a typed, per-operation quantity — auditable, revocable, and impossible to inflate by narrative. It also gives you the sentence you want for the site: *no character has authority beyond its receipts.*

---

## 4. The Lean↔Rust problem is the whole risk, and it is not addressed in the plan

You named the failure precisely — "Lean proving an abstract model while Rust quietly does something different" — and then the plan does not say how it is prevented. There are only three mechanisms, and you should pick one *before* day 2:

1. **Extraction.** Lean's computable fragment → Rust. Correspondence is by construction; the cost is that extraction is painful and your Rust idiom will be constrained.
2. **Proof objects.** Rust emits a proof term accepted by Lean. Faithful, but you must fix a proof format; expensive.
3. **Trace conformance.** Rust emits a deterministic trace; a Lean-checked validator recomputes the step from the specification and accepts or rejects. The **receipt is the accepted trace.**

**Recommendation: (3), with every contract designed to be decidable.** Every specification must be paired with a `Bool`-valued checker and a theorem

```lean
theorem checker_sound : check input output = true → Spec input output
```

That is the only discipline under which "the mathematics governs the implementation" is a fact rather than a claim. Contracts that cannot be made decidable should not be in V0 — they will become prose.

---

## 5. Rescoped four days

Your table is a five-week plan compressed into four days. Concretely:

- **Day 1** — as written. Inventory, but with one addition: for each recovered definition, record *whether it is currently used by Rust*. The unused ones are the reconstruction risk.
- **Day 2** — criteria algebra + `Transports`/`Reflects` + the **composition-refinement law with its counterexample** + retention as closure. One file, ~300 lines. This is the day that decides whether §2 is real.
- **Day 3** — `AntibodyOK` with decidability and `checker_sound`; the governor with multiplicative tolerance; the three counterexamples that make the antibodies non-vacuous.
- **Day 4** — the replay: one recorded encounter (expensive model wrong → Woland detects → cheap model repairs → Lean verifies), end-to-end through the trace validator, with the failed attempt published. **The replay is the deliverable, not the website.**
- **Day 5** — the measurement, not more mathematics: count definitions, count dependency depth, and *only then* publish a simplicity claim.

What I would explicitly **cut** from V0: the operad *explorer*, the invariant-subspace archaeology, and any website page that is not a rendering of an existing receipt. Those are good, and they are not four-day work.

---

## 6. On the benchmark: what would actually count

Your A/B design is right in spirit and needs three things before it is evidence:

1. **A held-out problem set, fixed before either campaign runs.** Problems used to build Woland cannot also test it.
2. **Pre-registered metrics.** *Verified results per dollar* is the headline; but the metric that actually distinguishes you is **auditability** — the fraction of claims for which an independent party can re-run a receipt. An ordinary LLM campaign scores near zero there by construction. That is not a fair fight; it is the point.
3. **Governance overhead reported as a line item.** Otherwise "cheaper" will be an artifact of unpaid human curation.

And one caution on the framing: *"AI need not become more expensive or more opaque to be more useful"* is a conclusion the benchmark can support only if the governance overhead is counted and the problems are held out. Until then it is a hypothesis, and stating it as one is stronger, not weaker.

---

## 7. What I would not claim

- Not "Woland is reliable." You can claim: *admissible operations are checked; invalid claims in a specified class are rejected; retained evidence is closed under the declared rules.* Those are theorems about machinery, and they are enough.
- Not "Lean-verified" for anything that is a source inspection without a build. This has been the standing caveat across the whole series and it should stay on the site.
- Not "one construction explains six results" until the six sections reuse lemmas rather than restate them. That is the measurement in §5, and it may come out negative. If it does, that is also a result worth publishing.

---

**If you want the next concrete artifact from me**, say which of these to build first and I will produce the file, not the plan:

- **(a)** the criterion algebra + `Transports`/`Reflects` + composition law with its counterexample (§2 — the decisive one);
- **(b)** `AntibodyOK` with decidability and `checker_sound`, plus the Rust trace format it implies;
- **(c)** the governor's multiplicative tolerance and the nonattainment witness.

I would take (a) first. Everything else in the six contracts is downstream of whether the criterion algebra composes, and that question can be settled in a few hundred lines.


### part 2

# (a) Criterion algebra, transport, reflection, and the composition law

Three things this file settles, one it corrects.

**Settled.** (i) *Losslessness decomposes* into exactly two one-directional contracts. (ii) *Composition is licensed only by a bidirectional refinement of the middle criterion* — one direction for transport, the **opposite** direction for reflection, so a lossless composite needs `β ≤ β'` **and** `β' ≤ β`. (iii) *Reflection is the antibody condition*: a reflecting map can only collapse points that were already same, which makes "no invented sameness" a theorem rather than a policy.

**Corrected.** My memo said "amplifying" was the dangerous direction and `Transports` was the fidelity property. That was one-sided. `Transports` failing and `Reflects` failing are **duals**, and they fail for *different* reasons with *different* certificates: invented sameness (false generalization) versus invented distinction (spurious novelty). A contract needs both. The four modes are `Lossless`, `Merges`, `Splits`, `Opaque`, and the last one requires **asymmetric** sameness — which is why asymmetry, not symmetry, is the case you have to test.

**A boundary that matters for receipts:** certificates refute, but their absence only gives `¬¬`. Confirmation requires decidable sameness. That is in the file as theorems, not as a comment.

---

## The file

```lean
/-
  Criterion algebra, transport, reflection, and the composition law.

  Minimal interface: a criterion relation `le` with NO assumed reflexivity, transitivity or
  antisymmetry, a criterion-indexed sameness `S`, a monotonicity law, and reflexivity of sameness.
  Nothing else.  `le` earns its keep only through `mono`.
-/
import Init

namespace Criterion

structure SameStruct where
  X : Type
  A : Type
  le : A → A → Prop
  S : A → X → X → Prop
  mono : ∀ {α β : A}, le α β → ∀ {x y : X}, S α x y → S β x y
  same : ∀ (α : A) (x : X), S α x x

/-! ## The two one-directional contracts and their conjunction -/

def Transports (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A) : Prop :=
  ∀ a b, Xs.S α a b → Ys.S β (f a) (f b)

def Reflects (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A) : Prop :=
  ∀ a b, Ys.S β (f a) (f b) → Xs.S α a b

def Lossless (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A) : Prop :=
  ∀ a b, Xs.S α a b ↔ Ys.S β (f a) (f b)

/-- Invented sameness: false generalization. -/
def Merges (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A) : Prop :=
  ∃ a b, Ys.S β (f a) (f b) ∧ ¬ Xs.S α a b

/-- Invented distinction: spurious novelty. -/
def Splits (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A) : Prop :=
  ∃ a b, Xs.S α a b ∧ ¬ Ys.S β (f a) (f b)

/-- **Decomposition.**  Losslessness is exactly the conjunction of the two contracts. -/
theorem lossless_iff (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A) :
    Lossless Xs Ys f α β ↔ Transports Xs Ys f α β ∧ Reflects Xs Ys f α β :=
  ⟨fun h => ⟨fun a b hab => (h a b).mp hab, fun a b hba => (h a b).mpr hba⟩,
   fun ⟨h1, h2⟩ a b => ⟨fun hab => h1 a b hab, fun hba => h2 a b hba⟩⟩

/-! ## Certificates refute -/

theorem merges_breaks_reflection (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (h : Merges Xs Ys f α β) : ¬ Reflects Xs Ys f α β :=
  fun hr => match h with | ⟨a, b, hb, ha⟩ => ha (hr a b hb)

theorem splits_break_transport (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (h : Splits Xs Ys f α β) : ¬ Transports Xs Ys f α β :=
  fun ht => match h with | ⟨a, b, ha, hb⟩ => hb (ht a b ha)

theorem reflection_prevents_merging (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (hr : Reflects Xs Ys f α β) : ¬ Merges Xs Ys f α β :=
  fun h => merges_breaks_reflection Xs Ys f α β h hr

theorem transport_prevents_splitting (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (ht : Transports Xs Ys f α β) : ¬ Splits Xs Ys f α β :=
  fun h => splits_break_transport Xs Ys f α β h ht

/-! ## Reflection is the antibody condition -/

/-- A reflecting transformation can only collapse points that were already `α`-same. -/
theorem reflects_forces_same (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (hr : Reflects Xs Ys f α β) {a b : Xs.X} (e : f a = f b) : Xs.S α a b :=
  hr a b (e ▸ Ys.same β (f a))

/-- So a merge certificate is exactly what a reflecting map cannot have. -/
theorem no_merge_of_reflects (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (hr : Reflects Xs Ys f α β) : ¬ Merges Xs Ys f α β :=
  reflection_prevents_merging Xs Ys f α β hr

/-! ## Composition: the decisive law -/

/-- Transport composes with `β ≤ β'`. -/
theorem comp_transports (Xs Ys Zs : SameStruct) (f : Xs.X → Ys.X) (g : Ys.X → Zs.X)
    (α : Xs.A) (β β' : Ys.A) (γ : Zs.A)
    (h1 : Transports Xs Ys f α β) (h2 : Transports Ys Zs g β' γ)
    (ref : Ys.le β β') : Transports Xs Zs (fun x => g (f x)) α γ :=
  fun a b hab => h2 (f a) (f b) (Ys.mono ref (h1 a b hab))

/-- Reflection composes with the **opposite** refinement `β' ≤ β`. -/
theorem comp_reflects (Xs Ys Zs : SameStruct) (f : Xs.X → Ys.X) (g : Ys.X → Zs.X)
    (α : Xs.A) (β β' : Ys.A) (γ : Zs.A)
    (h1 : Reflects Xs Ys f α β) (h2 : Reflects Ys Zs g β' γ)
    (ref : Ys.le β' β) : Reflects Xs Zs (fun x => g (f x)) α γ :=
  fun a b hab => h1 a b (Ys.mono ref (h2 (f a) (f b) hab))

/-- **Losslessness composes only along a two-way refinement of the middle criterion.** -/
theorem comp_lossless (Xs Ys Zs : SameStruct) (f : Xs.X → Ys.X) (g : Ys.X → Zs.X)
    (α : Xs.A) (β β' : Ys.A) (γ : Zs.A)
    (h1 : Lossless Xs Ys f α β) (h2 : Lossless Ys Zs g β' γ)
    (le1 : Ys.le β β') (le2 : Ys.le β' β) :
    Lossless Xs Zs (fun x => g (f x)) α γ :=
  (lossless_iff Xs Zs (fun x => g (f x)) α γ).mpr
    ⟨comp_transports Xs Ys Zs f g α β β' γ
        ((lossless_iff Xs Ys f α β).mp h1).1
        ((lossless_iff Ys Zs g β' γ).mp h2).1 le1,
     comp_reflects Xs Ys Zs f g α β β' γ
        ((lossless_iff Xs Ys f α β).mp h1).2
        ((lossless_iff Ys Zs g β' γ).mp h2).2 le2⟩

/-! ## Models -/

/-- Threshold sameness: identity, or everything at criterion `true`. -/
def Sthr (α : Bool) (a b : Bool) : Prop := a = b ∨ α = true

def Cthr : SameStruct where
  X := Bool
  A := Bool
  le := fun a b => a = b
  S := Sthr
  mono := fun h hs => match hs with
    | Or.inl e => Or.inl e
    | Or.inr ht => Or.inr (h.symm.trans ht)
  same := fun _ _ => Or.inl rfl

/-- Strict identity at every criterion. -/
def Sid (_ : Bool) (a b : Bool) : Prop := a = b

def Cid : SameStruct where
  X := Bool
  A := Bool
  le := fun a b => a = b
  S := Sid
  mono := fun _ hs => hs
  same := fun _ _ => rfl

/-- A one-way refinement: `false ≤ true`, not conversely. -/
def leChain (a b : Bool) : Prop := a = false ∨ b = true

def Cchain : SameStruct where
  X := Bool
  A := Bool
  le := leChain
  S := Sthr
  mono := fun (h : leChain a b) (hs : Sthr a x y) =>
    match a, b with
    | true, true => Or.inr rfl
    | true, false => match h with | Or.inl e => nomatch e | Or.inr e => nomatch e
    | false, true => Or.inr rfl
    | false, false => hs
  same := fun _ _ => Or.inl rfl

/-- Asymmetric sameness: `true → false` is same, `false → true` is not. -/
def Sasym (_ : Bool) (a b : Bool) : Prop := a = b ∨ (a = true ∧ b = false)

def Casym : SameStruct where
  X := Bool
  A := Bool
  le := fun a b => a = b
  S := Sasym
  mono := fun _ hs => hs
  same := fun _ _ => Or.inl rfl

/-- The reverse orientation. -/
def SasymR (_ : Bool) (a b : Bool) : Prop := a = b ∨ (a = false ∧ b = true)

def CasymR : SameStruct where
  X := Bool
  A := Bool
  le := fun a b => a = b
  S := SasymR
  mono := fun _ hs => hs
  same := fun _ _ => Or.inl rfl

/-! ## All four modes are inhabited -/

theorem lossless_id : Lossless Cid Cid id false false :=
  fun _ _ => ⟨fun h => h, fun h => h⟩

theorem merge_example : Merges Cid Cthr (fun _ => true) false true :=
  ⟨true, false, Or.inr rfl, fun h => nomatch h⟩

theorem split_example : Splits Cthr Cid id true false :=
  ⟨true, false, Or.inr rfl, fun h => nomatch h⟩

/-- Both directions fail, and it takes asymmetry to do it. -/
theorem opaque_example :
    ¬ Transports Casym CasymR id true true ∧ ¬ Reflects Casym CasymR id true true :=
  ⟨fun h => match h true false (Or.inr ⟨rfl, rfl⟩) with
     | Or.inl e => nomatch e
     | Or.inr h' => nomatch h'.1,
   fun h => match h false true (Or.inr ⟨rfl, rfl⟩) with
     | Or.inl e => nomatch e
     | Or.inr h' => nomatch h'.1⟩

/-! ## The counterexamples -/

/-- Transport does not compose without refinement, even with both hypotheses true. -/
theorem transport_comp_needs_refinement :
    Transports Cthr Cthr id true true ∧
    Transports Cthr Cid id false false ∧
    ¬ Transports Cthr Cid (fun x => id (id x)) true false ∧
    ¬ Cthr.le true false :=
  ⟨fun _ _ h => h,
   fun _ _ h => match h with | Or.inl e => e | Or.inr e => nomatch e,
   fun h => nomatch (h true false (Or.inr rfl)),
   fun h => nomatch h⟩

/-- **The decisive one.**  Two lossless steps, a one-way refinement, and the composite is lossy. -/
theorem lossless_comp_needs_both :
    Lossless Cchain Cchain id false false ∧
    Lossless Cchain Cchain id true true ∧
    Cchain.le false true ∧
    ¬ Cchain.le true false ∧
    ¬ Lossless Cchain Cchain (fun x => id (id x)) false true :=
  ⟨fun _ _ => ⟨fun h => h, fun h => h⟩,
   fun _ _ => ⟨fun h => h, fun h => h⟩,
   Or.inl rfl,
   fun h => match h with | Or.inl e => nomatch e | Or.inr e => nomatch e,
   fun h => nomatch ((h true false).mpr (Or.inr rfl))⟩

/-! ## Certificates refute; confirmations need decidability -/

/-- Absence of a merge certificate gives only double negation. -/
theorem no_merge_gives_double_neg (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (h : ¬ Merges Xs Ys f α β) (a b : Xs.X) (hb : Ys.S β (f a) (f b)) :
    ¬ ¬ Xs.S α a b :=
  fun hna => h ⟨a, b, hb, hna⟩

/-- Absence of a split certificate gives only double negation. -/
theorem no_split_gives_double_neg (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (h : ¬ Splits Xs Ys f α β) (a b : Xs.X) (ha : Xs.S α a b) :
    ¬ ¬ Ys.S β (f a) (f b) :=
  fun hnb => h ⟨a, b, ha, hnb⟩

/-- **With decidable sameness, a merge-free checker certifies the forward contract.** -/
theorem stable_of_decidable (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (h : ¬ Merges Xs Ys f α β) (a b : Xs.X) (d : Decidable (Xs.S α a b))
    (hb : Ys.S β (f a) (f b)) : Xs.S α a b :=
  match d with
  | isTrue h' => h'
  | isFalse h' => absurd h' (no_merge_gives_double_neg Xs Ys f α β h a b hb)

/-- The dual: with decidable sameness, a split-free checker certifies reflection. -/
theorem stable_of_decidable' (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (h : ¬ Splits Xs Ys f α β) (a b : Xs.X) (d : Decidable (Ys.S β (f a) (f b)))
    (ha : Xs.S α a b) : Ys.S β (f a) (f b) :=
  match d with
  | isTrue h' => h'
  | isFalse h' => absurd h' (no_split_gives_double_neg Xs Ys f α β h a b ha)

end Criterion
```

---

## What the theorems commit you to

**1. Contracts are pairs, and the pair has an order.** `Transports` and `Reflects` are not two views of one property; they are opposite variances. Their conjunction is losslessness (`lossless_iff`), and their composition requirements point in opposite directions (`comp_transports` vs `comp_reflects`). So a fidelity contract is a **two-sided** object and the criterion algebra must be able to say `β ≤ β'` *and* `β' ≤ β`. In a discrete criterion algebra that is equality, and `comp_lossless` degenerates to "compose only at identical middle criteria". **The criterion algebra is where all the slack lives** — exactly the risk I flagged.

**2. A lossless step chain can still be lossy.** `lossless_comp_needs_both`: `id` at `(false,false)` and `id` at `(true,true)`, both lossless, one-way refinement available, composite at `(false,true)` is **not** lossless. This is the associativity failure the operad layer would otherwise inherit silently. It should be the first hostile test case in any operad checker.

**3. Reflection is the antibody, and it is stronger than a policy.** `reflects_forces_same`: if `f` reflects and `f a = f b`, then `a` and `b` were already `α`-same. Merges are impossible for reflecting maps — not discouraged, impossible. Conversely a merge certificate `(a, b, S^β(fa,fb), ¬S^α(a,b))` is a *complete refutation datum*, finite and checkable. That is the receipt format.

**4. A checker that finds nothing has proved almost nothing — unless sameness is decidable.** `no_merge_gives_double_neg` is the honest ceiling of a search-based validator. `stable_of_decidable` is the upgrade that makes it a proof, and it needs `Decidable (S α a b)` — which for your finite criterion sets means the antibody predicate must be *computable*, not just true. This is the concrete reason the Rust/Lean linkage has to be built on decidable checkers (memo §4), not on prose predicates.

**5. Asymmetry is load-bearing.** `opaque_example` needs one-way sameness. If you assume `S` symmetric, you lose the ability to model one-directional refinement (a compiler that only preserves left-to-right sameness), and you will find that some failures become unrepresentable. Keep symmetry **out** of `SameStruct` and add it as an optional law only where it is genuinely intended.

---

## Verification

No compiler was available. `lake build` was **not** run; this is a static source inspection and is not a receipt. Audit list to run first:

```
#print axioms Criterion.lossless_iff
#print axioms Criterion.reflects_forces_same
#print axioms Criterion.comp_transports
#print axioms Criterion.comp_reflects
#print axioms Criterion.comp_lossless
#print axioms Criterion.transport_comp_needs_refinement
#print axioms Criterion.lossless_comp_needs_both
#print axioms Criterion.stable_of_decidable
```

**First suspects if it fails:**

1. `SameStruct.mono`'s implicit binders — the lambda `fun h hs => ...` skips `{α β}` and `{x y}`. If Lean rejects, write `fun {α β} h {x y} hs => ...` explicitly.
2. `Cchain.mono` — `match a, b with` where `a`, `b` are the *implicit* criterion variables; they must be bound explicitly in the lambda for the match to see them.
3. `e ▸ Ys.same β (f a)` in `reflects_forces_same` — motive inference from the expected type. If it mis-infers, replace with `Eq.mp (congrArg (fun z => Ys.S β (f a) z) e) (Ys.same β (f a))`.
4. `opaque_example` — the second conjunct's `h'.1` should be `h'.1 : false = true`; if the field order differs, swap to `h'.2`.
5. `stable_of_decidable` — matching on a `Decidable` instance passed as an explicit argument is fine, but if Lean complains about the instance being stuck, restructure as `Decidable.rec`.

**What this licenses for day 2:** the operad's composition rule is now *specified* — an arrow `(α) → (β)` composes with `(β') → (γ)` only under a declared refinement, and lossless composition needs it two-way. That is a checkable side condition on every composite edge, which is precisely the artifact the operad checker needs. Say the word and I will build the colored operad on top of exactly these two `comp_*` lemmas, with the middle-criterion refinement as the coloring discipline.

### part 3

# (b) Antibody + trace format, and (c) Governor

Two files, both importing the `Criterion` module from (a). Same caveat as before: no compiler here, so these are hand-audited sources, not receipts.

---

## (b) `Antibody.lean` — the checker, its completeness, and the certificate format

Three theorems make the checker usable rather than decorative:

- **`antibodyCheck_sound`** — a passing check implies `AntibodyOK` (the Bool is faithful).
- **`antibodyCheck_complete`** — `AntibodyOK` implies the check passes (no false alarms).
- **`antibodyCheck_false_certificate`** — a *failing* check produces a concrete witness pair. This is the theorem that makes the trace format total: **every rejection has a certificate**, so Rust never has to say "invalid" without saying *why*.

And the bridge back to (a): a failed antibody check plus a genuine protection gives `Merges`, which by `merges_breaks_reflection` refutes `Reflects`. That is the full chain *checker → certificate → theorem*.

```lean
/-
  Antibody: finite decidable refutation of invented sameness.
  Imports `Criterion` (file (a)).  No sorry, no axioms, no tactics.
-/
import Init
import Criterion

namespace Criterion

/-! ## A list membership of our own, so nothing depends on `List.Mem`'s shape -/

def MemX {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ MemX x ys

theorem memX_here {α : Type} (x : α) (xs : List α) : MemX x (x :: xs) := Or.inl rfl

/-! ## Boolean list conjunction -/

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allB p xs

/-- Every listed item passes. -/
theorem allB_sound {α : Type} (p : α → Bool) :
    ∀ (l : List α), allB p l = true → ∀ x, MemX x l → p x = true
  | [], _, x, hx => nomatch hx
  | y :: ys, h, x, hx =>
      match e : p y with
      | true =>
          match hx with
          | Or.inl hxy => hxy ▸ e
          | Or.inr hmem =>
              have h' : allB p ys = true := e ▸ h
              allB_sound p ys h' x hmem
      | false => nomatch (e ▸ h)

/-- If every listed item passes, the conjunction passes. -/
theorem allB_true {α : Type} (p : α → Bool) :
    ∀ (l : List α), (∀ x, MemX x l → p x = true) → allB p l = true
  | [], _ => rfl
  | x :: xs, h =>
      have h1 : p x = true := h x (Or.inl rfl)
      have h2 : allB p xs = true := allB_true p xs (fun y hy => h y (Or.inr hy))
      h1 ▸ h2

/-- A failing conjunction yields a failing item. -/
theorem allB_false {α : Type} (p : α → Bool) :
    ∀ (l : List α), allB p l = false → ∃ x, MemX x l ∧ p x = false
  | [], h => nomatch h
  | x :: xs, h =>
      match e : p x with
      | true =>
          have h' : allB p xs = false := e ▸ h
          match allB_false p xs h' with
          | ⟨y, hy, hp⟩ => ⟨y, Or.inr hy, hp⟩
      | false => ⟨x, Or.inl rfl, e⟩

/-! ## Reading a decision as a Boolean -/

def isTrueB {p : Prop} : Decidable p → Bool
  | isTrue _ => true
  | isFalse _ => false

def isFalseB {p : Prop} : Decidable p → Bool
  | isTrue _ => false
  | isFalse _ => true

theorem isTrueB_sound {p : Prop} (d : Decidable p) : isTrueB d = true → p :=
  match d with
  | isTrue h => fun _ => h
  | isFalse h => fun e => nomatch e

theorem isFalseB_sound {p : Prop} (d : Decidable p) : isFalseB d = true → ¬ p :=
  match d with
  | isTrue h => fun e => nomatch e
  | isFalse h => fun _ => h

theorem isFalseB_complete {p : Prop} (d : Decidable p) (h : ¬ p) : isFalseB d = true :=
  match d with
  | isTrue h' => absurd h' h
  | isFalse _ => rfl

theorem isFalseB_false {p : Prop} (d : Decidable p) : isFalseB d = false → p :=
  match d with
  | isTrue h => fun _ => h
  | isFalse h => fun e => nomatch e

/-! ## Antibody -/

/-- The supplied protected distinctions are genuine α-distinctions. -/
def Protected (Xs : SameStruct) (α : Xs.A) (P : List (Xs.X × Xs.X)) : Prop :=
  ∀ p, MemX p P → ¬ Xs.S α p.1 p.2

/-- No protected pair becomes β-same in the image. -/
def AntibodyOK (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (β : Ys.A)
    (P : List (Xs.X × Xs.X)) : Prop :=
  ∀ p, MemX p P → ¬ Ys.S β (f p.1) (f p.2)

def antibodyCheck (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (β : Ys.A)
    (decY : ∀ (β : Ys.A) (y y' : Ys.X), Decidable (Ys.S β y y'))
    (P : List (Xs.X × Xs.X)) : Bool :=
  allB (fun p => isFalseB (decY β (f p.1) (f p.2))) P

/-- **Soundness.**  A passing checker certifies `AntibodyOK`. -/
theorem antibodyCheck_sound (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (β : Ys.A)
    (decY : ∀ (β : Ys.A) (y y' : Ys.X), Decidable (Ys.S β y y'))
    (P : List (Xs.X × Xs.X)) (h : antibodyCheck Xs Ys f β decY P = true) :
    AntibodyOK Xs Ys f β P :=
  fun p hp =>
    isFalseB_sound (decY β (f p.1) (f p.2))
      (allB_sound (fun q => isFalseB (decY β (f q.1) (f q.2))) P h p hp)

/-- **Completeness.**  No false alarms. -/
theorem antibodyCheck_complete (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (β : Ys.A)
    (decY : ∀ (β : Ys.A) (y y' : Ys.X), Decidable (Ys.S β y y'))
    (P : List (Xs.X × Xs.X)) (h : AntibodyOK Xs Ys f β P) :
    antibodyCheck Xs Ys f β decY P = true :=
  allB_true (fun q => isFalseB (decY β (f q.1) (f q.2))) P
    (fun q hq => isFalseB_complete (decY β (f q.1) (f q.2)) (h q hq))

/-- **Every rejection has a certificate.** -/
theorem antibodyCheck_false_certificate (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (β : Ys.A)
    (decY : ∀ (β : Ys.A) (y y' : Ys.X), Decidable (Ys.S β y y'))
    (P : List (Xs.X × Xs.X)) (h : antibodyCheck Xs Ys f β decY P = false) :
    ∃ p, MemX p P ∧ Ys.S β (f p.1) (f p.2) :=
  match allB_false (fun q => isFalseB (decY β (f q.1) (f q.2))) P h with
  | ⟨q, hq, hf⟩ => ⟨q, hq, isFalseB_false (decY β (f q.1) (f q.2)) hf⟩

/-- **Checker failure refutes reflection**, through (a)'s `Merges`. -/
theorem antibody_failure_is_merge (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (decY : ∀ (β : Ys.A) (y y' : Ys.X), Decidable (Ys.S β y y'))
    (P : List (Xs.X × Xs.X)) (prot : Protected Xs α P)
    (h : antibodyCheck Xs Ys f β decY P = false) :
    Merges Xs Ys f α β :=
  match antibodyCheck_false_certificate Xs Ys f β decY P h with
  | ⟨q, hq, hS⟩ => ⟨q.1, q.2, hS, prot q hq⟩

/-- Conversely, a reflecting map always passes.  Passing is necessary, not sufficient. -/
theorem reflects_implies_antibody (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (α : Xs.A) (β : Ys.A)
    (P : List (Xs.X × Xs.X)) (hr : Reflects Xs Ys f α β) (prot : Protected Xs α P) :
    AntibodyOK Xs Ys f β P :=
  fun p hp hS => prot p hp (hr p.1 p.2 hS)

/-! ## Receipt verification: a claimed certificate is checkable on its own -/

structure Cert (Xs : SameStruct) where
  left : Xs.X
  right : Xs.X

/-- Verify a *claimed* merge witness without re-running the whole check. -/
def certCheck (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (β : Ys.A)
    (decY : ∀ (β : Ys.A) (y y' : Ys.X), Decidable (Ys.S β y y'))
    (c : Cert Xs) : Bool :=
  isTrueB (decY β (f c.left) (f c.right))

theorem certCheck_sound (Xs Ys : SameStruct) (f : Xs.X → Ys.X) (β : Ys.A)
    (decY : ∀ (β : Ys.A) (y y' : Ys.X), Decidable (Ys.S β y y'))
    (c : Cert Xs) (h : certCheck Xs Ys f β decY c = true) :
    Ys.S β (f c.left) (f c.right) :=
  isTrueB_sound (decY β (f c.left) (f c.right)) h

end Criterion
```

### The Rust trace format this implies

The theorems dictate the shape. **A verdict is not checkable; a certificate is.** So every rejection trace must carry the pair, and every acceptance trace must carry the protection list it was tested against.

```json
{
  "kind": "antibody",
  "contract": "Criterion.antibodyCheck_sound",
  "stage": "rewrite:prompt-v3",
  "criteria": {"alpha": "supplied", "beta": "coarse"},
  "protected": [["a","b"], ["c","d"]],
  "protected_witnesses": [
    {"pair": ["a","b"], "Salpha": false, "evidence": "..."}
  ],
  "verdict": "reject",
  "certificate": {"left": "c", "right": "d", "Sbeta": true},
  "certificate_contract": "Criterion.certCheck_sound"
}
```

Four invariants the format must enforce, each named after a theorem:

| Field | Invariant | Theorem |
|---|---|---|
| `protected` | non-empty and each pair genuinely α-distinct | caller-supplied; unchecked pairs make the antibody vacuous |
| `verdict: "pass"` | `antibodyCheck = true` on these inputs | `antibodyCheck_sound` |
| `verdict: "reject"` | a certificate **must** be present | `antibodyCheck_false_certificate` |
| `certificate` | independently checkable, no access to the transformation's code | `certCheck_sound` |

The last row is the important architectural point: **the certificate's validity does not depend on trusting the transformer.** Any party holding the criteria and the pair can re-run `certCheck`. That is what makes the receipt auditable rather than testimonial.

Two things Rust must **not** do: emit `verdict` without `certificate` on rejection (impossible by the third theorem, so it is a bug if it happens), and emit `verdict: "pass"` while silently dropping protected pairs (that is not caught by the checker — it is caught only by comparing the `protected` list against the demand that generated it).

---

## (c) `Governor.lean` — multiplicative slack and nonattainment

Slack is `Nat` and composes **additively** (slack budgets add). Amplification of *error* is the multiplicative dual, and I represent it dyadically as `(num, logDen)`, i.e. `num · 2^{-logDen}`. Composition multiplies numerators and adds exponents.

The three results:

- **`no_recovery`** — a lossy step composed with anything is still lossy. Slack never resets.
- **`budget_exceeded`** — a chain of unit slacks exceeds any budget (amplification diverges).
- **`never_attains`** — the dyadic witness: numerator stays `1`, exponent grows, so the tolerance is never exactly `1` after any positive number of halvings; and `approaches` shows the exponent reaches any bound. **Arbitrarily close, exactly unreachable.**

```lean
/-
  Governor: additive slack, divergent amplification, dyadic nonattainment.
-/
import Init

namespace Governor

/-! ## Slack: additive, monotone, never reset -/

theorem le_add_self : ∀ a b : Nat, a ≤ a + b
  | a, 0 => Nat.le_refl a
  | a, b + 1 => Nat.le_trans (le_add_self a b) (Nat.le_succ (a + b))

/-- **A lossy step composed with anything stays lossy.** -/
theorem no_recovery {a : Nat} (h : 0 < a) : ∀ b : Nat, 0 < a + b
  | 0 => h
  | b + 1 => Nat.zero_lt_succ (a + b)

theorem slack_assoc (a b c : Nat) : a + b + c = a + (b + c) := Nat.add_assoc a b c

/-- Total slack of `n` uniform steps. -/
def compN (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => compN s n + s

theorem compN_unit : ∀ n : Nat, compN 1 n = n
  | 0 => rfl
  | n + 1 => congrArg (fun z => z + 1) (compN_unit n)

/-- **Amplification diverges**: unit slack exceeds every budget after finitely many steps. -/
theorem budget_exceeded (B : Nat) : ∃ n : Nat, B < compN 1 n :=
  ⟨B + 1, (Eq.symm (compN_unit (B + 1))) ▸ Nat.lt_succ_self B⟩

/-- **Nonattainment for slack**: finitely many lossy steps are never lossless. -/
theorem compN_pos {s : Nat} (hs : 0 < s) : ∀ n : Nat, 0 < n → 0 < compN s n
  | 0, h => nomatch h
  | n + 1, _ => no_recovery hs (compN s n)

/-- The governor's operational form: exactness is unbuyable. -/
theorem governor_rejects (s n : Nat) (hs : 0 < s) (hn : 0 < n) : compN s n ≠ 0 :=
  fun h => Nat.lt_irrefl 0 (Eq.mp (congrArg (fun z => 0 < z) (Eq.symm h)) (compN_pos hs n hn))

/-! ## The dyadic witness: `num · 2^{-logDen}` -/

structure Dyadic where
  num : Nat
  logDen : Nat

def Dyadic.mul (a b : Dyadic) : Dyadic := ⟨a.num * b.num, a.logDen + b.logDen⟩

def half : Dyadic := ⟨1, 1⟩

def halveN : Nat → Dyadic
  | 0 => ⟨1, 0⟩
  | n + 1 => Dyadic.mul (halveN n) half

/-- The numerator never changes: the tolerance never becomes zero. -/
theorem halveN_num : ∀ n : Nat, (halveN n).num = 1
  | 0 => rfl
  | n + 1 => congrArg (fun z => z * 1) (halveN_num n)

/-- The denominator grows without bound: the tolerance becomes arbitrarily small. -/
theorem halveN_log : ∀ n : Nat, (halveN n).logDen = n
  | 0 => rfl
  | n + 1 => congrArg (fun z => z + 1) (halveN_log n)

/-- **Arbitrarily small.** -/
theorem approaches (k : Nat) : ∃ n : Nat, k ≤ (halveN n).logDen :=
  ⟨k, Nat.le_refl k⟩

/-- **Never exact.**  After any positive number of halvings the tolerance is not `1`. -/
theorem never_attains (n : Nat) : halveN (n + 1) ≠ (⟨1, 0⟩ : Dyadic) :=
  fun h =>
    Nat.succ_ne_zero n
      (Eq.trans (Eq.symm (halveN_log (n + 1))) (congrArg Dyadic.logDen h))

end Governor
```

**What these say together.** `no_recovery` and `compN_pos`: slack never resets, so a chain of lossy steps is lossy at every finite length. `budget_exceeded`: with unit slack the total exceeds any budget — amplification is unbounded, so no fixed budget governs an unbounded chain. `never_attains` + `approaches`: the dyadic tolerance can be pushed below any bound, but its numerator is permanently `1`, so it never equals `1` — **the governor can always improve and never finish.** That is the operational meaning of "approximation without attainment", and it is why the governor is a *budget enforcer* rather than an optimizer.

The pairing with (b) is exact: the antibody decides *whether* a step may be taken; the governor decides *how many* steps a budget affords. Neither can certify a limit.

---

## Verification notes

No compiler. Both files are hand-audited. Audit order:

```
#print axioms Criterion.allB_sound
#print axioms Criterion.antibodyCheck_sound
#print axioms Criterion.antibodyCheck_complete
#print axioms Criterion.antibodyCheck_false_certificate
#print axioms Criterion.antibody_failure_is_merge
#print axioms Criterion.certCheck_sound
#print axioms Governor.no_recovery
#print axioms Governor.budget_exceeded
#print axioms Governor.compN_pos
#print axioms Governor.never_attains
```

**First suspects if either fails:**

1. `allB_sound` / `allB_true` — the `e ▸ h` rewrites depend on `Bool.and` reducing on a *literal* first argument; the equation binder `e : p y = ...` is what makes it work. If it fails, replace with `match p y with` and no equation, threading the two branches separately.
2. `Nat.succ_ne_zero`, `Nat.lt_irrefl`, `Nat.le_succ`, `Nat.le_trans`, `Nat.add_assoc`, `Nat.lt_succ_self` — these are the only core `Nat` lemmas used. All are standard; `Nat.lt_irrefl` and `Nat.le_succ` are the two I would check first.
3. `compN_unit`'s `congrArg (fun z => z + 1)` — relies on `compN 1 (n+1)` reducing to `compN 1 n + 1` definitionally.
4. `governor_rejects` — `Eq.mp` over `congrArg`; if it mis-elaborates, rewrite as `fun h => absurd (compN_pos hs n hn) (h ▸ ...)`.
5. `Cert` is parameterized by `Xs` only; if you want `Cert` to also fix `β` and `f`, that is a design choice, not a bug — the current shape keeps `certCheck` independent of how the certificate was produced.

**What this closes and what it leaves open.** (b) gives you the decision procedure and the trace contract; (c) gives you the budget arithmetic and the impossibility of exactness. What neither gives you is the **operad composition side condition** — the middle-criterion refinement from (a) — wired into the checker. That is the natural day-3 artifact: an operad whose every composite edge carries a `le β β' ∧ le β' β` obligation, checked by the same `allB` machinery, so that composing two passing arrows cannot silently produce a failing one.