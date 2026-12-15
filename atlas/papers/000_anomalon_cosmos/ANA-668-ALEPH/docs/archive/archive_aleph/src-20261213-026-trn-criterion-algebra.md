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
