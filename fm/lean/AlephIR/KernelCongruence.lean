/-!
# AlephIR.KernelCongruence — kernel-intersection semantics for a demand family

AuthorityEffect: None.

Formalizes the corrected content of research nuggets RN-004/RN-005 and the
finite witnesses behind RN-006, RN-008 and the RN-010 countermodel, as
integrated into `atlas/ANA-000-ONE-ALEPH` (claim rows RN-004a/RN-004b/
RN-004c, RN-005, RN-006, RN-008, RN-010, RN-010-C).

Terms, stated once and used throughout:

* a *context* is a function `C : α → α` (a compositional context when it is
  built from the admitted operations, see `CtxOf`);
* a *demand family* is an indexed family `d : ∀ i, α → β i` with a fixed
  context set `𝒞`;
* `ThetaFam d 𝒞 a b` says every demand, after every context, agrees on
  `a` and `b`: `∀ i C, 𝒞 C → d i (C a) = d i (C b)`.

What is proved here is the elementary kernel-intersection theory of that
definition, the largest-congruence characterization under the explicit
word-context hypothesis, and the collapse of the relation to equality when
the context class is literally all functions.  Nothing here is a theorem
about a particular corpus, compiler, or compression scorer.
-/

namespace AlephIR.KernelCongruence

universe u v w x

section Theta

variable {α : Type u} {ι : Type v} {β : ι → Type w}

/-- The kernel relation of one function: pairs it does not separate. -/
def KerRel {γ : Type x} (f : α → γ) : α → α → Prop :=
  fun a b => f a = f b

/-- `Θ_D` for an indexed demand family and a fixed context set:
the intersection, over all demands `d i` and all contexts `𝒞 C`,
of the kernels of `d i ∘ C`. -/
def ThetaFam (d : ∀ i, α → β i) (𝒞 : (α → α) → Prop) : α → α → Prop :=
  fun a b => ∀ i C, 𝒞 C → d i (C a) = d i (C b)

/-- An intersection of equivalence relations is an equivalence relation.
No hypothesis on the demand family or the context set is needed. -/
theorem thetaFam_equivalence (d : ∀ i, α → β i) (𝒞 : (α → α) → Prop) :
    Equivalence (ThetaFam d 𝒞) where
  refl := fun _a _i _C _ => rfl
  symm := fun h i C hC => (h i C hC).symm
  trans := fun h₁ h₂ i C hC => (h₁ i C hC).trans (h₂ i C hC)

/-- More demands can only shrink `Θ`: if every demand of the second family
is a demand of the first (via a reindexing `σ`), then `Θ` of the first
refines `Θ` of the second. -/
theorem thetaFam_antitone {ι' : Type x} {σ : ι' → ι}
    (d : ∀ i, α → β i) (d' : ∀ j, α → β (σ j)) (𝒞 : (α → α) → Prop)
    (hsub : ∀ j, d' j = d (σ j)) {a b : α} :
    ThetaFam d 𝒞 a b → ThetaFam d' 𝒞 a b := by
  intro h j C hC
  rw [hsub j]
  exact h (σ j) C hC

/-- More contexts can only shrink `Θ`. -/
theorem thetaFam_context_antitone (d : ∀ i, α → β i) {𝒞 𝒞' : (α → α) → Prop}
    (hsub : ∀ C, 𝒞 C → 𝒞' C) {a b : α} :
    ThetaFam d 𝒞' a b → ThetaFam d 𝒞 a b :=
  fun h i C hC => h i C (hsub C hC)

/-- The union law (RN-005), for fixed contexts, for two demand families
over a common codomain.  The combined family over the sum index is the
union of the two families, and its `Θ` is the meet of the two relations.
This is a pure index-set identity — intersection over a disjoint union is
the intersection of the intersections — and it is elementary, not deep.
Its corollary, that the quotient by `Θ_{D₁ ∪ D₂}` refines both quotients,
is `thetaFam_antitone` applied to the two injections.  (For families with
different codomains, `Θ` is formed per demand and then intersected as
relations; the same identity applied to those relations is the prose
form of the law — the formalized content is the common-codomain core
below.) -/
theorem thetaFam_union {ι₁ ι₂ : Type x} {β₀ : Type w}
    (d₁ : ι₁ → α → β₀) (d₂ : ι₂ → α → β₀) (𝒞 : (α → α) → Prop) (a b : α) :
    ThetaFam (fun i => Sum.elim d₁ d₂ i) 𝒞 a b ↔
      ThetaFam d₁ 𝒞 a b ∧ ThetaFam d₂ 𝒞 a b := by
  constructor
  · intro h
    constructor
    · intro i C hC
      exact h (Sum.inl i) C hC
    · intro i C hC
      exact h (Sum.inr i) C hC
  · rintro ⟨h₁, h₂⟩ i C hC
    cases i with
    | inl i => exact h₁ i C hC
    | inr i => exact h₂ i C hC

/-- Contexts built from an operation set `G`: the identity context, closed
under pre-composition with admitted operations.  These are the word
contexts of `G`. -/
inductive CtxOf (G : (α → α) → Prop) : (α → α) → Prop
  | id : CtxOf G id
  | step {C : α → α} (op : α → α) (hop : G op) (hC : CtxOf G C) :
      CtxOf G (fun x => C (op x))

/-- Compatibility of a relation with every operation in `G`. -/
def Congr (R : α → α → Prop) (G : (α → α) → Prop) : Prop :=
  ∀ op, G op → ∀ a b, R a b → R (op a) (op b)

/-- `CtxOf` is closed under the pre-composition used in its step rule. -/
theorem ctxOf_closed {G : (α → α) → Prop} {C : α → α} (hC : CtxOf G C)
    {op : α → α} (hop : G op) : CtxOf G (fun x => C (op x)) :=
  CtxOf.step op hop hC

/-- Under the word-context hypothesis, `Θ` is a congruence for `G`:
if every context of `𝒞` composed with an admitted operation is again a
context of `𝒞`, then `Θ` is compatible with that operation. -/
theorem thetaFam_congr (d : ∀ i, α → β i) (𝒞 : (α → α) → Prop) (G : (α → α) → Prop)
    (hclosed : ∀ C, 𝒞 C → ∀ op, G op → 𝒞 (fun x => C (op x))) :
    Congr (ThetaFam d 𝒞) G := by
  intro op hop a b h i C hC
  exact h i (fun x => C (op x)) (hclosed C hC op hop)

/-- The largest-congruence direction.  Let `R` be an equivalence relation
compatible with `G` that preserves every demand (`R a b → d i a = d i b`).
If every context of `𝒞` is a word context of `G`, then `R` refines `Θ`:
induction on the word building the context.  Together with
`thetaFam_congr` (for `𝒞` = the word contexts, which satisfy its closure
hypothesis by `ctxOf_closed`) and the identity context, this says `Θ` over
the word contexts is the largest `G`-congruence preserving the demands —
the corrected content of RN-004's "largest demand-preserving congruence".
The coarsest-stable-quotient statement for a single observation is owned
earlier by ANA-000 claim AIR-C02 / DA-01; this is its kernel-intersection
presentation for a demand family. -/
theorem thetaFam_largest (d : ∀ i, α → β i) (𝒞 : (α → α) → Prop) (G : (α → α) → Prop)
    (hctx : ∀ C, 𝒞 C → CtxOf G C)
    (R : α → α → Prop) (_hRefl : ∀ a, R a a) (hcongr : Congr R G)
    (hpres : ∀ i a b, R a b → d i a = d i b) {a b : α} (hR : R a b) :
    ThetaFam d 𝒞 a b := by
  intro i C hC
  have key : ∀ {C : α → α}, CtxOf G C → ∀ {a b : α}, R a b → d i (C a) = d i (C b) := by
    intro C hC
    induction hC with
    | id =>
      intro a b hab
      exact hpres i a b hab
    | step op hop _ ih =>
      intro a b hab
      exact ih (hcongr op hop a b hab)
  exact key (hctx C hC) hR

/-- With the identity context admitted, `Θ` preserves each demand
outright: `Θ a b → d i a = d i b`. -/
theorem thetaFam_preserves (d : ∀ i, α → β i) (𝒞 : (α → α) → Prop)
    (hid : 𝒞 id) {a b : α} (h : ThetaFam d 𝒞 a b) (i : ι) :
    d i a = d i b :=
  h i id hid

/-- The literal all-functions reading of RN-004 collapses.  If the context
class is *every* function `α → α` and some demand separates two points,
then `Θ` is equality: the "coarsest adequate representation" under that
reading is the carrier itself, with no compression at all.  This is why
the context class must be fixed to compositional (word) contexts for the
largest-congruence claim to have content. -/
theorem thetaFam_univ_collapse [DecidableEq α] (d : ∀ i, α → β i)
    {x y : α} {i : ι} (hsep : d i x ≠ d i y) {a b : α} :
    ThetaFam d (fun _ => True) a b → a = b := by
  intro h
  match decEq a b with
  | isTrue hab => exact hab
  | isFalse hne =>
    let C : α → α := fun z => if z = a then x else y
    have hCa : C a = x := ite_eq_left rfl
    have hCb : C b = y := ite_eq_right (fun hba => hne hba.symm)
    have hcon := h i C trivial
    rw [hCa, hCb] at hcon
    exact absurd hcon hsep

end Theta

section KernelNonPreservation

/-- RN-006 witness reports on `Bool × Bool` into `Fin 4`.
`repF` records the first coordinate as `0`/`1`; `repG` records it as
`0`/`2`.  They have the same kernel, different ranges, and different
behaviour with respect to the additions (xor on `Bool × Bool`, addition
on `Fin 4`): `repG` is additive, `repF` is not. -/
def repF : Bool × Bool → Fin 4 := fun p => if p.1 then 1 else 0

/-- The second RN-006 witness report; see `repF`. -/
def repG : Bool × Bool → Fin 4 := fun p => if p.1 then 2 else 0

/-- Componentwise xor on `Bool × Bool`. -/
def addBB : Bool × Bool → Bool × Bool → Bool × Bool :=
  fun p q => (Bool.xor p.1 q.1, Bool.xor p.2 q.2)

/-- Same kernel: equal factorization behaviour of `repF` and `repG`. -/
theorem repF_repG_same_kernel :
    ∀ a b : Bool × Bool, repF a = repF b ↔ repG a = repG b := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> decide

/-- `1` is attained by `repF`. -/
theorem repF_attains_one : ∃ a, repF a = 1 := ⟨(true, false), rfl⟩

/-- `1` is never attained by `repG`: its only values are `0` and `2`. -/
theorem repG_never_one : ∀ a : Bool × Bool, repG a ≠ 1 := by
  intro ⟨x, y⟩
  cases x <;> cases y <;> decide

/-- Different images: the realized-value predicates of `repF` and `repG`
differ, at the value `1`. -/
theorem repF_repG_range_ne :
    (fun x => ∃ a, repF a = x) ≠ (fun x => ∃ a, repG a = x) := by
  intro h
  have h1 : (∃ a, repF a = (1 : Fin 4)) = (∃ a, repG a = (1 : Fin 4)) :=
    congrFun h 1
  obtain ⟨a, ha⟩ := h1 ▸ repF_attains_one
  exact repG_never_one a ha

/-- `repG` preserves the additions. -/
theorem repG_additive :
    ∀ a b : Bool × Bool, repG (addBB a b) = repG a + repG b := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> decide

/-- `repF` does not preserve the additions: at `a = b = (true, false)`,
the sum has first coordinate `false`, so `repF` of the sum is `0`, while
`repF a + repF b = 1 + 1 = 2`. -/
theorem repF_not_additive :
    ¬ ∀ a b : Bool × Bool, repF (addBB a b) = repF a + repF b := by
  intro h
  have hcon := h (true, false) (true, false)
  have h1 : repF (addBB (true, false) (true, false)) = (0 : Fin 4) := rfl
  have h2 : repF (true, false) + repF (true, false) = (2 : Fin 4) := by decide
  rw [h1, h2] at hcon
  exact absurd hcon (by decide)

end KernelNonPreservation

section JointVsComposable

/-- RN-008 joint demand on two `Bool` components: whether they agree. -/
def agree : Bool × Bool → Bool := fun p => p.1 == p.2

/-- The joint representation `agree` itself is adequate for the joint
demand (the decoder is the identity) — and it is not injective:
`(true, true)` and `(false, false)` receive the same joint code.  Its
range has exactly the two values of `Bool`, both attained, so the minimal
joint code has 2 classes on this carrier. -/
theorem agree_not_injective : ¬ Function.Injective agree := by
  intro hinj
  have h : agree (true, true) = agree (false, false) := rfl
  have hcon := hinj h
  exact absurd hcon (by decide)

/-- Both joint codes are attained. -/
theorem agree_attains : agree (true, true) = true ∧ agree (true, false) = false :=
  ⟨rfl, rfl⟩

/-- Independent composability forces injectivity.  If a per-component code
`e` and a decoder `dec` recover the joint demand from the two codes alone,
for every pair of partners, then `e` is injective: were `e a = e b` with
`a ≠ b`, the pairs `(a, a)` and `(b, a)` would receive the same code pair
but different demands.  Hence the composable code pair map is injective
on the four joint inputs, while the joint code above is not — minimal
joint representation (2 classes) differs from minimal independently
composable representation (4 distinguished joint inputs). -/
theorem composable_injective {γ : Type x} (e : Bool → γ) (dec : γ → γ → Bool)
    (hdec : ∀ a b, dec (e a) (e b) = (a == b)) : Function.Injective e := by
  intro a b hab
  have h1 : dec (e a) (e a) = true := by
    have h := hdec a a
    simpa using h
  have h2 : (b == a) = true := by
    have h := hdec b a
    rw [← hab, h1] at h
    exact h.symm
  cases a <;> cases b <;> revert h2 <;> decide

/-- The composable code-pair map is therefore injective on joint inputs. -/
theorem composable_pair_injective {γ : Type x} (e : Bool → γ) (dec : γ → γ → Bool)
    (hdec : ∀ a b, dec (e a) (e b) = (a == b)) :
    Function.Injective (fun p : Bool × Bool => (e p.1, e p.2)) := by
  have hinj := composable_injective e dec hdec
  intro p q h
  have h1 : e p.1 = e q.1 := congrArg Prod.fst h
  have h2 : e p.2 = e q.2 := congrArg Prod.snd h
  exact Prod.ext (hinj h1) (hinj h2)

/-- In particular no per-component code into `Unit` is composable for this
demand: the two components cannot be independently coded with one class. -/
theorem composable_no_unit :
    ¬ ∃ (e : Bool → Unit) (dec : Unit → Unit → Bool),
      ∀ a b, dec (e a) (e b) = (a == b) := by
  rintro ⟨e, dec, hdec⟩
  have hinj := composable_injective e dec hdec
  have hcon : (true : Bool) = false :=
    hinj (show e true = e false from Subsingleton.elim _ _)
  exact absurd hcon (by decide)

end JointVsComposable

section ReconstructiveLift

/-- A bijection between two carriers, stated without any imported
library: two functions inverse to each other.  "Isomorphic" in RN-010
is read as: related by such a bijection. -/
structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Symmetry of bijections. -/
def Bij.symm {α β : Type} (b : Bij α β) : Bij β α where
  toFun := b.invFun
  invFun := b.toFun
  left_inv := b.right_inv
  right_inv := b.left_inv

/-- Transitivity of bijections. -/
def Bij.trans {α β γ : Type} (b₁ : Bij α β) (b₂ : Bij β γ) : Bij α γ where
  toFun := fun a => b₂.toFun (b₁.toFun a)
  invFun := fun c => b₁.invFun (b₂.invFun c)
  left_inv := by
    intro a
    rw [b₂.left_inv, b₁.left_inv]
  right_inv := by
    intro c
    rw [b₁.right_inv, b₂.right_inv]

/-- There is no bijection between `Unit` and `Bool`: the inverse map
sends both `true` and `false` to the single element of `Unit`, and the
right-inverse law then identifies `true` with `false`. -/
theorem unit_not_bij_bool : ¬ Nonempty (Bij Unit Bool) := by
  rintro ⟨b⟩
  have h1 : b.invFun true = b.invFun false := by
    cases h1 : b.invFun true <;> cases h2 : b.invFun false <;> rfl
  have htrue : b.toFun (b.invFun true) = true := b.right_inv true
  rw [h1, b.right_inv] at htrue
  exact absurd htrue (by decide)

/-- The RN-010 countermodel scenario: two required refinements indexed by
`Bool`, with carriers `Bool` (index `false`) and `Unit` (index `true`),
and a single constant receipt.  Identical receipts — there is only one
receipt value — do not determine the refinement up to bijection, since
there is no bijection between the two refinements.  Formally: no receipt-indexed
lift can be *complete* for this scenario, where complete means every
required refinement is in bijection with the lift of its receipt.  Mere
existence of a lift (a choice of one type per receipt) is not refuted
and does not imply determination; that is the gap in RN-010 as stated. -/
def CounterRef : Bool → Type
  | false => Bool
  | true => Unit

/-- The constant receipt of the RN-010 countermodel. -/
def counterReceipt : Bool → Unit := fun _ => ()

/-- No complete reconstructive lift exists in the countermodel. -/
theorem no_complete_lift_in_countermodel :
    ¬ ∃ lift : Unit → Type, ∀ i, Nonempty (Bij (CounterRef i) (lift (counterReceipt i))) := by
  rintro ⟨lift, h⟩
  obtain ⟨e₁⟩ := h false
  obtain ⟨e₂⟩ := h true
  exact unit_not_bij_bool ⟨e₂.trans e₁.symm⟩

/-- The corrected conditional (RN-010-C).  *If* two required refinements
are both in bijection with one common target — in particular, with the
value of a receipt-complete lift at their common receipt — then they are
in bijection with each other.  This is transitivity of bijection; the
content of the corrected claim is that receipt-completeness is an extra
hypothesis, which the countermodel above shows can fail, not a
consequence of a lift merely existing. -/
theorem bij_of_common_target {ι : Type x} {Ref : ι → Type} {i j : ι} {T : Type}
    (h₁ : Nonempty (Bij (Ref i) T)) (h₂ : Nonempty (Bij (Ref j) T)) :
    Nonempty (Bij (Ref i) (Ref j)) := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  exact ⟨e₁.trans e₂.symm⟩

end ReconstructiveLift

end AlephIR.KernelCongruence

