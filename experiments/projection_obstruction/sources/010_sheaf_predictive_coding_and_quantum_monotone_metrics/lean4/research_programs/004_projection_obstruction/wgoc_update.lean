/-
  WGOC packet — Setting W3: the canonical witness update, and Setting W4:
  order independence.

  Packet: WGOC-20260730. Frozen statements:
  research/proof_packets/wgoc_witness_observer_convergence/001_frozen_formal_statements.md

  Contents (frozen labels):
    W3a  `witnessUpdate_equivalence`, `witnessUpdate_invariant`
    W3b  `witnessUpdate_sub`             — deflation, UNCONDITIONAL.
    W3c  `witnessUpdate_strict`          — a witness forces U_p(E) ⊊ E,
                                           with the dropped pair explicit.
    W4a  `core_iInter`, `core_inter`     — THE boxed first lemma:
                                           Core_C(⋂ R_i) = ⋂ Core_C(R_i).
    W4b  `witnessUpdate_normal_form_invariant`,
         `witnessUpdate_normal_form`     — U_p(E) = Core(E) ∩ Core(ker p).
    W4c  `witnessUpdate_comm`            — updates commute (arbitrary seed).
    W4d  `witnessUpdate_idem`            — updates are idempotent.
    W4e  `updateFold_mem_congr`          — discovery order (and multiplicity)
                                           is irrelevant.
    W4f  `updateFold_complete_eq_bI`     — a complete fold lands on B_I.
    W4g  `witnessUpdate_bI_fixed`        — B_I is fixed by every admitted
                                           probe.

  Why W4a is load-bearing: commutation and idempotence are NOT separately
  argued facts about an update procedure. They are corollaries of the single
  lattice-theoretic fact that the contextual-core operator preserves
  intersections, plus commutativity/idempotence of intersection itself. That
  is why the final observer cannot depend on discovery order.

  Estate anchor: `core` and its interior-operator laws are owned by
  PCC-20260730 Setting A (imported, not re-proved). Intersection-preservation
  (W4a) is proved here because PCC does not state it.

  AuthorityEffect: None. An update is a refinement of a declared equivalence;
  it licenses nothing and promotes nothing.
-/
import «004_wgoc_observer»

namespace WGOC

open PCC

universe u v w w' uI uJ

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-! ## W4a — the boxed lemma: the contextual core preserves intersections -/

/-- **W4a (family form).** `Core_C(⋂_j R_j) = ⋂_j Core_C(R_j)` pointwise, for
an ARBITRARY family of relations (no equivalence, no invariance, no finiteness
hypothesis). Both sides say "for every context and every index, the pair is
`R_j`-related after the shift"; the content is that the two universal
quantifiers commute. -/
theorem core_iInter {J : Type uJ} (M : MAction C X) (R : J → X → X → Prop) :
    RelEq (core M (iInterRel R)) (iInterRel (fun j => core M (R j))) :=
  fun _ _ => ⟨fun h j c => h c j, fun h c j => h j c⟩

/-- **W4a (binary form).** `Core_C(R ∩ S) = Core_C(R) ∩ Core_C(S)`. -/
theorem core_inter (M : MAction C X) (R S : X → X → Prop) :
    RelEq (core M (interRel R S)) (interRel (core M R) (core M S)) :=
  fun _ _ =>
    ⟨fun h => ⟨fun c => (h c).1, fun c => (h c).2⟩,
     fun h c => ⟨h.1 c, h.2 c⟩⟩

/-! ### Intersection bookkeeping used by W4c/W4d

Auxiliary. Every lemma in this block is elementary lattice bookkeeping with no
frozen label of its own; they exist to make the W4b/W4c/W4d rewrites readable.
-/

/-- Auxiliary. Transitivity of relation containment. Needed to chain the
descent steps of a fold; PCC's Setting A carries only `Sub.refl`. -/
theorem Sub.trans' {R S T : X → X → Prop} (h₁ : Sub R S) (h₂ : Sub S T) :
    Sub R T :=
  fun x y h => h₂ x y (h₁ x y h)

/-- Auxiliary. The total relation is an equivalence — a hypothesis the
Setting W5 bound needs of any seed, and one the fair-admission run of W5c
folds from. -/
theorem topRel_equivalence : Equivalence (topRel : X → X → Prop) :=
  ⟨fun _ => True.intro, fun _ => True.intro, fun _ _ => True.intro⟩

/-- Auxiliary. -/
theorem interRel_comm (R S : X → X → Prop) :
    RelEq (interRel R S) (interRel S R) :=
  fun _ _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Auxiliary. -/
theorem interRel_assoc (R S T : X → X → Prop) :
    RelEq (interRel (interRel R S) T) (interRel R (interRel S T)) :=
  fun _ _ =>
    ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- Auxiliary. -/
theorem interRel_idem_left (R S : X → X → Prop) :
    RelEq (interRel R (interRel R S)) (interRel R S) :=
  fun _ _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩

/-- Auxiliary. -/
theorem interRel_self (R : X → X → Prop) : RelEq (interRel R R) R :=
  fun _ _ => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- Auxiliary. Congruence of intersection under pointwise relation equality. -/
theorem interRel_congr {R R' S S' : X → X → Prop}
    (hR : RelEq R R') (hS : RelEq S S') :
    RelEq (interRel R S) (interRel R' S') :=
  fun x y =>
    ⟨fun h => ⟨(hR x y).mp h.1, (hS x y).mp h.2⟩,
     fun h => ⟨(hR x y).mpr h.1, (hS x y).mpr h.2⟩⟩

/-- Auxiliary. Congruence of the contextual core under pointwise relation equality. -/
theorem core_congr (M : MAction C X) {R R' : X → X → Prop} (h : RelEq R R') :
    RelEq (core M R) (core M R') :=
  fun _ _ =>
    ⟨fun hc c => (h _ _).mp (hc c), fun hc c => (h _ _).mpr (hc c)⟩

/-! ## W3 — the canonical witness update -/

/-- `U_p(E) := Core_C(E ∩ ker p)`: intersect the current equivalence with what
the newly admitted typed probe distinguishes, then close under every admitted
context. -/
def witnessUpdate {O' : Type w} (M : MAction C X) (p : X → O')
    (E : X → X → Prop) : X → X → Prop :=
  core M (interRel E (kerF p))

/-- **W3a.** The update of an equivalence is an equivalence. -/
theorem witnessUpdate_equivalence {O' : Type w} (M : MAction C X) (p : X → O')
    {E : X → X → Prop} (hE : Equivalence E) :
    Equivalence (witnessUpdate M p E) :=
  core_equivalence M
    ⟨fun _ => ⟨hE.refl _, rfl⟩,
     fun h => ⟨hE.symm h.1, h.2.symm⟩,
     fun h₁ h₂ => ⟨hE.trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩⟩

/-- **W3a.** Every update is `C`-invariant, for ANY seed. -/
theorem witnessUpdate_invariant {O' : Type w} (M : MAction C X) (p : X → O')
    (E : X → X → Prop) : Invariant M (witnessUpdate M p E) :=
  core_invariant M (interRel E (kerF p))

/-- **W3b (deflation).** `U_p(E) ⊆ E`, with NO hypothesis on `E` — the
identity context alone gives it (PCC A2). The frozen brief hypothesized an
invariant equivalence; that hypothesis is unnecessary. -/
theorem witnessUpdate_sub {O' : Type w} (M : MAction C X) (p : X → O')
    (E : X → X → Prop) : Sub (witnessUpdate M p E) E :=
  fun x y h => (core_sub M (interRel E (kerF p)) x y h).1

/-- The update also lands inside the probe's own contextual core. -/
theorem witnessUpdate_sub_core {O' : Type w} (M : MAction C X) (p : X → O')
    (E : X → X → Prop) : Sub (witnessUpdate M p E) (core M (kerF p)) :=
  fun _ _ h c => (h c).2

/-- **W3c (strict refinement).** If the current equivalence `E` relates `x`
and `y`, but some admitted context makes the newly admitted probe report
different outcomes, then the update is contained in `E` and DROPS that exact
pair: `U_p(E) ⊊ E`. The witness therefore forces genuine structural
refinement, not a relabeling. No invariance or equivalence hypothesis is
needed. -/
theorem witnessUpdate_strict {O' : Type w} (M : MAction C X) (p : X → O')
    (E : X → X → Prop) {x y : X} {c : C}
    (hE : E x y) (hne : p (M.act c x) ≠ p (M.act c y)) :
    Sub (witnessUpdate M p E) E ∧ E x y ∧ ¬ witnessUpdate M p E x y :=
  ⟨witnessUpdate_sub M p E, hE, fun h => hne (h c).2⟩

/-! ## W4 — normal form, commutation, idempotence, order independence -/

/-- **W4b (invariant seed).** For an invariant seed the update is just
`E ∩ Core_C(ker p)` — the seed needs no further closure. -/
theorem witnessUpdate_normal_form_invariant {O' : Type w} (M : MAction C X)
    (p : X → O') {E : X → X → Prop} (hE : Invariant M E) :
    RelEq (witnessUpdate M p E) (interRel E (core M (kerF p))) := by
  refine RelEq.trans' (core_inter M E (kerF p)) ?_
  exact interRel_congr ((core_fixed_iff M E).mpr hE) (fun _ _ => Iff.rfl)

/-- **W4b (general seed).** `U_p(E) = Core_C(E) ∩ Core_C(ker p)`: a direct
corollary of the boxed lemma W4a. Everything below is lattice algebra on this
normal form. -/
theorem witnessUpdate_normal_form {O' : Type w} (M : MAction C X)
    (p : X → O') (E : X → X → Prop) :
    RelEq (witnessUpdate M p E) (interRel (core M E) (core M (kerF p))) :=
  core_inter M E (kerF p)

/-- Auxiliary. Iterated normal form: `U_q(U_p(E)) = Core(E) ∩ Core(ker p) ∩ Core(ker q)`,
using that `Core` is idempotent (PCC A5) on the already-closed factors. -/
theorem witnessUpdate_two {O' : Type w} {O'' : Type w'} (M : MAction C X)
    (p : X → O') (q : X → O'') (E : X → X → Prop) :
    RelEq (witnessUpdate M q (witnessUpdate M p E))
      (interRel (interRel (core M E) (core M (kerF p))) (core M (kerF q))) := by
  refine RelEq.trans' (witnessUpdate_normal_form M q _) ?_
  refine interRel_congr ?_ (fun _ _ => Iff.rfl)
  refine RelEq.trans' (core_congr M (witnessUpdate_normal_form M p E)) ?_
  refine RelEq.trans' (core_inter M (core M E) (core M (kerF p))) ?_
  exact interRel_congr (core_idem M E) (core_idem M (kerF p))

/-- **W4c (commutation).** Witness updates commute — for an ARBITRARY seed,
with no invariance hypothesis. Consequence: the observer generated by a set of
admitted typed probes does not depend on the order in which the witnesses were
discovered. -/
theorem witnessUpdate_comm {O' : Type w} {O'' : Type w'} (M : MAction C X)
    (p : X → O') (q : X → O'') (E : X → X → Prop) :
    RelEq (witnessUpdate M q (witnessUpdate M p E))
      (witnessUpdate M p (witnessUpdate M q E)) := by
  refine RelEq.trans' (witnessUpdate_two M p q E) ?_
  refine RelEq.trans' ?_ (RelEq.symm' (witnessUpdate_two M q p E))
  refine RelEq.trans' (interRel_assoc (core M E) (core M (kerF p)) _) ?_
  refine RelEq.trans' ?_ (RelEq.symm' (interRel_assoc (core M E) _ _))
  exact interRel_congr (fun _ _ => Iff.rfl)
    (interRel_comm (core M (kerF p)) (core M (kerF q)))

/-- **W4d (idempotence).** Re-admitting the same probe changes nothing. -/
theorem witnessUpdate_idem {O' : Type w} (M : MAction C X) (p : X → O')
    (E : X → X → Prop) :
    RelEq (witnessUpdate M p (witnessUpdate M p E)) (witnessUpdate M p E) := by
  refine RelEq.trans' (witnessUpdate_two M p p E) ?_
  refine RelEq.trans' (interRel_assoc (core M E) _ _) ?_
  refine RelEq.trans' (interRel_congr (fun _ _ => Iff.rfl)
    (interRel_self (core M (kerF p)))) ?_
  exact RelEq.symm' (witnessUpdate_normal_form M p E)

/-! ### W4e/W4f — folding over an admitted probe list -/

/-- Fold the witness update over a list of admitted probe indices, in list
order (head admitted first). -/
def updateFold (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) : List I → (X → X → Prop)
  | [] => E
  | i :: l => updateFold M d (witnessUpdate M (d i) E) l

/-- Explicit normal form of a fold over an INVARIANT seed: the seed itself,
intersected with the contextual core of every admitted probe in the list.
This is the shape that makes order independence a statement about MEMBERSHIP
rather than about sequencing.

The invariance hypothesis is not cosmetic: on a non-invariant seed the empty
fold is `E` while every nonempty fold has already closed the seed under
context, so no single normal form covers both. Every seed the packet folds
from is invariant (`topRel` in W4f; `witnessUpdate` outputs by W3a). -/
def foldNF (M : MAction C X) (d : (i : I) → X → O i) (E : X → X → Prop)
    (l : List I) : X → X → Prop :=
  fun x y => E x y ∧ ∀ i, i ∈ l → core M (kerF (d i)) x y

/-- Auxiliary. -/
theorem updateFold_eq_foldNF (M : MAction C X) (d : (i : I) → X → O i) :
    ∀ (l : List I) (E : X → X → Prop), Invariant M E →
      RelEq (updateFold M d E l) (foldNF M d E l)
  | [], _, _ => fun _ _ =>
      ⟨fun h => ⟨h, fun _ hi => absurd hi List.not_mem_nil⟩, fun h => h.1⟩
  | i :: l, E, hE => by
    intro x y
    have ih := updateFold_eq_foldNF M d l (witnessUpdate M (d i) E)
      (witnessUpdate_invariant M (d i) E) x y
    have hnf := witnessUpdate_normal_form_invariant M (d i) hE x y
    constructor
    · intro h
      have h' := ih.mp h
      have h1 := hnf.mp h'.1
      refine ⟨h1.1, fun j hj => ?_⟩
      cases hj with
      | head => exact h1.2
      | tail _ hj' => exact h'.2 j hj'
    · intro h
      refine ih.mpr ⟨hnf.mpr ⟨h.1, h.2 i (List.mem_cons_self ..)⟩, ?_⟩
      exact fun j hj => h.2 j (List.mem_cons_of_mem i hj)

/-- **W4e (order independence).** If two admitted-probe lists have the same
members, the folds from an invariant seed agree pointwise. This subsumes
permutation AND repetition: only WHICH typed differences were admitted
matters, never the order in which they were discovered, nor how often. -/
theorem updateFold_mem_congr (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} (hE : Invariant M E) {l₁ l₂ : List I}
    (h : ∀ i, i ∈ l₁ ↔ i ∈ l₂) :
    RelEq (updateFold M d E l₁) (updateFold M d E l₂) := by
  intro x y
  refine Iff.trans (updateFold_eq_foldNF M d l₁ E hE x y) ?_
  refine Iff.trans ?_ (RelEq.symm' (updateFold_eq_foldNF M d l₂ E hE) x y)
  exact ⟨fun hf => ⟨hf.1, fun i hi => hf.2 i ((h i).mpr hi)⟩,
         fun hf => ⟨hf.1, fun i hi => hf.2 i ((h i).mp hi)⟩⟩

/-- The total relation is `C`-invariant, so it is a legal fold seed. -/
theorem topRel_invariant (M : MAction C X) :
    Invariant M (topRel : X → X → Prop) :=
  fun _ _ _ _ => True.intro

/-- **W4f (complete fold lands on `B_I`).** Starting from the total relation
and admitting every probe (in any order), the fold is exactly the joint
behavioral congruence `B_I` — the observer of Setting W1. -/
theorem updateFold_complete_eq_bI (M : MAction C X) (d : (i : I) → X → O i)
    {l : List I} (hl : ∀ i : I, i ∈ l) :
    RelEq (updateFold M d topRel l) (bI M d) := by
  intro x y
  refine Iff.trans
    (updateFold_eq_foldNF M d l topRel (topRel_invariant M) x y) ?_
  constructor
  · intro h i c
    exact h.2 i (hl i) c
  · intro h
    exact ⟨True.intro, fun i _ c => h i c⟩

/-- **W4g (fixed point).** `B_I` is fixed by the update of every admitted
probe: once the observer has absorbed all admitted typed differences, no
admitted probe can refine it further. -/
theorem witnessUpdate_bI_fixed (M : MAction C X) (d : (i : I) → X → O i)
    (i : I) : RelEq (witnessUpdate M (d i) (bI M d)) (bI M d) := by
  intro x y
  constructor
  · intro h
    exact witnessUpdate_sub M (d i) (bI M d) x y h
  · intro h
    refine fun c => ⟨?_, ?_⟩
    · exact bI_invariant M d c x y h
    · exact h i c

end WGOC
