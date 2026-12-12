/-!
# Aleph.«1.2.0.0.33.LocalToGlobalConfluence»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/LocalToGlobalConfluence.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.33.LocalToGlobalConfluence` is a filing address.
-/

/-!
# Local-to-global confluence and the normal-form quotient

Source: 19L57G1 at revision 217130a,
`research/endogenous_continuum/lean/InternalQuotienting.lean`. This module is a
smallest-piece reconstruction, not a copy: the generic definitions are kept,
the proofs of `canonical_minimizer_elimination` and the fixture are new, and
the source's restatements of the `Eqv` constructors are dropped.

Layer: formal distinction. The module is carrier-free: everything is stated
over an arbitrary declared relation `Step : C → C → Prop` on an arbitrary type
`C`. Nothing here selects a rewrite system, a carrier, or a step order.

Contents:
* `ReflTransStep`, `Joinable`, `IsLocallyConfluent`, `IsConfluent`,
  `IsNormalForm`, `IsTerminating` (every state is accessible under the
  converse of `Step`), and `Eqv` (equivalence closure of `Step`).
* `local_to_global_confluence`: a constructive Newman lemma by `Acc`
  induction; terminating plus locally confluent states confluent.
* `normal_form_unique`, `normal_form_unique_of_terminating`.
* `eqv_iff_joinable`: for confluent `Step`, the equivalence closure coincides
  with joinability.
* `canonical_minimizer_elimination`: for confluent `Step`, two states are
  `Eqv`-related exactly when their reachable normal forms coincide, so the
  normal form is an internal class representative.
* `external_minimizer_subsumption`: an immediate corollary of the two fields of
  `ExternalCanonicalMinimizer`; it carries no content beyond those fields.
* Negative fixture on `Fin 4` (`kleeneStep`: 0 ↔ 1, 0 → 2, 1 → 3), a
  Kleene-style countermodel: locally confluent, not confluent, not
  terminating (`termination_hypothesis_needed`). It states that the
  termination hypothesis of `local_to_global_confluence` cannot be dropped.

Admissions (named hypotheses, never derived here):
* `termination_admission`: `IsTerminating Step` is supplied as a hypothesis
  of `local_to_global_confluence` and `normal_form_unique_of_terminating`.
* `local_confluence_admission`: `IsLocallyConfluent Step` is supplied as a
  hypothesis of the same two theorems.
* `confluence_admission`: `IsConfluent Step` is supplied as a hypothesis of
  `normal_form_unique`, `joinable_of_eqv`, `eqv_iff_joinable` and
  `canonical_minimizer_elimination`; it can be discharged by the Newman lemma
  under the two admissions above.

No minimality claim is made: the normal form is a representative, not a
minimum under any cost. Lean 4 core only; allowed axioms {propext}.
-/

namespace WitnessedDifference.LocalToGlobalConfluence

universe u

/-- Reflexive-transitive closure of a declared step relation. -/
inductive ReflTransStep {C : Type u} (Step : C → C → Prop) : C → C → Prop where
  | refl (x : C) : ReflTransStep Step x x
  | step {x y z : C} : Step x y → ReflTransStep Step y z → ReflTransStep Step x z

/-- A single step embeds into the closure. -/
theorem reflTransStep_single {C : Type u} {Step : C → C → Prop} {x y : C}
    (h : Step x y) : ReflTransStep Step x y :=
  ReflTransStep.step h (ReflTransStep.refl y)

/-- The closure is transitive. -/
theorem reflTransStep_trans {C : Type u} {Step : C → C → Prop} {x y z : C}
    (hxy : ReflTransStep Step x y) (hyz : ReflTransStep Step y z) :
    ReflTransStep Step x z := by
  induction hxy with
  | refl _ => exact hyz
  | step hst _ ih => exact ReflTransStep.step hst (ih hyz)

/-- Two states reach a common descendant. -/
def Joinable {C : Type u} (Step : C → C → Prop) (y₁ y₂ : C) : Prop :=
  ∃ z, ReflTransStep Step y₁ z ∧ ReflTransStep Step y₂ z

/-- One-step divergences are joinable. -/
def IsLocallyConfluent {C : Type u} (Step : C → C → Prop) : Prop :=
  ∀ x y₁ y₂, Step x y₁ → Step x y₂ → Joinable Step y₁ y₂

/-- Multi-step divergences are joinable. -/
def IsConfluent {C : Type u} (Step : C → C → Prop) : Prop :=
  ∀ x y₁ y₂, ReflTransStep Step x y₁ → ReflTransStep Step x y₂ → Joinable Step y₁ y₂

/-- A state with no outgoing step. -/
def IsNormalForm {C : Type u} (Step : C → C → Prop) (x : C) : Prop :=
  ∀ y, ¬ Step x y

/-- Every state is accessible under the converse step: no infinite step chain. -/
def IsTerminating {C : Type u} (Step : C → C → Prop) : Prop :=
  ∀ x, Acc (fun y x => Step x y) x

/-- A normal form reaches only itself. -/
theorem normal_form_terminal {C : Type u} {Step : C → C → Prop} {x z : C}
    (hnf : IsNormalForm Step x) (hr : ReflTransStep Step x z) : x = z := by
  cases hr with
  | refl => rfl
  | step hst _ => exact (hnf _ hst).elim

/-- Under confluence, normal forms reachable from one state coincide. -/
theorem normal_form_unique {C : Type u} (Step : C → C → Prop)
    (h_conf : IsConfluent Step) {x n₁ n₂ : C}
    (h₁ : ReflTransStep Step x n₁) (h₂ : ReflTransStep Step x n₂)
    (hnf₁ : IsNormalForm Step n₁) (hnf₂ : IsNormalForm Step n₂) : n₁ = n₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := h_conf x n₁ n₂ h₁ h₂
  exact (normal_form_terminal hnf₁ hz₁).trans (normal_form_terminal hnf₂ hz₂).symm

/-- Constructive Newman lemma: termination and local confluence give confluence,
by `Acc` induction on the source of the divergence. -/
theorem local_to_global_confluence {C : Type u} (Step : C → C → Prop)
    (h_term : IsTerminating Step) (h_lc : IsLocallyConfluent Step) :
    IsConfluent Step := by
  intro x
  induction (h_term x) with
  | intro x _ ih =>
    intro y₁ y₂ hy₁ hy₂
    cases hy₁ with
    | refl => exact ⟨y₂, hy₂, ReflTransStep.refl y₂⟩
    | step hst₁ tail₁ =>
      cases hy₂ with
      | refl => exact ⟨y₁, ReflTransStep.refl y₁, ReflTransStep.step hst₁ tail₁⟩
      | step hst₂ tail₂ =>
        obtain ⟨w, hw₁, hw₂⟩ := h_lc x _ _ hst₁ hst₂
        obtain ⟨u, hu₁, hu₂⟩ := ih _ hst₁ y₁ w tail₁ hw₁
        obtain ⟨z, hz₁, hz₂⟩ := ih _ hst₂ u y₂ (reflTransStep_trans hw₂ hu₂) tail₂
        exact ⟨z, reflTransStep_trans hu₁ hz₁, hz₂⟩

/-- Terminating locally confluent steps have unique normal forms. -/
theorem normal_form_unique_of_terminating {C : Type u} (Step : C → C → Prop)
    (h_term : IsTerminating Step) (h_lc : IsLocallyConfluent Step) {x n₁ n₂ : C}
    (h₁ : ReflTransStep Step x n₁) (h₂ : ReflTransStep Step x n₂)
    (hnf₁ : IsNormalForm Step n₁) (hnf₂ : IsNormalForm Step n₂) : n₁ = n₂ :=
  normal_form_unique Step (local_to_global_confluence Step h_term h_lc) h₁ h₂ hnf₁ hnf₂

/-- Equivalence closure of the step relation. -/
inductive Eqv {C : Type u} (Step : C → C → Prop) : C → C → Prop where
  | refl (x : C) : Eqv Step x x
  | step {x y : C} : Step x y → Eqv Step x y
  | symm {x y : C} : Eqv Step x y → Eqv Step y x
  | trans {x y z : C} : Eqv Step x y → Eqv Step y z → Eqv Step x z

/-- Reachability lies inside the equivalence closure. -/
theorem eqv_of_reflTransStep {C : Type u} {Step : C → C → Prop} {x y : C}
    (h : ReflTransStep Step x y) : Eqv Step x y := by
  induction h with
  | refl _ => exact Eqv.refl _
  | step hst _ ih => exact Eqv.trans (Eqv.step hst) ih

/-- Joinable states are equivalent. -/
theorem eqv_of_joinable {C : Type u} {Step : C → C → Prop} {x y : C}
    (hj : Joinable Step x y) : Eqv Step x y := by
  obtain ⟨z, hxz, hyz⟩ := hj
  exact Eqv.trans (eqv_of_reflTransStep hxz) (Eqv.symm (eqv_of_reflTransStep hyz))

/-- Under confluence, equivalent states are joinable. -/
theorem joinable_of_eqv {C : Type u} (Step : C → C → Prop)
    (h_conf : IsConfluent Step) {x y : C} (h : Eqv Step x y) : Joinable Step x y := by
  induction h with
  | refl u => exact ⟨u, ReflTransStep.refl u, ReflTransStep.refl u⟩
  | step hst => exact ⟨_, reflTransStep_single hst, ReflTransStep.refl _⟩
  | symm _ ih =>
    obtain ⟨z, h₁, h₂⟩ := ih
    exact ⟨z, h₂, h₁⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨u, hxu, hyu⟩ := ih₁
    obtain ⟨v, hyv, hzv⟩ := ih₂
    obtain ⟨w, huw, hvw⟩ := h_conf _ u v hyu hyv
    exact ⟨w, reflTransStep_trans hxu huw, reflTransStep_trans hzv hvw⟩

/-- For confluent steps, the equivalence closure is joinability. -/
theorem eqv_iff_joinable {C : Type u} (Step : C → C → Prop)
    (h_conf : IsConfluent Step) (x y : C) : Eqv Step x y ↔ Joinable Step x y :=
  ⟨joinable_of_eqv Step h_conf, eqv_of_joinable⟩

/-- Normal-form quotient: for confluent steps, two states are equivalent exactly
when their reachable normal forms are equal. The normal form is an internal
class representative; no external selector is used. -/
theorem canonical_minimizer_elimination {C : Type u} (Step : C → C → Prop)
    (h_conf : IsConfluent Step) {x y n_x n_y : C}
    (hx : ReflTransStep Step x n_x) (hy : ReflTransStep Step y n_y)
    (hnf_x : IsNormalForm Step n_x) (hnf_y : IsNormalForm Step n_y) :
    Eqv Step x y ↔ n_x = n_y := by
  constructor
  · intro heqv
    have hn : Eqv Step n_x n_y :=
      Eqv.trans (Eqv.symm (eqv_of_reflTransStep hx))
        (Eqv.trans heqv (eqv_of_reflTransStep hy))
    obtain ⟨z, h₁, h₂⟩ := joinable_of_eqv Step h_conf hn
    exact (normal_form_terminal hnf_x h₁).trans (normal_form_terminal hnf_y h₂).symm
  · intro heq
    subst heq
    exact eqv_of_joinable ⟨n_x, hx, hy⟩

/-- An externally supplied class selector: constant on `Eqv` classes and fixing
normal forms. -/
structure ExternalCanonicalMinimizer {C : Type u} (Step : C → C → Prop) where
  select : C → C
  orbit_invariant : ∀ a b, Eqv Step a b → select a = select b
  normal_form_fixed : ∀ n, IsNormalForm Step n → select n = n

/-- Immediate corollary of the two selector fields: on a state that reaches a
normal form, any external selector returns that normal form. It carries nothing
beyond `orbit_invariant` and `normal_form_fixed`; no confluence is used. -/
theorem external_minimizer_subsumption {C : Type u} (Step : C → C → Prop)
    (M : ExternalCanonicalMinimizer Step) {x n : C}
    (hx : ReflTransStep Step x n) (hnf : IsNormalForm Step n) : M.select x = n :=
  (M.orbit_invariant x n (eqv_of_reflTransStep hx)).trans (M.normal_form_fixed n hnf)

/-! ## Negative fixture: termination cannot be dropped -/

/-- Edge table on `Fin 4`: 0 ↔ 1, 0 → 2, 1 → 3. -/
def kleeneEdge : Fin 4 → Fin 4 → Bool
  | 0, 1 => true
  | 1, 0 => true
  | 0, 2 => true
  | 1, 3 => true
  | _, _ => false

/-- The Kleene-style step relation. -/
def kleeneStep (x y : Fin 4) : Prop := kleeneEdge x y = true

instance (x y : Fin 4) : Decidable (kleeneStep x y) :=
  inferInstanceAs (Decidable (kleeneEdge x y = true))

/-- Reachability in at most two steps, decidable on `Fin 4`. -/
def kleeneReach2 (y z : Fin 4) : Bool :=
  decide (y = z) || kleeneEdge y z ||
    (kleeneEdge y 0 && kleeneEdge 0 z) || (kleeneEdge y 1 && kleeneEdge 1 z) ||
    (kleeneEdge y 2 && kleeneEdge 2 z) || (kleeneEdge y 3 && kleeneEdge 3 z)

/-- Bounded reachability is genuine reachability. -/
theorem kleeneReach2_sound {y z : Fin 4} (h : kleeneReach2 y z = true) :
    ReflTransStep kleeneStep y z := by
  have two : ∀ m : Fin 4, (kleeneEdge y m && kleeneEdge m z) = true →
      ReflTransStep kleeneStep y z := fun m hm => by
    rw [Bool.and_eq_true] at hm
    exact ReflTransStep.step hm.1 (reflTransStep_single hm.2)
  simp only [kleeneReach2, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · subst h; exact ReflTransStep.refl y
  · exact reflTransStep_single h
  · exact two 0 h
  · exact two 1 h
  · exact two 2 h
  · exact two 3 h

/-- Explicit join point for one-step divergences of the fixture. -/
def kleeneJoin (a b : Fin 4) : Fin 4 :=
  if a == b then a else if a == 2 || b == 2 then 2 else 3

/-- The fixture is locally confluent. -/
theorem kleene_locally_confluent : IsLocallyConfluent kleeneStep := by
  have key : ∀ x y₁ y₂ : Fin 4, kleeneEdge x y₁ = true → kleeneEdge x y₂ = true →
      kleeneReach2 y₁ (kleeneJoin y₁ y₂) = true ∧ kleeneReach2 y₂ (kleeneJoin y₁ y₂) = true := by
    decide
  intro x y₁ y₂ h₁ h₂
  obtain ⟨hz₁, hz₂⟩ := key x y₁ y₂ h₁ h₂
  exact ⟨kleeneJoin y₁ y₂, kleeneReach2_sound hz₁, kleeneReach2_sound hz₂⟩

/-- The fixture is not confluent: 0 reaches the distinct normal forms 2 and 3. -/
theorem kleene_not_confluent : ¬ IsConfluent kleeneStep := by
  intro h
  have nf₂ : IsNormalForm kleeneStep 2 := by unfold IsNormalForm; decide
  have nf₃ : IsNormalForm kleeneStep 3 := by unfold IsNormalForm; decide
  have r₂ : ReflTransStep kleeneStep 0 2 := reflTransStep_single (by decide)
  have r₃ : ReflTransStep kleeneStep 0 3 :=
    ReflTransStep.step (y := 1) (by decide) (reflTransStep_single (by decide))
  have e : (2 : Fin 4) = 3 := normal_form_unique kleeneStep h r₂ r₃ nf₂ nf₃
  exact absurd e (by decide)

/-- The fixture is not terminating: 0 and 1 step to each other forever. -/
theorem kleene_not_terminating : ¬ IsTerminating kleeneStep := by
  intro h
  have cyc : ∀ x, Acc (fun y x => kleeneStep x y) x → x = 0 ∨ x = 1 → False := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      intro hx
      cases hx with
      | inl h0 => subst h0; exact ih 1 (by decide) (Or.inr rfl)
      | inr h1 => subst h1; exact ih 0 (by decide) (Or.inl rfl)
  exact cyc 0 (h 0) (Or.inl rfl)

/-- Termination is needed in `local_to_global_confluence`: a locally confluent,
non-terminating step on `Fin 4` that is not confluent. -/
theorem termination_hypothesis_needed :
    IsLocallyConfluent kleeneStep ∧ ¬ IsConfluent kleeneStep ∧ ¬ IsTerminating kleeneStep :=
  ⟨kleene_locally_confluent, kleene_not_confluent, kleene_not_terminating⟩

end WitnessedDifference.LocalToGlobalConfluence
