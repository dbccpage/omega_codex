import Init

/-!
# 003 — Representation and reconstruction

Recovered from:

* `foundations_v2.md` Investigation 002 (R2 residual equivalence, CM_op
  static-vs-continuation adequacy), Investigation 005 (T_orbR, T12R
  context), Investigation 006 (T_01mod2 context).
* `foundations_v3.md` Investigation 019 (F388 future observation
  obstruction, F372 canonical carrier).
* `foundations_v3.1.md` FL021 (learning a missing distinction:
  `ker (p,d) = ker p ∩ ker d`), FL168 (identifiability ⟺ kernel
  inclusion), FL223 (Myhill–Nerode right congruence).
* `foundations_v0`/`SymbolGame` correspondence: the all-Boolean-demands
  characterization (EXISTING in Aleph as
  `SymbolGame.all_boolean_demands_iff_injective`; re-derived here from the
  factorization lemma).

Status: PROVED.

AuthorityEffect: None.
-/

namespace Anomalon.Recovered

/-! ## The factorization lemma (FL168) -/

variable {X Pout : Type}

/-- The kernel (indistinguishability) relation of a report. -/
def KernelRel (p : X → Pout) : X → X → Prop := fun x y => p x = p y

/-- **FL168 / the factorization lemma**: a demand `P` is identifiable from
a report `Ω` exactly when `Ω`'s kernel is contained in `P`'s kernel.  The
forward direction is constructive; the reverse uses choice. -/
theorem factors_through_iff_kernel {Y : Type} [Nonempty Y]
    (Ω : X → Pout) (P : X → Y) :
    (∃ g : Pout → Y, ∀ x, g (Ω x) = P x) ↔ ∀ x y, KernelRel Ω x y → P x = P y := by
  constructor
  · rintro ⟨g, hg⟩ x y hxy
    exact hg x ▸ hg y ▸ (congrArg g hxy)
  · intro h
    refine ⟨fun z => Classical.epsilon (fun y => ∃ x', Ω x' = z ∧ P x' = y), ?_⟩
    intro x
    have hex : ∃ y, ∃ x', Ω x' = Ω x ∧ P x' = y := ⟨P x, x, rfl, rfl⟩
    obtain ⟨x', hx', hy'⟩ := Classical.epsilon_spec hex
    have hk : KernelRel Ω x x' := hx'.symm
    exact hy'.symm.trans (h x x' hk).symm

/-- **FL021 (kernel equation)**: the paired report `(p, d)` has exactly
the common kernel of `p` and `d` — the coarsest equivalence preserving
both. -/
theorem kernel_pair (p : X → Pout) (d : X → Bool) :
    ∀ x y, KernelRel (fun x => (p x, d x)) x y ↔ (KernelRel p x y ∧ KernelRel d x y) := by
  intro x y
  constructor
  · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h1, h2⟩
    show (p x, d x) = (p y, d y)
    rw [h1, h2]

open Classical in
/-- **Corollary (SymbolGame correspondence)**: a report supports every
Boolean demand exactly when it is injective — re-deriving
`all_boolean_demands_iff_injective` from the factorization lemma. -/
theorem all_boolean_demands_iff_injective (p : X → Pout) :
    (∀ d : X → Bool, ∃ g : Pout → Bool, ∀ x, g (p x) = d x) ↔
    ∀ x y, p x = p y → x = y := by
  constructor
  · intro h x y hxy
    by_cases hxeq : x = y
    · exact hxeq
    · obtain ⟨g, hg⟩ := h (fun z => decide (z = x))
      have hyx : y ≠ x := fun heq => hxeq heq.symm
      have hgx : g (p x) = true := by rw [hg x]; simp
      have hgy : g (p y) = false := by rw [hg y]; simp [hyx]
      rw [hxy.symm] at hgy
      exact Bool.noConfusion (hgy.symm.trans hgx)
  · intro h d
    exact (factors_through_iff_kernel p d).2
      (fun x y hxy => by rw [h x y hxy])

/-! ## CM_op — static adequacy does not survive sequential update -/

/-- The demand: does the history equal `[0, 1]`? -/
def d01 (h : List Bool) : Bool := h == [false, true]

theorem residual_static_eps_0 : d01 [] = d01 [false] := by
  simp [d01]

theorem residual_update_separates :
    d01 ([] ++ [true]) ≠ d01 ([false] ++ [true]) := by
  simp [d01]

/-- **CM_op**: the static residual (over the empty continuation set)
merges `[]` with `[0]`, but after the update `++[1]` the two histories
demand different answers — the static quotient does not support a
well-defined transition; the coarsest *operationally closed* equivalence
is strictly finer. -/
theorem static_quotient_update_ill_defined :
    d01 [] = d01 [false] ∧ d01 ([] ++ [true]) ≠ d01 ([false] ++ [true]) :=
  ⟨residual_static_eps_0, residual_update_separates⟩

/-! ## T_orbR — invariance factors through the closure -/

/-- Reflexive–symmetric–transitive closure of a relation. -/
inductive RSTClosure {α : Type u} (R : α → α → Prop) : α → α → Prop
  | refl (x : α) : RSTClosure R x x
  | step (x y : α) (h : R x y) : RSTClosure R x y
  | symm (x y : α) (h : RSTClosure R x y) : RSTClosure R y x
  | trans (x y z : α) (h1 : RSTClosure R x y) (h2 : RSTClosure R y z) :
      RSTClosure R x z

/-- **T_orbR**: `d` is invariant under every step of `R` iff `d` is
constant on the closure of `R` — iff `d` factors through the quotient by
the closure. -/
theorem invariant_iff_constant_on_closure {α : Type u} {β : Type v}
    (R : α → α → Prop) (d : α → β) :
    (∀ x y, R x y → d x = d y) ↔ ∀ x y, RSTClosure R x y → d x = d y := by
  constructor
  · intro h x y hc
    induction hc with
    | refl => rfl
    | step _ _ hr => exact h _ _ hr
    | symm _ _ hc ih => exact ih.symm
    | trans _ _ _ h1 h2 ih1 ih2 => exact ih1.trans ih2
  · intro h x y hr; exact h x y (RSTClosure.step x y hr)

/-! ## FL223 — future equivalence is a right congruence -/

/-- Future equivalence: agreement on the demand verdict after every
continuation (Myhill–Nerode form). -/
def FutEquiv {α β : Type} (D : List α → β) (h₁ h₂ : List α) : Prop :=
  ∀ u, D (h₁ ++ u) = D (h₂ ++ u)

/-- **FL223**: future equivalence is a right congruence. -/
theorem futEquiv_right_congruence {α β : Type} (D : List α → β)
    (h₁ h₂ : List α) (v : List α) (h : FutEquiv D h₁ h₂) :
    FutEquiv D (h₁ ++ v) (h₂ ++ v) := by
  intro u
  have e1 : (h₁ ++ v) ++ u = h₁ ++ (v ++ u) := List.append_assoc h₁ v u
  have e2 : (h₂ ++ v) ++ u = h₂ ++ (v ++ u) := List.append_assoc h₂ v u
  rw [e1, e2]
  exact h (v ++ u)

/-! ## F388 — the future observation obstruction -/

inductive Hist4 where
  | a | b | u | v
  deriving DecidableEq, Repr

def p4 : Hist4 → Nat := fun h => match h with
  | .a | .b => 0 | .u => 1 | .v => 2

def c4 : Hist4 → Hist4 := fun h => match h with
  | .a => .u | .b => .v | .u => .u | .v => .v

/-- All demands are constant (trivially retained verdicts). -/
def constDemand (_h : Hist4) (_w : List Hist4) : Bool := false

theorem futEquiv4_a_b :
    p4 .a = p4 .b ∧ (∀ w : List Hist4, constDemand .a w = constDemand .b w) := by
  refine ⟨rfl, fun _ => rfl⟩

/-- **F372/F388**: `a` and `b` agree on the current report and on every
future demand verdict (all demands are constant), yet their transitions
diverge in the *report*: preserving current observations and future
verdicts does not preserve future observations — the quotient transition
is ill-defined and the canonical carrier must be refined to
`o(h) = (p(h), d(h, ε))`. -/
theorem future_observation_obstruction :
    (p4 .a = p4 .b) ∧
    (∀ w : List Hist4, constDemand .a w = constDemand .b w) ∧
    (p4 (c4 .a) ≠ p4 (c4 .b)) := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  show (1 : Nat) ≠ 2
  decide

end Anomalon.Recovered

#print axioms Anomalon.Recovered.factors_through_iff_kernel
#print axioms Anomalon.Recovered.kernel_pair
#print axioms Anomalon.Recovered.all_boolean_demands_iff_injective
#print axioms Anomalon.Recovered.static_quotient_update_ill_defined
#print axioms Anomalon.Recovered.invariant_iff_constant_on_closure
#print axioms Anomalon.Recovered.futEquiv_right_congruence
#print axioms Anomalon.Recovered.future_observation_obstruction
