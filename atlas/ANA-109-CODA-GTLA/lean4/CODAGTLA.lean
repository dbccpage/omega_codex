/-!
# CODA-GTLA: local records, a finite evaluator, and a firewall

One self-contained file, ordinary Lean 4 kernel only, no imports beyond the prelude.
The namespace is `CodaGtla`; the vendored residual algebra is `Coda.A`.

## Local statements

| Paper | Lean |
|---|---|
| GTLA-D1 presentation | `Presentation` |
| GTLA-D2 comparison span | `ComparisonSpan`, `diagSpan`, `compSpan` |
| GTLA-D3 trace | `Trace`, `idTrace`, `compTrace`, `eraseTrace` |
| GTLA-D4 terminal kinds | `TerminalOutcome`, `IsAuth`, `IsAnomalon`, `IsRefused` |
| GTLA-D5 pipeline record | `PipelineInput`, `evaluatePipeline` |
| GTLA-T1 | `diagSpan_cost_zero` |
| GTLA-T2 | `compSpan_cost_subadditive` |
| GTLA-T3 | `idTrace_work_zero` |
| GTLA-T4 | `eraseTrace_id` |
| GTLA-T5 | `eraseTrace_comp` |
| GTLA-T6 | `pipeline_empty_sieve_refused` |
| GTLA-T7 | `pipeline_closed_residual_anomalon` |
| GTLA-T8 | `auth_disjoint_anomalon`, `auth_disjoint_refused`, `anomalon_disjoint_refused` |
| GTLA-T9 | `non_promotion_firewall` |
| GTLA-T10 | `observation_collision_distinct_authority` |

`pipeline_licensed_exact_authorized` is the licensed branch of the finite `if`. It is not
FDA standing soundness. GTLA-T1 to T5 are record equalities: they are not OR-T1 (pair
gluing) and not a bicategory of comparison systems.

## Cited, not replayed

| Job | Home paper | What this file does |
|---|---|---|
| Obstruction leftover (Phi_1, Gamma_2) | FOC | Reads declared numbers |
| Standing pair | FDA | Reads a licence flag; does not inhabit FDA `Standing` |
| Transport square | MUR | Not re-proved |
| Overlap glue | OR | Boolean `gluingSucceeded`; not OR-T1 |
| Coarse/fine look | CS | Boolean `refinementConsistent`; not CS-T3 |
| Leftover vector x - Cx | A | `Coda.A`, a separate residual algebra |

No bicategory, no H3'' glue, no general LP duality, no `sorry`.
-/


/-!
CodaReconstruction.Foundations

Self-contained mathematical foundation definitions and theorems for CODA reconstruction.
Zero external dependencies; ordinary Lean 4 kernel only.
AuthorityEffect: None.
-/

namespace Coda

universe u v w

def Factors {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) : Prop :=
  ∃ g : P → Y, ∀ x, g (p x) = q x

def FiberConstant {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) : Prop :=
  ∀ x y, p x = p y → q x = q y

theorem factor_implies_constant {X : Type u} {P : Type v} {Y : Type w}
    {p : X → P} {q : X → Y} (h : Factors p q) : FiberConstant p q := by
  obtain ⟨g, hg⟩ := h
  intro x y hxy
  rw [← hg x, ← hg y, hxy]

theorem collision_obstructs_factor {X : Type u} {P : Type v} {Y : Type w}
    {p : X → P} {q : X → Y} {x y : X}
    (same : p x = p y) (different : q x ≠ q y) : ¬ Factors p q := by
  intro h
  exact different (factor_implies_constant h x y same)

end Coda


/-!
CodaReconstruction.A

Reconstruction A Algebra: Residuals of Projections, Kernels, and Cokernels.
Theorems A-T1 through A-T7 and the induced quotient section.
Zero external dependencies; ordinary Lean 4 kernel only ({propext, Quot.sound}).
AuthorityEffect: None.
-/

namespace Coda.A

universe u v

/-- Additive commutative group structure. -/
class AddCommGroup (V : Type u) extends Add V, Neg V, Sub V, Zero V where
  add_assoc : ∀ a b c : V, (a + b) + c = a + (b + c)
  zero_add : ∀ a : V, 0 + a = a
  add_zero : ∀ a : V, a + 0 = a
  add_left_neg : ∀ a : V, -a + a = 0
  add_comm : ∀ a b : V, a + b = b + a
  sub_eq_add_neg : ∀ a b : V, a - b = a + -b

variable {V : Type u} [AddCommGroup V]

theorem add_right_neg (a : V) : a + -a = 0 := by
  rw [AddCommGroup.add_comm, AddCommGroup.add_left_neg]

theorem neg_zero : (-0 : V) = 0 := by
  have h : -(0 : V) + 0 = 0 := AddCommGroup.add_left_neg (0 : V)
  rw [AddCommGroup.add_zero] at h
  exact h

theorem sub_self (a : V) : a - a = 0 := by
  rw [AddCommGroup.sub_eq_add_neg, add_right_neg]

theorem sub_zero (a : V) : a - 0 = a := by
  rw [AddCommGroup.sub_eq_add_neg, neg_zero, AddCommGroup.add_zero]

theorem zero_sub (a : V) : 0 - a = -a := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.zero_add]

theorem neg_neg (a : V) : -(-a) = a := by
  have h : -(-a) + -a = 0 := AddCommGroup.add_left_neg (-a)
  have h2 : (-(-a) + -a) + a = 0 + a := by rw [h]
  rw [AddCommGroup.add_assoc, AddCommGroup.add_left_neg, AddCommGroup.add_zero, AddCommGroup.zero_add] at h2
  exact h2

theorem add_left_cancel {a b c : V} (h : a + b = a + c) : b = c := by
  have h2 : -a + (a + b) = -a + (a + c) := by rw [h]
  rw [← AddCommGroup.add_assoc, ← AddCommGroup.add_assoc, AddCommGroup.add_left_neg, AddCommGroup.zero_add, AddCommGroup.zero_add] at h2
  exact h2

theorem add_right_cancel {a b c : V} (h : b + a = c + a) : b = c := by
  rw [AddCommGroup.add_comm b a, AddCommGroup.add_comm c a] at h
  exact add_left_cancel h

theorem neg_add (a b : V) : -(a + b) = -b + -a := by
  apply add_right_cancel (a := a + b)
  rw [AddCommGroup.add_left_neg]
  rw [AddCommGroup.add_assoc (-b) (-a) (a + b)]
  rw [← AddCommGroup.add_assoc (-a) a b]
  rw [AddCommGroup.add_left_neg, AddCommGroup.zero_add, AddCommGroup.add_left_neg]

theorem sub_add_cancel (a b : V) : a - b + b = a := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.add_assoc, AddCommGroup.add_left_neg, AddCommGroup.add_zero]

theorem add_sub_cancel (a b : V) : a + b - b = a := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.add_assoc, add_right_neg, AddCommGroup.add_zero]

theorem sub_eq_zero_iff {a b : V} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h2 : a - b + b = 0 + b := by rw [h]
    rw [sub_add_cancel, AddCommGroup.zero_add] at h2
    exact h2
  · intro h
    rw [h, sub_self]

/-- Linear map between additive commutative groups. -/
structure LinearMap (V : Type u) (W : Type v) [AddCommGroup V] [AddCommGroup W] where
  toFun : V → W
  map_add : ∀ x y : V, toFun (x + y) = toFun x + toFun y

instance {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W] :
    CoeFun (LinearMap V W) (fun _ => V → W) where
  coe f := f.toFun

theorem map_zero {V W : Type _} [AddCommGroup V] [AddCommGroup W] (f : LinearMap V W) :
    f 0 = 0 := by
  have h1 : f 0 = f 0 + f 0 := by
    have h := f.map_add 0 0
    rw [AddCommGroup.add_zero] at h
    exact h
  have h2 := congrArg (· + -(f 0)) h1
  rw [add_right_neg, AddCommGroup.add_assoc, add_right_neg, AddCommGroup.add_zero] at h2
  exact h2.symm

theorem map_neg {V W : Type _} [AddCommGroup V] [AddCommGroup W] (f : LinearMap V W) (x : V) :
    f (-x) = -f x := by
  apply add_right_cancel (a := f x)
  rw [← f.map_add, AddCommGroup.add_left_neg, map_zero, AddCommGroup.add_left_neg]

theorem map_sub {V W : Type _} [AddCommGroup V] [AddCommGroup W] (f : LinearMap V W) (x y : V) :
    f (x - y) = f x - f y := by
  rw [AddCommGroup.sub_eq_add_neg, f.map_add, map_neg, AddCommGroup.sub_eq_add_neg]

/-- Definition A-D1: Residual of a linear map. -/
def residual (C : LinearMap V V) (x : V) : V :=
  x - C x

theorem decomposition (C : LinearMap V V) (x : V) :
    x = C x + residual C x := by
  dsimp [residual]
  rw [AddCommGroup.add_comm (C x) (x - C x)]
  rw [sub_add_cancel]

/-- Theorem A-T1: Residual zero iff fixed. -/
theorem residual_zero_iff (C : LinearMap V V) (x : V) :
    residual C x = 0 ↔ C x = x := by
  dsimp [residual]
  rw [sub_eq_zero_iff (a := x) (b := C x)]
  exact ⟨Eq.symm, Eq.symm⟩

/-- Theorem A-T2: Leftover in kernel for projection. -/
theorem residual_in_kernel (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x : V) : C (residual C x) = 0 := by
  dsimp [residual]
  rw [map_sub, hC, sub_self]

/-- Theorem A-T3: Residual operator idempotent for projection. -/
theorem residual_idempotent (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x : V) :
    residual C (residual C x) = residual C x := by
  change residual C x - C (residual C x) = residual C x
  rw [residual_in_kernel C hC x, sub_zero]

/-- Theorem A-T4: Image of projection equals fixed set. -/
theorem range_fixed_iff (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x : V) : (∃ y, x = C y) ↔ C x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact hC y
  · intro h
    exact ⟨x, h.symm⟩

/-- Direct sum splitting existence: every x in V decomposes into im(C) and ker(C). -/
theorem direct_sum_decomposition (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x : V) :
    x = C x + residual C x ∧ (∃ y, C x = C y) ∧ C (residual C x) = 0 := by
  refine ⟨decomposition C x, ⟨x, rfl⟩, residual_in_kernel C hC x⟩

/-- Direct sum splitting uniqueness: im(C) and ker(C) intersect only at 0. -/
theorem direct_sum_unique (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x : V)
    (u v : V) (hu : ∃ y, u = C y) (hv : C v = 0) (hx : x = u + v) :
    u = C x ∧ v = residual C x := by
  rcases hu with ⟨y, rfl⟩
  have hCu : C (C y) = C y := hC y
  have h1 : C x = C (C y + v) := by rw [hx]
  rw [C.map_add, hCu, hv, AddCommGroup.add_zero] at h1
  have hu_eq : C y = C x := h1.symm
  have hv_eq : residual C x = v := by
    dsimp [residual]
    rw [hx]
    rw [C.map_add, hCu, hv, AddCommGroup.add_zero]
    rw [AddCommGroup.add_comm (C y) v, add_sub_cancel]
  exact ⟨hu_eq, hv_eq.symm⟩

/-- Theorem A-T5: Commuting linear map transports residuals. -/
theorem residual_transport {W : Type v} [AddCommGroup W]
    (C : LinearMap V V) (D : LinearMap W W) (T : LinearMap V W)
    (hcomm : ∀ x, T (C x) = D (T x)) (x : V) :
    T (residual C x) = residual D (T x) := by
  dsimp [residual]
  rw [map_sub, hcomm]

theorem sub_diff_eq_diff_sub (a b c d : V) :
    (a - b = c - d) ↔ (a - c = b - d) := by
  constructor
  · intro h
    have h1 : a - b + b = c - d + b := by rw [h]
    rw [sub_add_cancel] at h1
    have h2 : a - c = (c - d + b) - c := by rw [h1]
    rw [AddCommGroup.sub_eq_add_neg (c - d + b) c] at h2
    rw [AddCommGroup.sub_eq_add_neg c d] at h2
    rw [AddCommGroup.add_assoc (c + -d) b (-c)] at h2
    rw [AddCommGroup.add_comm b (-c)] at h2
    rw [← AddCommGroup.add_assoc (c + -d) (-c) b] at h2
    rw [AddCommGroup.add_comm c (-d)] at h2
    rw [AddCommGroup.add_assoc (-d) c (-c)] at h2
    rw [add_right_neg, AddCommGroup.add_zero] at h2
    rw [AddCommGroup.add_comm (-d) b] at h2
    rw [← AddCommGroup.sub_eq_add_neg] at h2
    exact h2
  · intro h
    have h1 : a - c + c = b - d + c := by rw [h]
    rw [sub_add_cancel] at h1
    have h2 : a - b = (b - d + c) - b := by rw [h1]
    rw [AddCommGroup.sub_eq_add_neg (b - d + c) b] at h2
    rw [AddCommGroup.sub_eq_add_neg b d] at h2
    rw [AddCommGroup.add_assoc (b + -d) c (-b)] at h2
    rw [AddCommGroup.add_comm c (-b)] at h2
    rw [← AddCommGroup.add_assoc (b + -d) (-b) c] at h2
    rw [AddCommGroup.add_comm b (-d)] at h2
    rw [AddCommGroup.add_assoc (-d) b (-b)] at h2
    rw [add_right_neg, AddCommGroup.add_zero] at h2
    rw [AddCommGroup.add_comm (-d) c] at h2
    rw [← AddCommGroup.sub_eq_add_neg] at h2
    exact h2

/-- Theorem A-T6: Residual classes match the cokernel. -/
theorem quotient_residual_iff (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x y : V) :
    (∃ z, x - y = C z) ↔ residual C x = residual C y := by
  constructor
  · rintro ⟨z, hz⟩
    have hz_fixed : C (x - y) = x - y := by
      rw [hz, hC]
    rw [map_sub] at hz_fixed
    dsimp [residual]
    have hsw : (x - C x = y - C y) ↔ (x - y = C x - C y) := sub_diff_eq_diff_sub x (C x) y (C y)
    exact hsw.mpr hz_fixed.symm
  · intro h
    dsimp [residual] at h
    have hsw : (x - y = C x - C y) := (sub_diff_eq_diff_sub x (C x) y (C y)).mp h
    rw [← map_sub] at hsw
    exact ⟨x - y, hsw⟩

/-- Submodule (subgroup) definition. -/
structure Submodule (V : Type u) [AddCommGroup V] where
  carrier : V → Prop
  zero_mem : carrier 0
  add_mem : ∀ {x y}, carrier x → carrier y → carrier (x + y)
  neg_mem : ∀ {x}, carrier x → carrier (-x)

def QuotientRel (R : Submodule V) (x y : V) : Prop :=
  R.carrier (x - y)

def Quotient (R : Submodule V) : Type u :=
  Quot (QuotientRel R)

def quotientMap (R : Submodule V) : V → Quotient R :=
  Quot.mk (QuotientRel R)

/-- Theorem A-T7: Quotient universal property (unique factorization). -/
theorem quotient_universal {W : Type v} [AddCommGroup W]
    (R : Submodule V) (f : LinearMap V W) (hf : ∀ x, R.carrier x → f x = 0) :
    ∃ g : Quotient R → W, (∀ x : V, g (quotientMap R x) = f x) ∧
      (∀ g' : Quotient R → W, (∀ x : V, g' (quotientMap R x) = f x) → g' = g) := by
  have hwell : ∀ x y, QuotientRel R x y → f x = f y := by
    intro x y hxy
    dsimp [QuotientRel] at hxy
    have hzero := hf (x - y) hxy
    rw [map_sub] at hzero
    exact sub_eq_zero_iff.mp hzero
  let g : Quotient R → W := Quot.lift f hwell
  refine ⟨g, by intro x; rfl, ?_⟩
  intro g' hg'
  ext q
  induction q using Quot.ind with
  | mk x => exact hg' x

/-- Image submodule of a linear endomorphism. -/
def imageSubmodule (C : LinearMap V V) : Submodule V where
  carrier x := ∃ y, x = C y
  zero_mem := ⟨0, (map_zero C).symm⟩
  add_mem := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (C.map_add a b).symm⟩
  neg_mem := by
    rintro x ⟨a, rfl⟩
    exact ⟨-a, (map_neg C a).symm⟩

/-- Section 4: Induced residual section of the quotient map. -/
theorem quotient_section (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) :
    ∃ s : Quotient (imageSubmodule C) → V,
      (∀ x, s (quotientMap (imageSubmodule C) x) = residual C x) ∧
      (∀ q, quotientMap (imageSubmodule C) (s q) = q) ∧
      (∀ q, C (s q) = 0) := by
  have hwell : ∀ x y, QuotientRel (imageSubmodule C) x y → residual C x = residual C y := by
    intro x y hxy
    dsimp [QuotientRel, imageSubmodule] at hxy
    exact (quotient_residual_iff C hC x y).mp hxy
  let s : Quotient (imageSubmodule C) → V := Quot.lift (residual C) hwell
  refine ⟨s, by intro x; rfl, ?_, ?_⟩
  · intro q
    induction q using Quot.ind with
    | mk x =>
      dsimp [s]
      apply Quot.sound
      dsimp [QuotientRel, imageSubmodule]
      refine ⟨-x, ?_⟩
      dsimp [residual]
      rw [AddCommGroup.sub_eq_add_neg (x - C x) x]
      rw [AddCommGroup.sub_eq_add_neg x (C x)]
      rw [AddCommGroup.add_assoc x (-C x) (-x)]
      rw [AddCommGroup.add_comm (-C x) (-x)]
      rw [← AddCommGroup.add_assoc x (-x) (-C x)]
      rw [add_right_neg, AddCommGroup.zero_add]
      exact (map_neg C x).symm
  · intro q
    induction q using Quot.ind with
    | mk x =>
      dsimp [s]
      exact residual_in_kernel C hC x

end Coda.A


/-!
# CODA-GTLA D01/D02: Records for CODA-GTLA: Layered Authority and the Master Normal Form

Formalizes:
1. Finite Carrier Presentation (V, delta) in CODA_pres.
2. Comparison Spans, diagonal identity spans, and pullback composition.
3. Intensional execution traces in CODA_trace, identity traces, and trace composition.
4. Erasure quotient functor q: CODA_trace -> CODA_pres.
5. Disjoint terminal outcome trichotomy: T_auth \sqcup T_res \sqcup F_term.

AuthorityEffect: None.
-/

namespace CodaGtla

set_option linter.unusedVariables false

/-- Definition 1.1: A finite carrier presentation (V, delta). -/
structure Presentation where
  carrier : Type
  [decEq : DecidableEq carrier]
  diff : carrier → carrier → Nat
  diff_self : ∀ x, diff x x = 0

attribute [instance] Presentation.decEq

/-- Definition 1.2: Concrete comparison span between presentations P1 and P2. -/
structure ComparisonSpan (P1 P2 : Presentation) where
  midCarrier : Type
  [decEqMid : DecidableEq midCarrier]
  leftMap : midCarrier → P1.carrier
  rightMap : midCarrier → P2.carrier
  spanCost : Nat

attribute [instance] ComparisonSpan.decEqMid

/-- Diagonal comparison span on any presentation (Identity morphism in CODA_pres). -/
def diagSpan (P : Presentation) : ComparisonSpan P P where
  midCarrier := P.carrier
  leftMap := id
  rightMap := id
  spanCost := 0

/-- Definition 1.3: Relational pullback composition of comparison spans. -/
def compSpan {P1 P2 P3 : Presentation} (S1 : ComparisonSpan P1 P2) (S2 : ComparisonSpan P2 P3) :
    ComparisonSpan P1 P3 where
  midCarrier := { p : S1.midCarrier × S2.midCarrier // S1.rightMap p.1 = S2.leftMap p.2 }
  leftMap p := S1.leftMap p.val.1
  rightMap p := S2.rightMap p.val.2
  spanCost := S1.spanCost + S2.spanCost

/-- Definition: Intensional execution trace in CODA_trace. -/
structure Trace (P1 P2 : Presentation) where
  steps : Nat
  workCost : Nat
  underlyingSpan : ComparisonSpan P1 P2

/-- Identity trace with zero steps and zero work. -/
def idTrace (P : Presentation) : Trace P P where
  steps := 0
  workCost := 0
  underlyingSpan := diagSpan P

/-- Composition of execution traces in CODA_trace. -/
def compTrace {P1 P2 P3 : Presentation} (T1 : Trace P1 P2) (T2 : Trace P2 P3) : Trace P1 P3 where
  steps := T1.steps + T2.steps
  workCost := T1.workCost + T2.workCost
  underlyingSpan := compSpan T1.underlyingSpan T2.underlyingSpan

/-- Erasure quotient functor q: CODA_trace -> CODA_pres. -/
def eraseTrace {P1 P2 : Presentation} (T : Trace P1 P2) : ComparisonSpan P1 P2 :=
  T.underlyingSpan

/-- Extensional morphism cost diagnostic. -/
def extCost {P1 P2 : Presentation} (S : ComparisonSpan P1 P2) : Nat :=
  S.spanCost

/-- Intensional work cost diagnostic. -/
def traceCost {P1 P2 : Presentation} (T : Trace P1 P2) : Nat :=
  T.workCost

/-- Disjoint terminal outcome type for the Master Normal Form.
    Strict coproduct: T_auth \sqcup T_res \sqcup F_term. -/
inductive TerminalOutcome where
  | authorized (payloadId : String)
  | closedResidual (anomalonId : String) (phi1Distance : Nat)
  | refused (reason : String)
  deriving Repr, DecidableEq

/-- Authority predicate: terminal is in T_auth. -/
def IsAuth : TerminalOutcome → Prop
  | .authorized _ => True
  | _ => False

/-- Anomalon predicate: terminal is in T_res (ClosedResidual). -/
def IsAnomalon : TerminalOutcome → Prop
  | .closedResidual _ _ => True
  | _ => False

/-- Refusal predicate: terminal is in F_term. -/
def IsRefused : TerminalOutcome → Prop
  | .refused _ => True
  | _ => False

end CodaGtla


/-!
# CODA-GTLA T01: Span Pullback Theorems & Two-Level Cost Accounting

Formalizes:
1. Diagonal identity span extensional cost is zero.
2. Composite span cost is subadditive (additive in concrete representation).
3. Identity trace work cost is zero.
4. Trace erasure preserves identity and composition.

AuthorityEffect: None.
-/

namespace CodaGtla

set_option linter.unusedVariables false

/-- Theorem 1.4a: Identity span has zero extensional cost. -/
theorem diagSpan_cost_zero (P : Presentation) : extCost (diagSpan P) = 0 := rfl

/-- Theorem 1.4b: Span pullback composition satisfies subadditive cost bound. -/
theorem compSpan_cost_subadditive {P1 P2 P3 : Presentation}
    (S1 : ComparisonSpan P1 P2) (S2 : ComparisonSpan P2 P3) :
    extCost (compSpan S1 S2) ≤ extCost S1 + extCost S2 := by
  dsimp [extCost, compSpan]
  exact Nat.le_refl _

/-- Identity trace has zero intensional work cost. -/
theorem idTrace_work_zero (P : Presentation) : traceCost (idTrace P) = 0 := rfl

/-- Erasure quotient map preserves identity. -/
theorem eraseTrace_id (P : Presentation) : eraseTrace (idTrace P) = diagSpan P := rfl

/-- Erasure quotient map commutes with composition: q(T1 . T2) = q(T1) * q(T2). -/
theorem eraseTrace_comp {P1 P2 P3 : Presentation}
    (T1 : Trace P1 P2) (T2 : Trace P2 P3) :
    eraseTrace (compTrace T1 T2) = compSpan (eraseTrace T1) (eraseTrace T2) := rfl

end CodaGtla


/-!
# CODA-GTLA T02: Master Normal Form Pipeline & Factorization (GTLA-01)

Formalizes:
1. Five-stage Master Normal Form pipeline representation.
2. Theorem: Pipeline evaluation terminates deterministically in the disjoint outcome type.
3. Theorem: Empty sieve halts at R^sharp in F_term.
4. Theorem: Licensed exact repair terminates in T_auth.
5. Theorem: Closed residual survivor terminates in T_res (Anomalon).

AuthorityEffect: None.
-/

namespace CodaGtla

set_option linter.unusedVariables false

/-- Input configuration for the Master Normal Form pipeline. -/
structure PipelineInput where
  inputId : String
  sieveNonEmpty : Bool
  refinementConsistent : Bool
  gluingSucceeded : Bool
  phi1Distance : Nat
  gamma2Distance : Nat
  licenseGranted : Bool

/-- Formal 5-stage Master Normal Form pipeline evaluator:
    Pi^sharp = tau^sharp circ_k FOC^sharp circ_k D^sharp circ_k rho^sharp circ_k R^sharp. -/
def evaluatePipeline (inp : PipelineInput) : TerminalOutcome :=
  -- Stage 1: R^sharp (Reduction & Refusal)
  if ¬ inp.sieveNonEmpty then
    TerminalOutcome.refused "Candidate sieve empty (R_empty)"
  -- Stage 2: rho^sharp & Stage 3: D^sharp
  else if ¬ (inp.refinementConsistent ∧ inp.gluingSucceeded) then
    TerminalOutcome.refused "Descent or representation failure"
  -- Stage 4: FOC^sharp & Stage 5: tau^sharp
  else if inp.gamma2Distance > 0 then
    TerminalOutcome.refused "Nonclosed defect (Gamma_2 > 0)"
  else if inp.phi1Distance = 0 then
    if inp.licenseGranted then
      TerminalOutcome.authorized inp.inputId
    else
      TerminalOutcome.refused "Non-promotion firewall: zero defect without license"
  else
    TerminalOutcome.closedResidual inp.inputId inp.phi1Distance

/-- Theorem: Empty sieve always halts at R^sharp with refusal in F_term. -/
theorem pipeline_empty_sieve_refused (inp : PipelineInput) (h : inp.sieveNonEmpty = false) :
    IsRefused (evaluatePipeline inp) := by
  dsimp [evaluatePipeline]
  rw [h]
  dsimp
  exact trivial

/-- Theorem: Licensed exact repair terminates in T_auth. -/
theorem pipeline_licensed_exact_authorized (inp : PipelineInput)
    (h_sieve : inp.sieveNonEmpty = true)
    (h_refine : inp.refinementConsistent = true)
    (h_glue : inp.gluingSucceeded = true)
    (h_gamma : inp.gamma2Distance = 0)
    (h_phi : inp.phi1Distance = 0)
    (h_lic : inp.licenseGranted = true) :
    IsAuth (evaluatePipeline inp) := by
  dsimp [evaluatePipeline]
  rw [h_sieve, h_refine, h_glue, h_gamma, h_phi, h_lic]
  dsimp
  exact trivial

/-- Theorem: Closed residual survivor terminates in T_res (Anomalon). -/
theorem pipeline_closed_residual_anomalon (inp : PipelineInput)
    (h_sieve : inp.sieveNonEmpty = true)
    (h_refine : inp.refinementConsistent = true)
    (h_glue : inp.gluingSucceeded = true)
    (h_gamma : inp.gamma2Distance = 0)
    (h_phi : inp.phi1Distance > 0) :
    IsAnomalon (evaluatePipeline inp) := by
  dsimp [evaluatePipeline]
  rw [h_sieve, h_refine, h_glue, h_gamma]
  dsimp
  split
  · next hz =>
    have h_contra : inp.phi1Distance ≠ 0 := Nat.ne_of_gt h_phi
    contradiction
  · exact trivial

end CodaGtla


/-!
# CODA-GTLA T03: Authority Firewall & Partition Disjointness (GTLA-02, FDA-04)

Formalizes:
1. Strict terminal partition disjointness:
   T_auth \cap T_res = \emptyset, T_auth \cap F_term = \emptyset, T_res \cap F_term = \emptyset.
2. Theorem 3.2: Non-Promotion Firewall Theorem:
   Zero residual evidence does NOT imply sovereign authority standing.
3. Countermodels to self-authorization (FDA-04):
   Observation collision and untrusted verifier countermodel.

AuthorityEffect: None.
-/

namespace CodaGtla

set_option linter.unusedVariables false

/-- Theorem 12.1a: Authority and Anomalon terminals are disjoint. -/
theorem auth_disjoint_anomalon (t : TerminalOutcome) : ¬ (IsAuth t ∧ IsAnomalon t) := by
  intro ⟨ha, hr⟩
  cases t <;> contradiction

/-- Theorem 12.1b: Authority and Refusal terminals are disjoint. -/
theorem auth_disjoint_refused (t : TerminalOutcome) : ¬ (IsAuth t ∧ IsRefused t) := by
  intro ⟨ha, hf⟩
  cases t <;> contradiction

/-- Theorem 12.1c: Anomalon and Refusal terminals are disjoint. -/
theorem anomalon_disjoint_refused (t : TerminalOutcome) : ¬ (IsAnomalon t ∧ IsRefused t) := by
  intro ⟨hr, hf⟩
  cases t <;> contradiction

/-- Theorem 3.2: Non-Promotion Firewall Theorem.
    Zero quotient defect without external license does NOT entail authority standing.
    Demonstrated by the existence of an unlicensed zero-defect input that lands in F_term. -/
theorem non_promotion_firewall :
    ∃ inp : PipelineInput,
      inp.phi1Distance = 0 ∧
      inp.licenseGranted = false ∧
      ¬ IsAuth (evaluatePipeline inp) ∧
      IsRefused (evaluatePipeline inp) := by
  let inp : PipelineInput := {
    inputId := "unlicensed_zero_defect",
    sieveNonEmpty := true,
    refinementConsistent := true,
    gluingSucceeded := true,
    phi1Distance := 0,
    gamma2Distance := 0,
    licenseGranted := false
  }
  refine ⟨inp, rfl, rfl, ?_, trivial⟩
  intro h
  contradiction

/-- FDA-04 Countermodel 2: Observation Collision.
    Two inputs with identical observational profiles (identical phi1 and gamma2)
    can produce distinct terminal outcomes (one authorized, one refused).
    Shows in this model that internal observation alone cannot determine authority. -/
theorem observation_collision_distinct_authority :
    ∃ inp1 inp2 : PipelineInput,
      inp1.phi1Distance = inp2.phi1Distance ∧
      inp1.gamma2Distance = inp2.gamma2Distance ∧
      IsAuth (evaluatePipeline inp1) ∧
      ¬ IsAuth (evaluatePipeline inp2) := by
  let inp1 : PipelineInput := {
    inputId := "state_licensed",
    sieveNonEmpty := true,
    refinementConsistent := true,
    gluingSucceeded := true,
    phi1Distance := 0,
    gamma2Distance := 0,
    licenseGranted := true
  }
  let inp2 : PipelineInput := {
    inputId := "state_unlicensed",
    sieveNonEmpty := true,
    refinementConsistent := true,
    gluingSucceeded := true,
    phi1Distance := 0,
    gamma2Distance := 0,
    licenseGranted := false
  }
  refine ⟨inp1, inp2, rfl, rfl, trivial, ?_⟩
  intro h
  contradiction

end CodaGtla


/-!
# Reconstruction algebra used by CODA-GTLA

There is no separate reconstruction GTLA module. Layered leftover claims
reuse `CodaReconstruction.A`: residual of an idempotent correction, kernel
placement, transport along a commuting map, and leftover classes as the
cokernel.
-/

#check Coda.A.residual_zero_iff
#print axioms Coda.A.residual_zero_iff
#check Coda.A.residual_in_kernel
#print axioms Coda.A.residual_in_kernel
#check Coda.A.residual_idempotent
#print axioms Coda.A.residual_idempotent
#check Coda.A.residual_transport
#print axioms Coda.A.residual_transport
#check Coda.A.range_fixed_iff
#print axioms Coda.A.range_fixed_iff
#check Coda.A.quotient_residual_iff
#print axioms Coda.A.quotient_residual_iff
#check Coda.A.quotient_universal
#print axioms Coda.A.quotient_universal
#check Coda.A.quotient_section
#print axioms Coda.A.quotient_section


/-!
# CODA-GTLA programme wrapper (binding only)

Re-exports kernels and reconstruction leftover algebra. Not a second theorem home.
-/

namespace CodaGtla

-- Axiom Audits
#print axioms diagSpan_cost_zero
#print axioms compSpan_cost_subadditive
#print axioms idTrace_work_zero
#print axioms eraseTrace_id
#print axioms eraseTrace_comp
#print axioms pipeline_empty_sieve_refused
#print axioms pipeline_licensed_exact_authorized
#print axioms pipeline_closed_residual_anomalon
#print axioms auth_disjoint_anomalon
#print axioms auth_disjoint_refused
#print axioms anomalon_disjoint_refused
#print axioms non_promotion_firewall
#print axioms observation_collision_distinct_authority

end CodaGtla
