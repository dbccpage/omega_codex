import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Aleph.DiscreteDescent — Chains, Cochains, Coboundaries, Cokernels, and Residuals

AuthorityEffect: None.

Builds discrete 2-complex homology/cohomology on top of `Aleph.Obstruction`
with zero Mathlib imports (`Init` only):
* `AbGroup` — explicit Init-only coefficient group (instantiated by `Z2`).
* `Chain`, `boundary1`, `boundary2` — covariant formal chains and boundaries.
* `d0`, `d1` — contravariant coboundaries with `d1_comp_d0` (`d¹ ∘ d⁰ = 0`)
  and discrete Stokes duality (`stokes1`, `stokes2`).
* `Cokernel`, `H1` (`ker d¹ / im d⁰`), and `Residual` (non-exact cocycles).
* `kernelComplex` — exact bridge showing `Obstruction.O π need a b` iff
  `d0` is nonzero on the kernel edge `(a, b)`, and `kernelComplex_cocycle_exact_of_section`
  showing Čech `H¹ = 0` when a global section is supplied.
* `g3Loop` / `g3Filled` — formal bridge from `MinusOne.g3Verdict` to an
  unfilled-loop `Z2` residual (`H¹ ≠ 0`) vs. a filled-triangle curvature
  defect (`d¹ ω ≠ 0`).

Filing address `0.0.0.0.9` is chosen to avoid colliding with the existing
address `(0, 0, 0, 0, 5)` shared by `Refinement` and `TeachingInterface`.

Terms: `AbGroup`, `Complex2`, and any supplied `Report`, `Demand`, or section.
-/

set_option autoImplicit false

namespace Aleph.DiscreteDescent

universe u v w r

/-! ## 1. Coefficient Group (Init-only) -/

structure AbGroup : Type (u + 1) where
  A            : Type u
  zero         : A
  add          : A → A → A
  neg          : A → A
  add_assoc    : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add     : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm     : ∀ x y, add x y = add y x

namespace AbGroup

def sub (G : AbGroup.{u}) (x y : G.A) : G.A := G.add x (G.neg y)

theorem add_zero (G : AbGroup.{u}) (x : G.A) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem add_right_neg (G : AbGroup.{u}) (x : G.A) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem sub_self (G : AbGroup.{u}) (x : G.A) : G.sub x x = G.zero :=
  G.add_right_neg x

theorem eq_of_sub_eq_zero (G : AbGroup.{u}) {x y : G.A} (h : G.sub x y = G.zero) : x = y := by
  calc x = G.add x G.zero := (G.add_zero x).symm
    _ = G.add x (G.add (G.neg y) y) := by rw [G.add_left_neg]
    _ = G.add (G.add x (G.neg y)) y := (G.add_assoc x (G.neg y) y).symm
    _ = G.add G.zero y := by rw [show G.add x (G.neg y) = G.zero from h]
    _ = y := G.zero_add y

theorem sub_eq_zero_iff (G : AbGroup.{u}) (x y : G.A) : G.sub x y = G.zero ↔ x = y :=
  ⟨G.eq_of_sub_eq_zero, fun h => h ▸ G.sub_self x⟩

theorem eq_neg_of_add_eq_zero (G : AbGroup.{u}) {a b : G.A} (h : G.add a b = G.zero) :
    a = G.neg b := by
  calc a = G.add a G.zero := (G.add_zero a).symm
    _ = G.add a (G.add b (G.neg b)) := by rw [G.add_right_neg]
    _ = G.add (G.add a b) (G.neg b) := (G.add_assoc a b (G.neg b)).symm
    _ = G.add G.zero (G.neg b) := by rw [h]
    _ = G.neg b := G.zero_add (G.neg b)

theorem neg_zero (G : AbGroup.{u}) : G.neg G.zero = G.zero :=
  (G.eq_neg_of_add_eq_zero (G.zero_add G.zero)).symm

theorem neg_neg (G : AbGroup.{u}) (x : G.A) : G.neg (G.neg x) = x :=
  (G.eq_neg_of_add_eq_zero (G.add_right_neg x)).symm

theorem neg_add (G : AbGroup.{u}) (x y : G.A) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  refine (G.eq_neg_of_add_eq_zero ?_).symm
  calc G.add (G.add (G.neg x) (G.neg y)) (G.add x y)
      = G.add (G.neg x) (G.add (G.neg y) (G.add x y)) := G.add_assoc _ _ _
    _ = G.add (G.neg x) (G.add (G.neg y) (G.add y x)) := by rw [G.add_comm x y]
    _ = G.add (G.neg x) (G.add (G.add (G.neg y) y) x) := by rw [← G.add_assoc (G.neg y) y x]
    _ = G.add (G.neg x) (G.add G.zero x) := by rw [G.add_left_neg]
    _ = G.add (G.neg x) x := by rw [G.zero_add]
    _ = G.zero := G.add_left_neg x

theorem neg_sub (G : AbGroup.{u}) (x y : G.A) :
    G.neg (G.sub x y) = G.add (G.neg x) y := by
  unfold sub
  rw [G.neg_add, G.neg_neg]

theorem neg_sub_swap (G : AbGroup.{u}) (x y : G.A) :
    G.neg (G.sub x y) = G.sub y x := by
  rw [G.neg_sub, G.add_comm]
  rfl

theorem add_add_add_comm (G : AbGroup.{u}) (a b c d : G.A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  calc G.add (G.add a b) (G.add c d)
      = G.add a (G.add b (G.add c d)) := G.add_assoc a b _
    _ = G.add a (G.add (G.add b c) d) := by rw [← G.add_assoc b c d]
    _ = G.add a (G.add (G.add c b) d) := by rw [G.add_comm b c]
    _ = G.add a (G.add c (G.add b d)) := by rw [G.add_assoc c b d]
    _ = G.add (G.add a c) (G.add b d) := (G.add_assoc a c _).symm

theorem sub_add_sub_cancel (G : AbGroup.{u}) (x y z : G.A) :
    G.add (G.sub x y) (G.sub y z) = G.sub x z := by
  unfold sub
  calc G.add (G.add x (G.neg y)) (G.add y (G.neg z))
      = G.add x (G.add (G.neg y) (G.add y (G.neg z))) := G.add_assoc _ _ _
    _ = G.add x (G.add (G.add (G.neg y) y) (G.neg z)) := by rw [← G.add_assoc (G.neg y) y (G.neg z)]
    _ = G.add x (G.add G.zero (G.neg z)) := by rw [G.add_left_neg]
    _ = G.add x (G.neg z) := by rw [G.zero_add]

theorem telescope (G : AbGroup.{u}) (x y z : G.A) :
    G.sub (G.add (G.sub y x) (G.sub z y)) (G.sub z x) = G.zero := by
  rw [G.add_comm (G.sub y x) (G.sub z y), G.sub_add_sub_cancel, G.sub_self]

/-- Minimal 2-element coefficient group (`Bool` under XOR). -/
def Z2 : AbGroup.{0} where
  A            := Bool
  zero         := false
  add          := fun x y => x != y
  neg          := id
  add_assoc    := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  zero_add     := fun x => by cases x <;> rfl
  add_left_neg := fun x => by cases x <;> rfl
  add_comm     := fun x y => by cases x <;> cases y <;> rfl

def act (G : AbGroup.{u}) : Bool → G.A → G.A
  | true, x => x
  | false, x => G.neg x

end AbGroup

/-! ## 2. Discrete 2-Complex, Chains, Boundaries, Cochains, Coboundaries -/

/-- A discrete 2-dimensional cell complex: vertices `V`, oriented edges `E`,
    and oriented triangular faces `F` with boundary `e01 + e12 - e02`. -/
structure Complex2 where
  V          : Type u
  E          : Type v
  F          : Type w
  src        : E → V
  dst        : E → V
  e01        : F → E
  e12        : F → E
  e02        : F → E
  face_src01 : ∀ f, src (e01 f) = src (e02 f)
  face_mid   : ∀ f, dst (e01 f) = src (e12 f)
  face_dst12 : ∀ f, dst (e12 f) = dst (e02 f)

inductive Sign where
  | pos
  | neg
  deriving DecidableEq, Repr

def Sign.flip : Sign → Sign
  | .pos => .neg
  | .neg => .pos

def Sign.toBool : Sign → Bool
  | .pos => true
  | .neg => false

/-- Covariant formal chain: a finite signed list of cells. -/
abbrev Chain (C : Type u) : Type u := List (Sign × C)

/-- Contravariant cochain: a readout assigning group values to cells. -/
abbrev Cochain (C : Type v) (G : AbGroup.{u}) : Type (max u v) := C → G.A

/-- Natural pairing `⟨φ, c⟩` evaluating a cochain on a chain. -/
def pair (G : AbGroup.{u}) {C : Type v} (φ : Cochain C G) : Chain C → G.A
  | []           => G.zero
  | (s, x) :: xs => G.add (G.act s.toBool (φ x)) (pair G φ xs)

/-- Boundary operator `∂₁ : C₁ → C₀`, sending an oriented edge `e` to `dst e - src e`. -/
def boundary1 (K : Complex2.{u, v, w}) : Chain K.E → Chain K.V
  | []           => []
  | (s, e) :: es => (s, K.dst e) :: (s.flip, K.src e) :: boundary1 K es

/-- Boundary operator `∂₂ : C₂ → C₁`, sending a face `f` to `e01 + e12 - e02`. -/
def boundary2 (K : Complex2.{u, v, w}) : Chain K.F → Chain K.E
  | []           => []
  | (s, f) :: fs => (s, K.e01 f) :: (s, K.e12 f) :: (s.flip, K.e02 f) :: boundary2 K fs

/-- Coboundary `d⁰ : C⁰ → C¹`, measuring edge-wise difference `φ(dst e) - φ(src e)`. -/
def d0 (G : AbGroup.{u}) (K : Complex2.{v, w, r}) (φ : Cochain K.V G) : Cochain K.E G :=
  fun e => G.sub (φ (K.dst e)) (φ (K.src e))

/-- Coboundary `d¹ : C¹ → C²`, measuring face-wise gluing defect `ω(e01) + ω(e12) - ω(e02)`. -/
def d1 (G : AbGroup.{u}) (K : Complex2.{v, w, r}) (ω : Cochain K.E G) : Cochain K.F G :=
  fun f => G.sub (G.add (ω (K.e01 f)) (ω (K.e12 f))) (ω (K.e02 f))

/-- Cochain complex identity: `d¹ ∘ d⁰ = 0` (every coboundary is a cocycle). -/
theorem d1_comp_d0 (G : AbGroup.{u}) (K : Complex2.{v, w, r})
    (φ : Cochain K.V G) (f : K.F) :
    d1 G K (d0 G K φ) f = G.zero := by
  unfold d1 d0
  rw [K.face_src01 f, K.face_mid f, K.face_dst12 f]
  exact G.telescope (φ (K.src (K.e02 f))) (φ (K.src (K.e12 f))) (φ (K.dst (K.e02 f)))

/-- Discrete Stokes theorem in degree 0: `⟨d⁰ φ, c⟩ = ⟨φ, ∂₁ c⟩`. -/
theorem stokes1 (G : AbGroup.{u}) (K : Complex2.{v, w, r})
    (φ : Cochain K.V G) (c : Chain K.E) :
    pair G (d0 G K φ) c = pair G φ (boundary1 K c) := by
  induction c with
  | nil => rfl
  | cons se es ih =>
    rcases se with ⟨s, e⟩
    cases s with
    | pos =>
      dsimp [pair, boundary1, Sign.flip, Sign.toBool, AbGroup.act, d0, AbGroup.sub]
      rw [ih, G.add_assoc]
    | neg =>
      dsimp [pair, boundary1, Sign.flip, Sign.toBool, AbGroup.act, d0]
      rw [ih, G.neg_sub, G.add_assoc]

/-- Discrete Stokes theorem in degree 1: `⟨d¹ ω, c⟩ = ⟨ω, ∂₂ c⟩`. -/
theorem stokes2 (G : AbGroup.{u}) (K : Complex2.{v, w, r})
    (ω : Cochain K.E G) (c : Chain K.F) :
    pair G (d1 G K ω) c = pair G ω (boundary2 K c) := by
  induction c with
  | nil => rfl
  | cons sf fs ih =>
    rcases sf with ⟨s, f⟩
    cases s with
    | pos =>
      dsimp [pair, boundary2, Sign.flip, Sign.toBool, AbGroup.act, d1, AbGroup.sub]
      rw [ih, G.add_assoc, G.add_assoc]
    | neg =>
      dsimp [pair, boundary2, Sign.flip, Sign.toBool, AbGroup.act, d1]
      rw [ih, G.neg_sub, G.neg_add, G.add_assoc, G.add_assoc]

/-- Weak `∂₁ ∘ ∂₂ = 0`: every 0-cochain vanishes on the boundary of a boundary. -/
theorem boundary_sq_zero_paired (G : AbGroup.{u}) (K : Complex2.{v, w, r})
    (φ : Cochain K.V G) (c : Chain K.F) :
    pair G φ (boundary1 K (boundary2 K c)) = G.zero := by
  rw [← stokes1, ← stokes2]
  induction c with
  | nil => rfl
  | cons sf fs ih =>
    rcases sf with ⟨s, f⟩
    dsimp [pair]
    rw [d1_comp_d0, ih]
    cases s with
    | pos => exact G.zero_add G.zero
    | neg =>
      dsimp [Sign.toBool, AbGroup.act]
      rw [G.neg_zero, G.zero_add]

/-! ## 3. Image (`IsCoboundary`), Kernel (`IsCocycle`), Cokernel, and `H¹` -/

/-- Image of `d⁰`: a 1-cochain explained globally by a 0-cochain. -/
def IsCoboundary (G : AbGroup.{u}) (K : Complex2.{v, w, r}) (ω : Cochain K.E G) : Prop :=
  ∃ φ : Cochain K.V G, ∀ e, d0 G K φ e = ω e

/-- Kernel of `d¹`: a 1-cochain whose gluing defect vanishes on every face. -/
def IsCocycle (G : AbGroup.{u}) (K : Complex2.{v, w, r}) (ω : Cochain K.E G) : Prop :=
  ∀ f, d1 G K ω f = G.zero

/-- Two 1-cochains represent the same class in `coker d⁰` when their difference is in `im d⁰`. -/
def Cohomologous (G : AbGroup.{u}) (K : Complex2.{v, w, r}) (ω₁ ω₂ : Cochain K.E G) : Prop :=
  IsCoboundary G K (fun e => G.sub (ω₁ e) (ω₂ e))

theorem d0_neg (G : AbGroup.{u}) (K : Complex2.{v, w, r}) (φ : Cochain K.V G) (e : K.E) :
    d0 G K (fun v => G.neg (φ v)) e = G.neg (d0 G K φ e) := by
  unfold d0 AbGroup.sub
  rw [G.neg_add]

theorem d0_add (G : AbGroup.{u}) (K : Complex2.{v, w, r})
    (φ₁ φ₂ : Cochain K.V G) (e : K.E) :
    d0 G K (fun v => G.add (φ₁ v) (φ₂ v)) e = G.add (d0 G K φ₁ e) (d0 G K φ₂ e) := by
  unfold d0 AbGroup.sub
  rw [G.neg_add]
  exact G.add_add_add_comm _ _ _ _

theorem cohomologous_equiv (G : AbGroup.{u}) (K : Complex2.{v, w, r}) :
    Equivalence (Cohomologous G K) where
  refl _ := ⟨fun _ => G.zero, fun _ => by dsimp only [d0]; rw [G.sub_self, G.sub_self]⟩
  symm := fun ⟨φ, hφ⟩ =>
    ⟨fun v => G.neg (φ v), fun e => by rw [d0_neg, hφ e, G.neg_sub_swap]⟩
  trans := fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ =>
    ⟨fun v => G.add (φ₁ v) (φ₂ v), fun e => by rw [d0_add, h₁ e, h₂ e, G.sub_add_sub_cancel]⟩

def cohomologousSetoid (G : AbGroup.{u}) (K : Complex2.{v, w, r}) : Setoid (Cochain K.E G) where
  r     := Cohomologous G K
  iseqv := cohomologous_equiv G K

/-- Cokernel of `d⁰`: `C¹ / im(d⁰)`. -/
abbrev Cokernel (G : AbGroup.{u}) (K : Complex2.{v, w, r}) :=
  Quotient (cohomologousSetoid G K)

/-- A 1-cochain vanishes in `coker d⁰` iff it is a coboundary (`im d⁰`). -/
theorem cokernel_eq_zero_iff (G : AbGroup.{u}) (K : Complex2.{v, w, r}) (ω : Cochain K.E G) :
    Quotient.mk (cohomologousSetoid G K) ω =
    Quotient.mk (cohomologousSetoid G K) (fun _ => G.zero) ↔
    IsCoboundary G K ω := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := Quotient.exact h
    refine ⟨φ, fun e => ?_⟩
    have he := hφ e
    dsimp only [AbGroup.sub] at he
    rw [G.neg_zero, G.add_zero] at he
    exact he
  · rintro ⟨φ, hφ⟩
    apply Quotient.sound
    refine ⟨φ, fun e => ?_⟩
    dsimp only [AbGroup.sub]
    rw [G.neg_zero, G.add_zero]
    exact hφ e

/-- Non-vanishing first cohomology residual: locally consistent (`ker d¹`),
    yet not globally exact (`∉ im d⁰`). -/
def Residual (G : AbGroup.{u}) (K : Complex2.{v, w, r}) (ω : Cochain K.E G) : Prop :=
  IsCocycle G K ω ∧ ¬ IsCoboundary G K ω

/-- Subtype of 1-cocycles `ker d¹`. -/
abbrev Cocycle (G : AbGroup.{u}) (K : Complex2.{v, w, r}) :=
  { ω : Cochain K.E G // IsCocycle G K ω }

/-- The zero 1-cocycle. -/
def zeroCocycle (G : AbGroup.{u}) (K : Complex2.{v, w, r}) : Cocycle G K :=
  ⟨fun _ => G.zero, fun _ => by unfold d1 AbGroup.sub; rw [G.zero_add, G.neg_zero, G.zero_add]⟩

def cocycleCohomologousSetoid (G : AbGroup.{u}) (K : Complex2.{v, w, r}) :
    Setoid (Cocycle G K) where
  r ω₁ ω₂ := Cohomologous G K ω₁.1 ω₂.1
  iseqv := {
    refl := fun ω => (cohomologous_equiv G K).refl ω.1
    symm := fun h => (cohomologous_equiv G K).symm h
    trans := fun h₁ h₂ => (cohomologous_equiv G K).trans h₁ h₂
  }

/-- First cohomology group (carrier): `H¹(K; G) := ker(d¹) / im(d⁰)`. -/
abbrev H1 (G : AbGroup.{u}) (K : Complex2.{v, w, r}) :=
  Quotient (cocycleCohomologousSetoid G K)

/-- A 1-cocycle represents `0 ∈ H¹(K; G)` iff it is a coboundary. -/
theorem H1_eq_zero_iff_isCoboundary (G : AbGroup.{u}) (K : Complex2.{v, w, r})
    (ω : Cocycle G K) :
    Quotient.mk (cocycleCohomologousSetoid G K) ω =
    Quotient.mk (cocycleCohomologousSetoid G K) (zeroCocycle G K) ↔
    IsCoboundary G K ω.1 := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := Quotient.exact h
    refine ⟨φ, fun e => ?_⟩
    have he := hφ e
    change d0 G K φ e = G.sub (ω.1 e) G.zero at he
    unfold AbGroup.sub at he
    rw [G.neg_zero, G.add_zero] at he
    exact he
  · rintro ⟨φ, hφ⟩
    apply Quotient.sound
    refine ⟨φ, fun e => ?_⟩
    change d0 G K φ e = G.sub (ω.1 e) G.zero
    unfold AbGroup.sub
    rw [G.neg_zero, G.add_zero]
    exact hφ e

/-- A 1-cocycle is a `Residual` iff its class in `H¹(K; G)` is nonzero. -/
theorem residual_iff_nonzero_H1 (G : AbGroup.{u}) (K : Complex2.{v, w, r})
    (ω : Cocycle G K) :
    Residual G K ω.1 ↔
    Quotient.mk (cocycleCohomologousSetoid G K) ω ≠
    Quotient.mk (cocycleCohomologousSetoid G K) (zeroCocycle G K) := by
  constructor
  · rintro ⟨_, hne⟩ hz
    exact hne ((H1_eq_zero_iff_isCoboundary G K ω).mp hz)
  · intro hnz
    exact ⟨ω.2, fun hcob => hnz ((H1_eq_zero_iff_isCoboundary G K ω).mpr hcob)⟩

/-! ## 4. Exact Bridge to `Aleph.Obstruction` -/

/-- The Čech nerve (up to degree 2) of a single report `π : X → R`:
    edges are kernel pairs `(a, b)` with `π a = π b`. -/
def kernelComplex {X : Type u} {R : Type v} (π : Aleph.Report.Report X R) :
    Complex2.{u, u, u} where
  V          := X
  E          := { p : X × X // π p.1 = π p.2 }
  F          := { t : X × X × X // π t.1 = π t.2.1 ∧ π t.2.1 = π t.2.2 }
  src        := fun e => e.1.1
  dst        := fun e => e.1.2
  e01        := fun t => ⟨(t.1.1, t.1.2.1), t.2.1⟩
  e12        := fun t => ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
  e02        := fun t => ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩
  face_src01 := fun _ => rfl
  face_mid   := fun _ => rfl
  face_dst12 := fun _ => rfl

/-- `Aleph.Obstruction.O π need a b` holds iff `d⁰ need` is nonzero on the kernel edge `(a, b)`. -/
theorem obstructionO_iff_d0_nonzero
    {X : Type u} {R : Type v} (G : AbGroup.{w})
    (π : Aleph.Report.Report X R) (need : Aleph.Report.Demand X G.A) (a b : X) :
    Aleph.Obstruction.O π need a b ↔
    ∃ h : π a = π b, d0 G (kernelComplex π) need ⟨(a, b), h⟩ ≠ G.zero := by
  constructor
  · rintro ⟨hab, hne⟩
    exact ⟨hab, fun hz => hne ((G.sub_eq_zero_iff (need b) (need a)).mp hz).symm⟩
  · rintro ⟨hab, hnz⟩
    exact ⟨hab, fun heq => hnz ((G.sub_eq_zero_iff (need b) (need a)).mpr heq.symm)⟩

/-- A demand is in `ker d⁰` on the report-kernel complex iff it is constant on report fibers. -/
theorem d0_kernelComplex_zero_iff_fiber_constant
    {X : Type u} {R : Type v} (G : AbGroup.{w})
    (π : Aleph.Report.Report X R) (need : Aleph.Report.Demand X G.A) :
    (∀ e, d0 G (kernelComplex π) need e = G.zero) ↔
    (∀ a b, π a = π b → need a = need b) := by
  constructor
  · intro h a b hab
    exact ((G.sub_eq_zero_iff (need b) (need a)).mp (h ⟨(a, b), hab⟩)).symm
  · intro h e
    exact (G.sub_eq_zero_iff (need e.1.2) (need e.1.1)).mpr (h e.1.1 e.1.2 e.2).symm

/-- Direct descent theorem: `need ∈ ker d⁰` iff `need` descends to `RealizedReportFiber π`. -/
theorem d0_kernelComplex_zero_iff_realized_decode
    {X : Type u} {R : Type v} (G : AbGroup.{w})
    (π : Aleph.Report.Report X R) (need : Aleph.Report.Demand X G.A) :
    (∀ e, d0 G (kernelComplex π) need e = G.zero) ↔
    (∃ decode : Aleph.Obstruction.RealizedReportFiber π → G.A,
      ∀ a, decode (Quotient.mk (Aleph.Obstruction.ReportKernel π) a) = need a) :=
  (d0_kernelComplex_zero_iff_fiber_constant G π need).trans
    (Aleph.Obstruction.realized_fiber_decode_iff π need).symm

/-- Čech vanishing with a section: if `s : R → X` satisfies `∀ r, π (s r) = r`,
    then every 1-cocycle on `kernelComplex π` is a coboundary (`H¹ = 0`). -/
theorem kernelComplex_cocycle_exact_of_section
    {X : Type u} {R : Type v} (G : AbGroup.{w})
    (π : Aleph.Report.Report X R) (s : R → X) (hs : ∀ r, π (s r) = r)
    (ω : Cochain (kernelComplex π).E G) (hcoc : IsCocycle G (kernelComplex π) ω) :
    IsCoboundary G (kernelComplex π) ω := by
  let φ : Cochain X G := fun x => ω ⟨(s (π x), x), hs (π x)⟩
  refine ⟨φ, fun e => ?_⟩
  rcases e with ⟨⟨a, b⟩, hab⟩
  have hface := hcoc ⟨(s (π a), a, b), hs (π a), hab⟩
  unfold d1 at hface
  have heq : G.add (ω ⟨(s (π a), a), hs (π a)⟩) (ω ⟨(a, b), hab⟩) =
      ω ⟨(s (π a), b), (hs (π a)).trans hab⟩ :=
    G.eq_of_sub_eq_zero hface
  have hφb : φ b = ω ⟨(s (π a), b), (hs (π a)).trans hab⟩ := by
    dsimp [φ]
    congr 1
    exact Subtype.ext (Prod.ext (congrArg s hab.symm) rfl)
  change G.sub (φ b) (φ a) = ω ⟨(a, b), hab⟩
  rw [hφb]
  dsimp [φ]
  rw [← heq]
  unfold AbGroup.sub
  calc G.add (G.add (ω ⟨(s (π a), a), hs (π a)⟩) (ω ⟨(a, b), hab⟩))
          (G.neg (ω ⟨(s (π a), a), hs (π a)⟩))
      = G.add (ω ⟨(s (π a), a), hs (π a)⟩)
          (G.add (ω ⟨(a, b), hab⟩) (G.neg (ω ⟨(s (π a), a), hs (π a)⟩))) :=
        G.add_assoc _ _ _
    _ = G.add (ω ⟨(s (π a), a), hs (π a)⟩)
          (G.add (G.neg (ω ⟨(s (π a), a), hs (π a)⟩)) (ω ⟨(a, b), hab⟩)) := by
        rw [G.add_comm (ω ⟨(a, b), hab⟩)]
    _ = G.add (G.add (ω ⟨(s (π a), a), hs (π a)⟩) (G.neg (ω ⟨(s (π a), a), hs (π a)⟩)))
          (ω ⟨(a, b), hab⟩) :=
        (G.add_assoc _ _ _).symm
    _ = G.add G.zero (ω ⟨(a, b), hab⟩) := by rw [G.add_right_neg]
    _ = ω ⟨(a, b), hab⟩ := G.zero_add _

/-! ## 5. Finite Witness: `MinusOne.g3System` as a `Z2` Residual (`H¹ ≠ 0`) vs. Curvature (`d¹ ≠ 0`) -/

inductive G3V where | v0 | v1 | v2 deriving DecidableEq, Repr
inductive G3E where | e01 | e12 | e02 deriving DecidableEq, Repr

def g3Src : G3E → G3V | .e01 => .v0 | .e12 => .v1 | .e02 => .v0
def g3Dst : G3E → G3V | .e01 => .v1 | .e12 => .v2 | .e02 => .v2

/-- Unfilled 3-cycle: models 3 overlapping local reports with no global 2-cell witness. -/
def g3Loop : Complex2.{0, 0, 0} where
  V := G3V
  E := G3E
  F := Empty
  src := g3Src
  dst := g3Dst
  e01 := fun f => nomatch f
  e12 := fun f => nomatch f
  e02 := fun f => nomatch f
  face_src01 := fun f => nomatch f
  face_mid   := fun f => nomatch f
  face_dst12 := fun f => nomatch f

/-- Filled triangle: adding a 2-cell turns the loop residual into a `d¹` curvature witness. -/
def g3Filled : Complex2.{0, 0, 0} where
  V := G3V
  E := G3E
  F := Unit
  src := g3Src
  dst := g3Dst
  e01 := fun _ => .e01
  e12 := fun _ => .e12
  e02 := fun _ => .e02
  face_src01 := fun _ => rfl
  face_mid   := fun _ => rfl
  face_dst12 := fun _ => rfl

/-- The `g3System` mismatch (`0–1` miss, `1–2` miss, `0–2` hit) as a `Z2` 1-cochain. -/
def g3Defect : Cochain G3E AbGroup.Z2
  | .e01 => false
  | .e12 => false
  | .e02 => true

/-- Polarity encoding into `Z2`: `.miss ↦ false`, `.hit ↦ true`. -/
def polarityToZ2 : Aleph.MinusOne.Polarity → Bool
  | .miss => false
  | .hit  => true

/-- Map each `MinusOne.G3Tok` edge token to its corresponding edge in `G3E`. -/
def g3TokToE : Aleph.MinusOne.G3Tok → G3E
  | .t01 => .e01
  | .t12 => .e12
  | .t02 => .e02

/-- Exact bridge from `MinusOne.g3Verdict` to `g3Defect`. -/
theorem g3Verdict_matches_g3Defect (t : Aleph.MinusOne.G3Tok) :
    polarityToZ2 (Aleph.MinusOne.g3Verdict t) = g3Defect (g3TokToE t) := by
  cases t <;> rfl

/-- On the unfilled loop, `g3Defect` is a nonzero cohomology residual (`H¹ ≠ 0`). -/
theorem g3Loop_has_residual : Residual AbGroup.Z2 g3Loop g3Defect := by
  refine ⟨(fun f => nomatch f), ?_⟩
  rintro ⟨φ, hφ⟩
  have h01 := hφ .e01
  have h12 := hφ .e12
  have h02 := hφ .e02
  dsimp [d0, AbGroup.Z2, AbGroup.sub, g3Loop, g3Src, g3Dst, g3Defect] at h01 h12 h02
  revert h01 h12 h02
  cases φ .v0 <;> cases φ .v1 <;> cases φ .v2 <;>
    intro h01 h12 h02 <;>
    first | exact Bool.noConfusion h01 | exact Bool.noConfusion h12 | exact Bool.noConfusion h02 |
      exact Bool.noConfusion (h12.symm.trans h02) |
      simp [id] at h01 h12 h02

/-- The class of `g3Defect` in `H¹(g3Loop; Z2)` is nonzero. -/
theorem g3Loop_H1_nonzero :
    Quotient.mk (cocycleCohomologousSetoid AbGroup.Z2 g3Loop)
      ⟨g3Defect, g3Loop_has_residual.1⟩ ≠
    Quotient.mk (cocycleCohomologousSetoid AbGroup.Z2 g3Loop)
      (zeroCocycle AbGroup.Z2 g3Loop) :=
  (residual_iff_nonzero_H1 AbGroup.Z2 g3Loop ⟨g3Defect, g3Loop_has_residual.1⟩).mp
    g3Loop_has_residual

/-- On the filled triangle, `d¹ g3Defect () = true ≠ false`: the defect is not a cocycle. -/
theorem g3Filled_defect_not_cocycle : ¬ IsCocycle AbGroup.Z2 g3Filled g3Defect := by
  intro h
  have hf := h ()
  cases hf

/-! ## Public theorem axiom census -/

#print axioms AbGroup.add_zero
#print axioms AbGroup.add_right_neg
#print axioms AbGroup.sub_self
#print axioms AbGroup.eq_of_sub_eq_zero
#print axioms AbGroup.sub_eq_zero_iff
#print axioms AbGroup.eq_neg_of_add_eq_zero
#print axioms AbGroup.neg_zero
#print axioms AbGroup.neg_neg
#print axioms AbGroup.neg_add
#print axioms AbGroup.neg_sub
#print axioms AbGroup.neg_sub_swap
#print axioms AbGroup.add_add_add_comm
#print axioms AbGroup.sub_add_sub_cancel
#print axioms AbGroup.telescope
#print axioms d1_comp_d0
#print axioms stokes1
#print axioms stokes2
#print axioms boundary_sq_zero_paired
#print axioms d0_neg
#print axioms d0_add
#print axioms cohomologous_equiv
#print axioms cokernel_eq_zero_iff
#print axioms H1_eq_zero_iff_isCoboundary
#print axioms residual_iff_nonzero_H1
#print axioms obstructionO_iff_d0_nonzero
#print axioms d0_kernelComplex_zero_iff_fiber_constant
#print axioms d0_kernelComplex_zero_iff_realized_decode
#print axioms kernelComplex_cocycle_exact_of_section
#print axioms g3Verdict_matches_g3Defect
#print axioms g3Loop_has_residual
#print axioms g3Loop_H1_nonzero
#print axioms g3Filled_defect_not_cocycle

end Aleph.DiscreteDescent
