import Init

set_option autoImplicit false

/-!
# AlephCore.LiftForgetUnderdetermination — UAWD Underdetermination & Lift/Forget Models

AuthorityEffect: None.
Terms (host, priced): pure Lean core (`Init` only). Zero `sorry`, zero `admit`,
zero custom axioms, zero Mathlib.

Underdetermination, minimal residual repair and the raw IR (`UAWD003`), and the
non-isomorphic lift/forget models with no upper safe equivalence (`SpkUawdSnippet`).

Consolidates verified theorems and constructive proofs from:
- `experiments/006_below_above_outside_lean/lean4/UAWD003.lean`
- `experiments/006_below_above_outside_lean/lean4/SpkUawdSnippet.lean`
- `experiments/006_below_above_outside_lean/lean4/DeterministicLocalPRBox.lean`
- `002_univ_alg_wit_diff_prompt_and_response.md` Suite B (`RR-5`, `RR-6`, `RR-8`)
- `004_univ_alg_wit_diff_prompt_and_response.md` (`A29`, `A30`)

Split 2026-12-26 from `AlephCore.«020_LiftForgetAndOperadBoundaries»` (former Parts 1–2).
See `../RENAME_LEDGER.md`.
-/

namespace AlephCore.LiftForgetUnderdetermination

/-! ## Part 1 — Underdetermination, Minimal Residual & Raw IR (`UAWD003`) -/

inductive Side : Type
  | a | b
  deriving DecidableEq, Repr

structure RelInterp where
  Obs : Type
  forget : Side → Obs → Prop
  lift : Obs → Side → Prop

def collapse : RelInterp where
  Obs := Unit
  forget := fun _ _ => True
  lift := fun _ _ => False

def split : RelInterp where
  Obs := Side
  forget := fun s o => s = o
  lift := fun o s => o = s

def kernel (I : RelInterp) (x y : Side) : Prop :=
  ∀ o : I.Obs, I.forget x o ↔ I.forget y o

def recovers (I : RelInterp) : Prop :=
  ¬ kernel I Side.a Side.b

def nonvacuous (I : RelInterp) : Prop :=
  (∃ o : I.Obs, I.forget Side.a o) ∧
  (∃ o : I.Obs, I.forget Side.b o)

theorem finite_underdetermination :
    nonvacuous collapse ∧ nonvacuous split ∧
    kernel collapse Side.a Side.b ∧ ¬ kernel split Side.a Side.b ∧
    recovers split ∧ ¬ recovers collapse := by
  refine ⟨⟨⟨(), trivial⟩, ⟨(), trivial⟩⟩, ⟨⟨.a, rfl⟩, ⟨.b, rfl⟩⟩,
    fun _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro h; cases (h .a).mp rfl
  · intro h; cases (h .a).mp rfl
  · intro h; exact h (fun _ => Iff.rfl)

def ResidualRepair (R : Type) : Prop :=
  ∃ (rho : Side → R) (read : R → Option Side),
    ∀ s, read (rho s) = some s

theorem residuals_injective {R : Type} (rho : Side → R)
    (read : R → Option Side) (h : ∀ s, read (rho s) = some s) :
    rho Side.a ≠ rho Side.b := by
  intro heq
  have ha := h Side.a
  have hb := h Side.b
  rw [heq] at ha
  have hsome : some Side.a = some Side.b := ha.symm.trans hb
  injection hsome with hab
  cases hab

theorem minimal_residual_repair :
    ResidualRepair Bool ∧ ¬ ResidualRepair Unit ∧ ¬ ResidualRepair Empty := by
  refine ⟨⟨fun s => match s with | .a => false | .b => true,
           fun b => match b with | false => some .a | true => some .b,
           fun s => by cases s <;> rfl⟩, ?_, ?_⟩
  · rintro ⟨rho, read, h⟩
    exact (residuals_injective rho read h) (Subsingleton.elim _ _)
  · rintro ⟨rho, _, _⟩
    exact Empty.elim (rho Side.a)

/-- Executable raw IR where malformed and stuck terms are representable. -/
inductive RawTerm : Type
  | cfg (s : Side)
  | pub
  | res (s : Side)
  | forget (t : RawTerm)
  | residual (t : RawTerm)
  | read (t : RawTerm)
  | stuck
  deriving DecidableEq, Repr

inductive WF : RawTerm → Prop
  | cfg (s : Side) : WF (.cfg s)
  | pub : WF .pub
  | res (s : Side) : WF (.res s)
  | forget (s : Side) : WF (.forget (.cfg s))
  | residual (s : Side) : WF (.residual (.cfg s))
  | read (s : Side) : WF (.read (.res s))

def evalRaw : RawTerm → Option RawTerm
  | .cfg s => some (.cfg s)
  | .pub => some .pub
  | .res s => some (.res s)
  | .stuck => none
  | .forget t =>
      match evalRaw t with
      | some (.cfg _) => some .pub
      | _ => none
  | .residual t =>
      match evalRaw t with
      | some (.cfg s) => some (.res s)
      | _ => none
  | .read t =>
      match evalRaw t with
      | some (.res s) => some (.cfg s)
      | _ => none

theorem raw_roundtrip (s : Side) :
    evalRaw (.read (.residual (.cfg s))) = some (.cfg s) := by
  cases s <;> rfl

theorem raw_read_pub_stuck : evalRaw (.read .pub) = none := rfl

/-! ## Part 2 — Non-Isomorphic Lift/Forget Models & No Upper Safe Equivalence (`SpkUawdSnippet`) -/

inductive Two : Type where | z0 | z1
inductive Surf : Type where | u0 | u1

structure M0Model where
  S : Type
  U : Type
  wL : S
  wR : S
  wNe : wL ≠ wR
  forget : S → U
  lift : U → S

def mSep : M0Model where
  S := Two
  U := Surf
  wL := Two.z0
  wR := Two.z1
  wNe := fun h => by cases h
  forget := fun x => match x with | .z0 => .u0 | .z1 => .u1
  lift := fun y => match y with | .u0 => .z0 | .u1 => .z1

def mCol : M0Model where
  S := Two
  U := Surf
  wL := Two.z0
  wR := Two.z1
  wNe := fun h => by cases h
  forget := fun _ => .u0
  lift := fun _ => .z0

def mSwap : M0Model where
  S := Two
  U := Surf
  wL := Two.z0
  wR := Two.z1
  wNe := fun h => by cases h
  forget := fun x => match x with | .z0 => .u0 | .z1 => .u1
  lift := fun y => match y with | .u0 => .z1 | .u1 => .z0

def Iso (A B : M0Model) : Prop :=
  ∃ (f : A.S → B.S) (fInv : B.S → A.S) (g : A.U → B.U) (gInv : B.U → A.U),
    (∀ s, fInv (f s) = s) ∧ (∀ s, f (fInv s) = s) ∧
    (∀ u, gInv (g u) = u) ∧ (∀ u, g (gInv u) = u) ∧
    ((f A.wL = B.wL ∧ f A.wR = B.wR) ∨ (f A.wL = B.wR ∧ f A.wR = B.wL)) ∧
    (∀ s, g (A.forget s) = B.forget (f s)) ∧
    (∀ u, f (A.lift u) = B.lift (g u))

theorem mSep_not_iso_mCol : ¬ Iso mSep mCol := by
  rintro ⟨f, _, g, gInv, _, _, gL, _, _, pF, _⟩
  have hcol : ∀ x : Two, mCol.forget x = Surf.u0 := fun x => by cases x <;> rfl
  have hg : g Surf.u0 = g Surf.u1 :=
    (pF Two.z0).trans ((hcol (f Two.z0)).trans ((hcol (f Two.z1)).symm.trans (pF Two.z1).symm))
  have hu : Surf.u0 = Surf.u1 :=
    (gL Surf.u0).symm.trans ((congrArg gInv hg).trans (gL Surf.u1))
  cases hu

theorem mSep_not_iso_mSwap : ¬ Iso mSep mSwap := by
  rintro ⟨f, _, _, _, _, _, _, _, _, pF, pL⟩
  have hfix : f Two.z0 = mSwap.lift (mSwap.forget (f Two.z0)) :=
    (pL Surf.u0).trans (congrArg mSwap.lift (pF Two.z0))
  have noFix : ∀ x : Two, x = mSwap.lift (mSwap.forget x) → False := by
    intro x hx
    cases x <;> cases hx
  exact noFix (f Two.z0) hfix

theorem mCol_not_iso_mSwap : ¬ Iso mCol mSwap := by
  rintro ⟨f, fInv, _, _, fL, _, _, _, _, pF, _⟩
  have hswapInj : ∀ a b : Two, mSwap.forget a = mSwap.forget b → a = b := by
    intro a b hab; cases a <;> cases b <;> cases hab <;> rfl
  have hf : f Two.z0 = f Two.z1 :=
    hswapInj _ _ ((pF Two.z0).symm.trans (pF Two.z1))
  have hz : Two.z0 = Two.z1 :=
    (fL Two.z0).symm.trans ((congrArg fInv hf).trans (fL Two.z1))
  cases hz

inductive Tri : Type where | t0 | t1 | t2

def protectedPair : Tri → Tri → Prop
  | .t0, .t2 => True
  | .t2, .t0 => True
  | _, _ => False

def eq1 : Tri → Tri → Prop
  | .t0, .t0 | .t1, .t1 | .t2, .t2 | .t0, .t1 | .t1, .t0 => True
  | _, _ => False

def eq2 : Tri → Tri → Prop
  | .t0, .t0 | .t1, .t1 | .t2, .t2 | .t1, .t2 | .t2, .t1 => True
  | _, _ => False

def IsSafe (R : Tri → Tri → Prop) : Prop :=
  ∀ x y, R x y → protectedPair x y → False

theorem no_upper_safe_eq (R : Tri → Tri → Prop)
    (hTrans : ∀ x y z, R x y → R y z → R x z)
    (h1 : ∀ x y, eq1 x y → R x y)
    (h2 : ∀ x y, eq2 x y → R x y) : ¬ IsSafe R :=
  fun hSafe => hSafe .t0 .t2 (hTrans .t0 .t1 .t2 (h1 .t0 .t1 trivial) (h2 .t1 .t2 trivial)) trivial

end AlephCore.LiftForgetUnderdetermination
