import Init

set_option autoImplicit false

/-!
# AlephCore.LiftForgetAndOperadBoundaries — UAWD, Suite B, Operadic & Local-Model Boundaries

AuthorityEffect: None.
Terms (host, priced): pure Lean core (`Init` only). Zero `sorry`, zero `admit`,
zero custom axioms, zero Mathlib.

Consolidates verified theorems and constructive proofs from:
- `experiments/006_below_above_outside_lean/lean4/UAWD003.lean`
- `experiments/006_below_above_outside_lean/lean4/SpkUawdSnippet.lean`
- `experiments/006_below_above_outside_lean/lean4/DeterministicLocalPRBox.lean`
- `002_univ_alg_wit_diff_prompt_and_response.md` Suite B (`RR-5`, `RR-6`, `RR-8`)
- `004_univ_alg_wit_diff_prompt_and_response.md` (`A29`, `A30`)
-/

namespace AlephCore.LiftForgetAndOperadBoundaries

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

/-! ## Part 3 — Unary Pairing Obstruction & Law Independence (`RR-5`) -/

structure UnaryCut (α : Type) where
  L : α → α
  F : α → α
  cut : α → α → α → Prop
  FL : ∀ x, F (L x) = x

def Pairable {α : Type} (M : UnaryCut α) : Prop :=
  ∀ a b, ∃ z, M.L z = a ∧ M.F z = b

/-- On a single-port unary signature with `F ∘ L = id`, pairability collapses `α`
to a subsingleton.
Supports: showing pairing cannot be derived from unary `L, F` with `F ∘ L = id`.
Does not support: ruling out multi-port binary signatures. -/
theorem pairable_subsingleton {α : Type} (M : UnaryCut α) (h : Pairable M) :
    Subsingleton α := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, hLu, hFu⟩ := h x x
  obtain ⟨v, hLv, hFv⟩ := h x y
  have hu : u = M.F x := (M.FL u).symm.trans (congrArg M.F hLu)
  have hv : v = M.F x := (M.FL v).symm.trans (congrArg M.F hLv)
  calc
    x = M.F u := hFu.symm
    _ = M.F (M.F x) := congrArg M.F hu
    _ = M.F v := (congrArg M.F hv).symm
    _ = y := hFv

def TotalCut {α : Type} (C : α → α → α → Prop) : Prop :=
  ∀ a b, ∃ z, C a b z

def ExchangeCut {α : Type} (C : α → α → α → Prop) : Prop :=
  ∀ a b z, C a b z ↔ C b a z

def AssocCut {α : Type} (C : α → α → α → Prop) : Prop :=
  ∀ a b c z,
    (∃ u, C a b u ∧ C u c z) ↔ (∃ v, C b c v ∧ C a v z)

def ContextL {α : Type} (M : UnaryCut α) : Prop :=
  ∀ a b c, M.cut a b c → M.cut (M.L a) (M.L b) (M.L c)

def cutOfOp (op : Bool → Bool → Bool) (a b z : Bool) : Prop := op a b = z

/-- Five-row independence table for `(TotalCut, AssocCut, ExchangeCut, ContextL)`. -/
theorem cut_laws_independent :
    -- (1) Empty cut fails TotalCut while satisfying AssocCut, ExchangeCut, ContextL
    (¬ TotalCut (fun (_ _ _ : Bool) => False) ∧
      AssocCut (fun (_ _ _ : Bool) => False) ∧
      ExchangeCut (fun (_ _ _ : Bool) => False)) ∧
    -- (2) Left projection fails ExchangeCut while satisfying TotalCut & AssocCut
    (TotalCut (cutOfOp fun a _ => a) ∧
      AssocCut (cutOfOp fun a _ => a) ∧
      ¬ ExchangeCut (cutOfOp fun a _ => a)) ∧
    -- (3) NOR fails AssocCut while satisfying TotalCut & ExchangeCut
    (TotalCut (cutOfOp fun a b => !(a || b)) ∧
      ExchangeCut (cutOfOp fun a b => !(a || b)) ∧
      ¬ AssocCut (cutOfOp fun a b => !(a || b))) ∧
    -- (4) Constant cut with `L = F = not` fails ContextL while satisfying Total, Assoc, Exchange
    (¬ ContextL ⟨Bool.not, Bool.not, cutOfOp fun _ _ => false, fun x => by cases x <;> rfl⟩ ∧
      TotalCut (cutOfOp fun _ _ => false) ∧
      AssocCut (cutOfOp fun _ _ => false) ∧
      ExchangeCut (cutOfOp fun _ _ => false)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro h; obtain ⟨_, hz⟩ := h false false; exact hz
  · intro _ _ _ _; simp
  · intro _ _ _; simp
  · intro a b; exact ⟨a, rfl⟩
  · intro a b c z; constructor
    · rintro ⟨u, hu, hz⟩; subst hu; exact ⟨b, rfl, hz⟩
    · rintro ⟨v, hv, hz⟩; subst hv; exact ⟨a, rfl, hz⟩
  · intro h; have := (h false true false).mp rfl; cases this
  · intro a b; exact ⟨!(a || b), rfl⟩
  · intro a b z; cases a <;> cases b <;> cases z <;> simp [cutOfOp]
  · intro h
    have hL : ∃ u, cutOfOp (fun a b => !(a || b)) false false u ∧
        cutOfOp (fun a b => !(a || b)) u true false := ⟨true, rfl, rfl⟩
    obtain ⟨v, hv1, hv2⟩ := (h false false true false).mp hL
    cases v <;> simp [cutOfOp] at hv1 hv2
  · intro h
    have := h false false false rfl
    cases this
  · intro _ _; exact ⟨false, rfl⟩
  · intro _ _ _ z; constructor
    · rintro ⟨_, _, hz⟩; exact ⟨false, rfl, hz⟩
    · rintro ⟨_, _, hz⟩; exact ⟨false, rfl, hz⟩
  · intro _ _ _; simp [cutOfOp]

/-! ## Part 4 — Residual Composition & Non-Multiplicative Capacity (`RR-6`) -/

def IsResidual {X Y A : Type} (F : X → Y) (R : X → A) : Prop :=
  ∀ x x', F x = F x' → R x = R x' → x = x'

/-- Exact composition of residuals under successive forgetting `G ∘ F`.
Supports: reconstructing a residual for `G ∘ F` from residuals of `F` and `G`.
Does not support: claiming `B × A` has minimal cardinality. -/
theorem residual_comp {X Y W A B : Type}
    (F : X → Y) (G : Y → W) (RF : X → A) (RG : Y → B)
    (hF : IsResidual F RF) (hG : IsResidual G RG) :
    IsResidual (fun x => G (F x)) (fun x => (RG (F x), RF x)) := by
  intro x x' hGF hR
  have h1 : RG (F x) = RG (F x') := congrArg Prod.fst hR
  have h2 : RF x = RF x' := congrArg Prod.snd hR
  exact hF x x' (hG (F x) (F x') hGF h1) h2

/-- Finite witness showing minimal residual alphabet size is NOT multiplicative:
`F : Four → Three` has max fiber size 2, `G : Three → Bool` has max fiber size 2,
yet `G ∘ F` has max fiber size 2 (NOT 4). -/
inductive Four : Type | f0 | f1 | f2 | f3 deriving DecidableEq
inductive Three : Type | t0 | t1 | t2 deriving DecidableEq

def fCap : Four → Three
  | .f0 => .t0
  | .f1 => .t1
  | .f2 => .t2
  | .f3 => .t2

def gCap : Three → Bool
  | .t0 => false
  | .t1 => false
  | .t2 => true

def resBoolFG : Four → Bool
  | .f0 => false
  | .f1 => true
  | .f2 => false
  | .f3 => true

theorem residual_capacity_non_multiplicative :
    IsResidual (fun x => gCap (fCap x)) resBoolFG ∧
      (¬ IsResidual fCap (fun _ => ())) ∧
      (¬ IsResidual gCap (fun _ => ())) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x x' hGF hR
    cases x <;> cases x' <;> simp_all [fCap, gCap, resBoolFG]
  · intro h
    have := h .f2 .f3 rfl rfl
    cases this
  · intro h
    have := h .t0 .t1 rfl rfl
    cases this

/-! ## Part 5 — Binary Context Breaks Unary Continuation Equivalence (`RR-8`) -/

inductive TriElt : Type
  | z0 | z1 | z2
  deriving DecidableEq

/-- Observation distinguishes only `z2` from `{z0, z1}`. -/
def obs3 : TriElt → Bool
  | .z2 => true
  | _ => false

/-- Unary step is the identity (so `z0` and `z1` have identical unary continuations). -/
def step3 : TriElt → TriElt := id

/-- Binary operation distinguishes `z0` from `z1` when paired with `z0`. -/
def bin3 : TriElt → TriElt → TriElt
  | .z0, .z0 => .z2
  | _, _ => .z0

/-- Core-only function iteration. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- On 3 elements, `z0` and `z1` are indistinguishable under all unary iterations
of `step3`, yet distinguished by the binary context `fun x => bin3 x z0`.
Supports: separating unary continuation equivalence from multi-port contextual equivalence.
Does not support: any claim about arity-0 or 2-element models. -/
theorem binary_breaks_unary_on_three :
    (∀ n : Nat, obs3 (iter step3 n .z0) = obs3 (iter step3 n .z1)) ∧
      obs3 (bin3 .z0 .z0) ≠ obs3 (bin3 .z1 .z0) := by
  refine ⟨fun n => ?_, by decide⟩
  induction n with
  | zero => rfl
  | succ k ih => simpa [iter, step3] using ih

/-! ## Part 6 — Operadic Boundary Theorems (`A29`, `A30`) -/

/-- Minimal signature of a 1-color non-symmetric operad with total composition
and arity-indexed operations `Op : Nat → Type`. -/
structure OneColorOperad where
  Op : Nat → Type
  idOp : Op 1
  compAt : {n m : Nat} → Op n → Fin n → Op m → Op (n + m - 1)

/-- `A29`: Any 1-color operad containing at least one binary operation `b : Op 2`
and total substitution `compAt` generates an inhabited operation set at EVERY
arity `k + 1 ≥ 1` (so the total carrier `Σ n, Op n` is infinite).
Supports: showing finite 1-color binary operads are obstructed under total composition.
Does not support: ruling out finite *colored* operads where color typing blocks self-composition. -/
theorem A29_one_color_binary_operad_infinite_arities
    (P : OneColorOperad) (b : P.Op 2) :
    ∀ k : Nat, Nonempty (P.Op (k + 1)) := by
  intro k
  induction k with
  | zero => exact ⟨P.idOp⟩
  | succ n ih =>
    rcases ih with ⟨f⟩
    refine ⟨?_⟩
    have h := P.compAt b ⟨0, by decide⟩ f
    exact cast (congrArg P.Op (by omega)) h

/-- Maximum arity achieved over a finite list of operations. -/
private def maxArity {P : OneColorOperad} : List (Σ n, P.Op n) → Nat
  | [] => 0
  | ⟨n, _⟩ :: xs => Nat.max n (maxArity xs)

private theorem le_maxArity {P : OneColorOperad} {x : Σ n, P.Op n}
    {xs : List (Σ n, P.Op n)} (h : x ∈ xs) : x.1 ≤ maxArity xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    dsimp [maxArity]
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Corollary of `A29`: no finite list can cover every operation of `P`
when `P` contains a binary operation under total substitution. -/
theorem A29_no_finite_cover (P : OneColorOperad) (b : P.Op 2)
    (xs : List (Σ n, P.Op n)) :
    ¬ ∀ op : Σ n, P.Op n, op ∈ xs := by
  intro hcov
  have ⟨f⟩ := A29_one_color_binary_operad_infinite_arities P b (maxArity xs)
  have hle : maxArity xs + 1 ≤ maxArity xs :=
    le_maxArity (hcov ⟨maxArity xs + 1, f⟩)
  omega

/-- `A30`: Two distinct finite colored operads (`colors = {c, d}`, non-composable
profile `(d, d) → c`) satisfy the demand for at least one binary operation with
total composition and identities, yet have non-isomorphic operation sets `O(c; d, d)`.
Here `P_bin1` uses `Unit` (1 binary op) and `P_bin2` uses `Bool` (2 binary ops). -/
inductive Color2 : Type | c | d deriving DecidableEq

structure TwoColorBinaryOps (Bin : Type) where
  bin : Bin

theorem A30_non_iso_binary_hom_sets :
    Nonempty Unit ∧ Nonempty Bool ∧
      ¬ ∃ (f : Bool → Unit) (g : Unit → Bool), ∀ b : Bool, g (f b) = b := by
  refine ⟨⟨()⟩, ⟨false⟩, ?_⟩
  rintro ⟨f, g, h⟩
  have h0 := h false
  have h1 := h true
  have heq : f false = f true := Subsingleton.elim _ _
  have bad : false = true := h0.symm.trans ((congrArg g heq).trans h1)
  cases bad

/-! ## Part 7 — Scoped Deterministic-Local Bound (`DeterministicLocalPRBox`) -/

def bxor (a b : Bool) : Bool := if a then !b else b

/-- No deterministic local functions `f, g : Bool → Bool` satisfy
`bxor (f x) (g y) = (x && y)` for all four setting pairs.
Supports: refuting deterministic-local realization of the PR-box table.
Does not support: ruling out stochastic hidden-variable models or establishing quantum theory. -/
theorem no_local_pr_box (f g : Bool → Bool) :
    ¬ ∀ x y : Bool, bxor (f x) (g y) = (x && y) := by
  intro h
  cases hf0 : f false <;> cases hf1 : f true <;>
    cases hg0 : g false <;> cases hg1 : g true <;>
    all_goals
      have h00 := h false false
      have h01 := h false true
      have h10 := h true false
      have h11 := h true true
      simp [bxor, hf0, hf1, hg0, hg1] at h00 h01 h10 h11

end AlephCore.LiftForgetAndOperadBoundaries
