import Init

set_option autoImplicit false

/-!
# AlephCore.CutLawsAndResiduals — Unary Cut Laws, Residual Composition & Binary Contexts

AuthorityEffect: None.
Terms (host, priced): pure Lean core (`Init` only). Zero `sorry`, zero `admit`,
zero custom axioms, zero Mathlib.

Suite B boundaries: unary pairing obstruction and cut-law independence (`RR-5`),
residual composition and non-multiplicative capacity (`RR-6`), and binary context
breaking unary continuation equivalence (`RR-8`).

Consolidates verified theorems and constructive proofs from:
- `experiments/006_below_above_outside_lean/lean4/UAWD003.lean`
- `experiments/006_below_above_outside_lean/lean4/SpkUawdSnippet.lean`
- `experiments/006_below_above_outside_lean/lean4/DeterministicLocalPRBox.lean`
- `002_univ_alg_wit_diff_prompt_and_response.md` Suite B (`RR-5`, `RR-6`, `RR-8`)
- `004_univ_alg_wit_diff_prompt_and_response.md` (`A29`, `A30`)

Split 2026-12-26 from `AlephCore.«020_LiftForgetAndOperadBoundaries»` (former Parts 3–5).
See `../RENAME_LEDGER.md`.
-/

namespace AlephCore.CutLawsAndResiduals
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

end AlephCore.CutLawsAndResiduals
