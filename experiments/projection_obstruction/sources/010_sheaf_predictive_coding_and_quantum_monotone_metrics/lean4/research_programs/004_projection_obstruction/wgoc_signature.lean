/-
  WGOC packet — Setting W0: typed probe families and the joint behavioral
  congruence.

  Packet: WGOC-20260730 (Witness-Generated Observer Convergence). Frozen
  statements:
  research/proof_packets/wgoc_witness_observer_convergence/001_frozen_formal_statements.md

  Contents (frozen labels):
    W0a  `bI_equivalence`, `bI_invariant`   — B_I is an invariant equivalence.
    W0b  `bI_eq_iInter_core`                — B_I = ⋂_i Core_C(ker d_i).
    W0c  `bI_eq_ker_sig`                    — B_I = ker Σ_I.
    W0d  `bI_eq_bo_jointProbe`              — B_I = B_o at the joint probe
                                              (the bridge that lets all of PCC
                                              Setting B be INSTANTIATED here
                                              rather than re-proved).

  Upstream base: this file imports PCC-20260730's Setting A/B modules
  (`004_pcc_context_core`, `004_pcc_quotient_action`), which are vendored
  byte-identical from branch claude/pcc-proof-packet-20260730 (PR #1610,
  head caeb9bf0c). `core`, `Invariant`, `Sub`, `RelEq`, `kerF`, `MAction`,
  `Qo`, `qmk` are PCC's, cited not rebranded.

  AuthorityEffect: None. A probe family is declared data; nothing here mints,
  transfers, or authorizes anything.
-/
import «004_pcc_quotient_action»

namespace WGOC

open PCC

universe u v w uI

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-- The immediate joint probe: read every admitted probe at the current
state, with no context applied. Its outcome type is the dependent product
`(i : I) → O i`. -/
def jointProbe (d : (i : I) → X → O i) : X → ((i : I) → O i) :=
  fun x i => d i x

/-- The contextual signature `Σ_I(x)(i, c) := d_i(c • x)`: what every
admitted probe would report in every admitted context. -/
def sig (M : MAction C X) (d : (i : I) → X → O i) :
    X → ((i : I) → C → O i) :=
  fun x i c => d i (M.act c x)

/-- `B_I`: two states are jointly behaviorally congruent when no admitted
probe, in any admitted context, tells them apart. -/
def bI (M : MAction C X) (d : (i : I) → X → O i) : X → X → Prop :=
  fun x y => ∀ (i : I) (c : C), d i (M.act c x) = d i (M.act c y)

/-- Pointwise intersection of a family of relations. -/
def iInterRel {J : Type uI} (R : J → X → X → Prop) : X → X → Prop :=
  fun x y => ∀ j, R j x y

/-- Binary intersection of relations. -/
def interRel (R S : X → X → Prop) : X → X → Prop :=
  fun x y => R x y ∧ S x y

/-- **W0a.** `B_I` is an equivalence relation. -/
theorem bI_equivalence (M : MAction C X) (d : (i : I) → X → O i) :
    Equivalence (bI M d) :=
  ⟨fun _ _ _ => rfl,
   fun h i c => (h i c).symm,
   fun h₁ h₂ i c => (h₁ i c).trans (h₂ i c)⟩

/-- **W0a.** `B_I` is `C`-invariant: closing under contexts adds nothing,
because every context was already quantified over. -/
theorem bI_invariant (M : MAction C X) (d : (i : I) → X → O i) :
    Invariant M (bI M d) := by
  intro c x y h i e
  rw [← M.act_mul, ← M.act_mul]
  exact h i (M.mul e c)

/-- **W0b.** `B_I = ⋂_i Core_C(ker d_i)`: the frozen intersection form of the
joint congruence.

HONESTY NOTE: this is a DEFINITIONAL EQUALITY, proved by `Iff.rfl`. Both sides
elaborate to literally `∀ i, ∀ c, d i (c • x) = d i (c • y)` — same binders, same
order — because `bI` was defined with the index binder outermost precisely so
that this face is free. No quantifier commutation happens here; the genuine
commutation lemma is W4a (`core_iInter`), where the two binders really do swap.
The row is kept because downstream prose quotes the intersection form. -/
theorem bI_eq_iInter_core (M : MAction C X) (d : (i : I) → X → O i) :
    RelEq (bI M d) (iInterRel (fun i => core M (kerF (d i)))) :=
  fun _ _ => Iff.rfl

/-- Each admitted probe's contextual core contains `B_I` (the easy half of
W0b, isolated for downstream use). -/
theorem bI_sub_core (M : MAction C X) (d : (i : I) → X → O i) (i : I) :
    Sub (bI M d) (core M (kerF (d i))) :=
  fun _ _ h c => h i c

/-- **W0c.** `B_I = ker Σ_I`: the joint congruence is exactly the kernel of
the contextual signature. The `←` direction reads off components; the `→`
direction packages them, which is where function extensionality is used
(twice: once per binder). -/
theorem bI_eq_ker_sig (M : MAction C X) (d : (i : I) → X → O i) :
    RelEq (bI M d) (kerF (sig M d)) := by
  intro x y
  constructor
  · intro h
    funext i
    funext c
    exact h i c
  · intro h i c
    exact congrFun (congrFun h i) c

/-- **W0d (bridge).** `B_I` is exactly PCC's behavioral congruence `B_o` at
the immediate joint probe `o := jointProbe d`. Contexts are quantified on the
outside in `bI` and on the inside in `bo`; extensionality moves between them.

This is the load-bearing lemma of the packet: it lets Setting W1 obtain the
observer quotient, its induced action, its universal property and its
uniqueness by INSTANTIATING PCC Setting B, instead of re-proving them. -/
theorem bI_eq_bo_jointProbe (M : MAction C X) (d : (i : I) → X → O i) :
    RelEq (bI M d) (bo M (jointProbe d)) := by
  intro x y
  constructor
  · intro h c
    funext i
    exact h i c
  · intro h i c
    exact congrFun (h c) i

/-- Corollary of W0d in `Sub` form (forward). -/
theorem bI_sub_bo (M : MAction C X) (d : (i : I) → X → O i) :
    Sub (bI M d) (bo M (jointProbe d)) :=
  fun x y h => (bI_eq_bo_jointProbe M d x y).mp h

/-- Corollary of W0d in `Sub` form (backward). -/
theorem bo_sub_bI (M : MAction C X) (d : (i : I) → X → O i) :
    Sub (bo M (jointProbe d)) (bI M d) :=
  fun x y h => (bI_eq_bo_jointProbe M d x y).mpr h

end WGOC
