/-
  PCC packet — Setting B (part 1): core quotient and descended action.

  Packet: PCC-20260730. Frozen statements:
  research/proof_packets/pcc_projection_congruence_core/001_frozen_formal_statements.md

  Generic construction: for ANY equivalence `R` on `X`, quotient `X` by
  `core M R` and descend the `C`-action canonically (no choice principle).
  Two instantiations are used downstream:
    R := kerF o  (protected observation)  → `Qo`, `B_o` (this file, B1–B3);
    R := kerF p  (candidate projection)   → CoreQ of Setting C (obstruction file).

  Estate anchors (cite, not rebrand):
  - Contextual congruence is owned by ENC-0209 (Primitive Axiomatics v2.6 §1.8);
    `bo` below is that construction read over an abstract monoid action.
  - The single-relation factorization machinery is mechanized in
    shared_kernel/primitive_difference.lean
    (`OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent`);
    this file adds the action layer on the quotient.
  - The free-monoid instance of the greatest-congruence fact is mechanized in
    research_programs/000_witnessed_difference/000_wd002_history_escape.lean
    (`WitnessedDifference.stabilized_is_largest_congruence`); Setting A + this
    file generalize it to an arbitrary monoid action and arbitrary seed
    equivalence.

  AuthorityEffect: None. `Qo` is canonical only relative to the declared
  action and protected profile; no absolute canonical observer is claimed.
-/
import «004_pcc_context_core»

namespace PCC

universe u v w

variable {C : Type u} {X : Type v} {O : Type w}

/-- Kernel relation of a map (used for both observations `o` and candidate
representations `p`): `kerF f x y ↔ f x = f y`. Reducible so that concrete
instances stay decidable by unfolding. -/
abbrev kerF (f : X → O) : X → X → Prop := fun x y => f x = f y

theorem kerF_equivalence (f : X → O) : Equivalence (kerF f) :=
  ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Setoid on `X` whose relation is the contextual core of an equivalence. -/
def coreSetoid (M : MAction C X) (R : X → X → Prop) (hR : Equivalence R) :
    Setoid X :=
  ⟨core M R, core_equivalence M hR⟩

/-- Quotient of `X` by the contextual core of `R`. -/
abbrev CQ (M : MAction C X) (R : X → X → Prop) (hR : Equivalence R) : Type v :=
  Quotient (coreSetoid M R hR)

/-- Class map `X → CQ`. -/
abbrev cmk (M : MAction C X) (R : X → X → Prop) (hR : Equivalence R) (x : X) :
    CQ M R hR :=
  Quotient.mk (coreSetoid M R hR) x

theorem cmk_surjective (M : MAction C X) (R : X → X → Prop)
    (hR : Equivalence R) (q : CQ M R hR) : ∃ x : X, cmk M R hR x = q :=
  Quotient.exists_rep q

/-- Classes coincide exactly on the core: kernel of `cmk` = `core M R`. -/
theorem cmk_eq_iff (M : MAction C X) (R : X → X → Prop) (hR : Equivalence R)
    (x y : X) : cmk M R hR x = cmk M R hR y ↔ core M R x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- **B1 (map).** The canonical descended action on the core quotient,
well-defined by A3 (invariance of the core); no choice principle is used. -/
def qAct (M : MAction C X) (R : X → X → Prop) (hR : Equivalence R) (c : C) :
    CQ M R hR → CQ M R hR :=
  Quotient.lift (fun x => cmk M R hR (M.act c x))
    (fun x y h => Quotient.sound (core_invariant M R c x y h))

@[simp] theorem qAct_cmk (M : MAction C X) (R : X → X → Prop)
    (hR : Equivalence R) (c : C) (x : X) :
    qAct M R hR c (cmk M R hR x) = cmk M R hR (M.act c x) :=
  rfl

theorem qAct_one (M : MAction C X) (R : X → X → Prop) (hR : Equivalence R)
    (q : CQ M R hR) : qAct M R hR M.one q = q :=
  Quotient.inductionOn q (fun x => by
    show cmk M R hR (M.act M.one x) = cmk M R hR x
    rw [M.act_one])

theorem qAct_mul (M : MAction C X) (R : X → X → Prop) (hR : Equivalence R)
    (c d : C) (q : CQ M R hR) :
    qAct M R hR (M.mul c d) q = qAct M R hR c (qAct M R hR d q) :=
  Quotient.inductionOn q (fun x => by
    show cmk M R hR (M.act (M.mul c d) x)
        = qAct M R hR c (qAct M R hR d (cmk M R hR x))
    rw [M.act_mul]
    rfl)

/-- **B1 (bundle).** The quotient carries a genuine induced monoid action. -/
def qMAction (M : MAction C X) (R : X → X → Prop) (hR : Equivalence R) :
    MAction C (CQ M R hR) where
  one := M.one
  mul := M.mul
  one_mul := M.one_mul
  mul_one := M.mul_one
  mul_assoc := M.mul_assoc
  act := qAct M R hR
  act_one := qAct_one M R hR
  act_mul := qAct_mul M R hR

/-! ## Instantiation at a protected observation profile -/

/-- `R_o`: same protected observation now. -/
abbrev kerO (o : X → O) : X → X → Prop := kerF o

/-- `B_o := Core_C(R_o)`: the behavioral congruence of `(M, o)`.
This is the ENC-0209 contextual congruence read over the action `M`. -/
def bo (M : MAction C X) (o : X → O) : X → X → Prop :=
  core M (kerO o)

theorem bo_equivalence (M : MAction C X) (o : X → O) : Equivalence (bo M o) :=
  core_equivalence M (kerF_equivalence o)

/-- `Q_o := X / B_o`, the behavioral quotient. -/
abbrev Qo (M : MAction C X) (o : X → O) : Type v :=
  CQ M (kerO o) (kerF_equivalence o)

/-- Class map into the behavioral quotient. -/
abbrev qmk (M : MAction C X) (o : X → O) (x : X) : Qo M o :=
  cmk M (kerO o) (kerF_equivalence o) x

theorem qmk_surjective (M : MAction C X) (o : X → O) (q : Qo M o) :
    ∃ x : X, qmk M o x = q :=
  Quotient.exists_rep q

/-- **B1** at `R_o`: induced action on `Q_o`. -/
def qoAction (M : MAction C X) (o : X → O) : MAction C (Qo M o) :=
  qMAction M (kerO o) (kerF_equivalence o)

theorem qoAction_qmk (M : MAction C X) (o : X → O) (c : C) (x : X) :
    (qoAction M o).act c (qmk M o x) = qmk M o (M.act c x) :=
  rfl

/-- **B2.** `o` factors through `Q_o`: the constancy of `o` on `B_o` classes
is A2 (deflation) applied to `kerO o`. -/
def obar (M : MAction C X) (o : X → O) : Qo M o → O :=
  Quotient.lift o (fun x y h => core_sub M (kerO o) x y h)

@[simp] theorem obar_qmk (M : MAction C X) (o : X → O) (x : X) :
    obar M o (qmk M o x) = o x :=
  rfl

/-- **B3 (behavioral sufficiency).** Two states share a `Q_o` class iff every
admitted context produces the same protected observation. Definitional:
the kernel of `qmk` IS `B_o`. -/
theorem qo_eq_iff (M : MAction C X) (o : X → O) (x y : X) :
    qmk M o x = qmk M o y ↔ ∀ c : C, o (M.act c x) = o (M.act c y) :=
  cmk_eq_iff M (kerO o) (kerF_equivalence o) x y

end PCC
