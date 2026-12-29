import Aleph.Core.«1.0.Core»
import Aleph.Core.«1.1.Aleph»
import Aleph.«0.0.0.0.4.FiberObstruction»
import Aleph.«0.0.0.0.5.Refinement»
import Aleph.«0.4.4.0.2.AuthIncompleteness»
import Aleph.«0.0.2.1.1.ZeroEquivalence»
import AlephIR.KernelCongruence

set_option autoImplicit false

/-!
# AlephCore.FoundationalEquivalences — Definitional-Equivalence Bridges & Separation Proofs

AuthorityEffect: None.
Terms (host, priced): imports `AlephCore.«1.0.Core»`, `AlephCore.«1.1.Aleph»`, canonical
`fm/lean/Aleph` owners, and `fm/lean/AlephIR/KernelCongruence`. Zero `sorry`,
zero `admit`, zero custom axioms, zero Mathlib.

This module proves definitional-equivalence bridges across `One` (`AlephCore.Kernel`),
`Aleph`, `Aleph.AuthorizationIncompleteness`, `ZeroEquivalence`, `AlephIR.KernelCongruence`,
and the report-decoder fiber law, together with finite separation controls showing
where apparent duplicates diverge without extra terms. It does NOT deduplicate the
underlying definitions: `AlephCore.Kernel.O` (`1.0.Core`) and `Aleph.Obstruction.O`
(`fm/lean/Aleph`) remain two separately-defined owners with identical bodies, linked
here by `Iff.rfl` bridges. (Header corrected 2026-12-26: the original title claimed
"Machine-Checked Deduplication"; see `../CLAIMS_AUDIT.md`.)

Renamed 2026-12-26 from `AlephCore.«000_FoundationalEquivalences»` to
`AlephCore.«0.2.FoundationalEquivalences»` (dotted-address scheme); content unchanged
apart from this header. See `../RENAME_LEDGER.md`.
-/

namespace AlephCore.FoundationalEquivalences

universe u v w

/-! ## Category A — Definitionally Identical Pairs -/

/-- `AlephCore.Kernel.O` and `Aleph.Obstruction.O` are definitionally identical.
Supports: treating the two obstruction predicates as one concept.
Does not support: deriving either predicate from `AlephCore.Fence` or `MinusOne`
without a supplied report and demand. -/
theorem one_O_iff_aleph_O {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) (a b : X) :
    AlephCore.Kernel.O pi need a b ↔ Aleph.Obstruction.O pi need a b :=
  Iff.rfl

/-- `AlephCore.Kernel.Factors` and `Aleph.Obstruction.Factors` are definitionally identical.
Supports: deduplicating total-decoder existence statements across `One` and `Aleph`.
Does not support: constructive extraction of a decoder from nonexistence of an `O` pair. -/
theorem one_factors_iff_aleph_factors {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) :
    AlephCore.Kernel.Factors pi need ↔ Aleph.Obstruction.Factors pi need :=
  Iff.rfl

/-- `AlephCore.Kernel.Joint` and `Aleph.Refinement.Joint` are definitionally equal.
Supports: one canonical pairing definition for minimal separation repairs.
Does not support: cost-minimality without a declared cost order. -/
theorem one_joint_eq_aleph_joint {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) :
    AlephCore.Kernel.Joint pi need = Aleph.Refinement.Joint pi need :=
  rfl

/-- On Boolean validity demands, `AlephCore.Kernel.FiberConstant` is definitionally
identical to `Aleph.AuthorizationIncompleteness.Adequate`.
Supports: integrating the authorization-incompleteness fiber law into the core kernel.
Does not support: extending this equivalence to claims about real LLMs or general policy engines. -/
theorem fiberConstant_iff_authAdequate {Proposal Report : Type}
    (report : Proposal → Report) (valid : Proposal → Bool) :
    AlephCore.Kernel.FiberConstant report valid ↔
      Aleph.AuthorizationIncompleteness.Adequate report valid :=
  Iff.rfl

/-- `AuthorizationIncompleteness.FactorsThrough` witnesses `AlephCore.Kernel.Factors`.
Supports: specializing total report-only authorization to the kernel factorization law.
Does not support: claiming `Adequate` entails `Factors` without inhabited codomain/choice. -/
theorem auth_factorsThrough_implies_one_factors {Proposal Report : Type}
    (report : Proposal → Report) (valid : Proposal → Bool)
    (authorize : Report → Bool)
    (h : Aleph.AuthorizationIncompleteness.FactorsThrough report valid authorize) :
    AlephCore.Kernel.Factors report valid :=
  ⟨authorize, h⟩

/-! ## Category B — Provably Equivalent Structures -/

/-- Forward map from `AlephCore.Dual.Observer` to `Aleph.ZeroEquivalence.Kernel`. -/
def observerToZeroKernel {X : Type u} {A : Type v}
    (obs : AlephCore.Dual.Observer X A) : Aleph.ZeroEquivalence.Kernel X A where
  delta := obs.delta
  Zero := obs.zero
  zero_refl := obs.refl
  zero_symm := fun {x y} => obs.symm x y
  zero_trans := fun {x y z} => obs.trans x y z

/-- Inverse map from `Aleph.ZeroEquivalence.Kernel` to `AlephCore.Dual.Observer`. -/
def zeroKernelToObserver {X : Type u} {A : Type v}
    (K : Aleph.ZeroEquivalence.Kernel X A) : AlephCore.Dual.Observer X A where
  delta := K.delta
  zero := K.Zero
  refl := K.zero_refl
  symm := @K.zero_symm
  trans := @K.zero_trans

theorem observer_zeroKernel_left_inv {X : Type u} {A : Type v}
    (obs : AlephCore.Dual.Observer X A) :
    zeroKernelToObserver (observerToZeroKernel obs) = obs := by
  cases obs
  rfl

theorem observer_zeroKernel_right_inv {X : Type u} {A : Type v}
    (K : Aleph.ZeroEquivalence.Kernel X A) :
    observerToZeroKernel (zeroKernelToObserver K) = K := by
  cases K
  rfl

/-- The zero-equivalence relation is preserved definitionally across the bijection.
Supports: unifying `AlephCore.Dual.Observer` and `Aleph.ZeroEquivalence.Kernel` as one concept.
Does not support: claiming any metric or topological property follows from `ZeroRel`. -/
theorem observer_zeroRel_iff_kernel_zeroRel {X : Type u} {A : Type v}
    (obs : AlephCore.Dual.Observer X A) (x y : X) :
    obs.ZeroRel x y ↔ Aleph.ZeroEquivalence.ZeroRel (observerToZeroKernel obs) x y :=
  Iff.rfl

/-- `ReportDecoder.decoder_preserves_fibers` (from `experiments/006/lean4/ReportDecoderFiberLaw.lean`)
is a direct corollary of `AlephCore.Kernel.fiberConstant_of_factors`.
Supports: retiring standalone duplicate fiber-law proofs.
Does not support: any claim about stochastic decoders or unmodeled side channels. -/
theorem decoder_preserves_fibers
    {X : Type u} {R : Type v} {Y : Type w}
    (report : X → R) (continuation : X → Y) (decode : R → Y)
    (hdecode : ∀ x, decode (report x) = continuation x) :
    ∀ x x', report x = report x' → continuation x = continuation x' :=
  AlephCore.Kernel.fiberConstant_of_factors ⟨decode, hdecode⟩

/-- Finite two-state obstruction witness from `ReportDecoderFiberLaw.lean`. -/
def finiteCollapsedReport : Bool → Bool := fun _ => false
def finiteIdentityContinuation : Bool → Bool := fun b => b

theorem finite_collapsed_no_decoder :
    ¬ AlephCore.Kernel.Factors finiteCollapsedReport finiteIdentityContinuation :=
  AlephCore.Kernel.O_blocks_factors (a := false) (b := true) ⟨rfl, by decide⟩

/-- Unary action generator set associated to a transition function `step`. -/
def unaryGen {X A : Type} (step : X → A → X) : (X → X) → Prop :=
  fun f => ∃ a : A, f = fun x => step x a

/-- Every unary word context yields a `run step x w` evaluation. -/
private theorem ctxOf_unaryGen_to_word {X A : Type} (step : X → A → X)
    {C : X → X} (hC : AlephIR.KernelCongruence.CtxOf (unaryGen step) C) :
    ∃ w : List A, ∀ x : X, C x = Aleph.Dynamics.run step x w := by
  induction hC with
  | id => exact ⟨[], fun _ => rfl⟩
  | step op hop _ ih =>
    rcases hop with ⟨a, rfl⟩
    rcases ih with ⟨w, hw⟩
    exact ⟨a :: w, fun x => hw (step x a)⟩

/-- Every list of actions induces a unary word context in `CtxOf (unaryGen step)`. -/
private theorem word_to_ctxOf_unaryGen {X A : Type} (step : X → A → X) (w : List A) :
    AlephIR.KernelCongruence.CtxOf (unaryGen step) (fun x => Aleph.Dynamics.run step x w) := by
  induction w with
  | nil => exact AlephIR.KernelCongruence.CtxOf.id
  | cons a w ih =>
    exact AlephIR.KernelCongruence.CtxOf.step (fun x => step x a) ⟨a, rfl⟩ ih

/-- `Aleph.Dynamics.Future` equals `AlephIR.KernelCongruence.ThetaFam` for the
single demand `q` over the unary word contexts `CtxOf (unaryGen step)`.
Supports: unifying single-demand future equivalence with demand-family kernel intersection.
Does not support: extending the equivalence to multi-port contexts (see `RR-8`). -/
theorem dynamics_future_iff_thetaFam {X A O : Type} (step : X → A → X) (q : X → O) (x y : X) :
    Aleph.Dynamics.Future step q x y ↔
      AlephIR.KernelCongruence.ThetaFam (fun (_ : Unit) => q)
        (AlephIR.KernelCongruence.CtxOf (unaryGen step)) x y := by
  constructor
  · intro h _ C hC
    rcases ctxOf_unaryGen_to_word step hC with ⟨w, hw⟩
    rw [hw x, hw y]
    exact h w
  · intro h w
    exact h () (fun z => Aleph.Dynamics.run step z w) (word_to_ctxOf_unaryGen step w)

/-! ## Category C — Equivalence Requiring Extra Terms (Empty-Source Separation) -/

def emptyReport : Empty → Unit := fun e => nomatch e
def emptyAnswer : Empty → Empty := fun e => nomatch e

/-- Realized report fibers admit a vacuous descent on the empty source, whereas
total `Factors emptyReport emptyAnswer` fails because no function `Unit → Empty` exists.
Supports: separating quotient descent on realized fibers from total decoder existence
unless `report` is surjective or the codomain is inhabited.
Does not support: claiming realized-fiber descent fails when `report` is surjective. -/
theorem empty_source_fiber_constant_not_factors :
    AlephCore.Kernel.FiberConstant emptyReport emptyAnswer ∧
      ¬ AlephCore.Kernel.Factors emptyReport emptyAnswer := by
  constructor
  · intro a _ _
    exact nomatch a
  · rintro ⟨d, _⟩
    exact nomatch (d ())

/-! ## Category E/F — Separation Controls (Distinction ≠ Apartness; Local ≠ Joint) -/

/-- Directed edge on `Bool`: irreflexive, yet neither symmetric nor cotransitive. -/
def directedEdge : Bool → Bool → Prop
  | false, true => True
  | _, _ => False

/-- A bare witnessed irreflexive relation need not be symmetric (hence not an apartness).
Supports: keeping primitive distinction separate from symmetric/cotransitive apartness.
Does not support: claiming apartness cannot be obtained after adding symmetry and cotransitivity. -/
theorem irrefl_not_symm_witness :
    AlephCore.Kernel.Irrefl directedEdge ∧ ¬ AlephCore.Kernel.Symm directedEdge := by
  constructor
  · intro x h
    cases x <;> exact h
  · intro hsym
    have := hsym false true trivial
    exact this

/-- A witnessed irreflexive relation on `Bool` need not be realizable as any `O pi need`
relation (since every `O` is symmetric).
Supports: separating `Aleph.Relation.Witnessed` from `Obstruction.O`.
Does not support: claiming no symmetric irreflexive relation is an `O` relation. -/
theorem directedEdge_not_O {R : Type v} {Q : Type w}
    (pi : Bool → R) (need : Bool → Q) :
    ¬ (∀ a b : Bool, directedEdge a b ↔ AlephCore.Kernel.O pi need a b) := by
  intro h
  have hft : AlephCore.Kernel.O pi need false true := (h false true).mp trivial
  have htf : AlephCore.Kernel.O pi need true false := AlephCore.Kernel.O_symm pi need false true hft
  exact (h true false).mpr htf

end AlephCore.FoundationalEquivalences
