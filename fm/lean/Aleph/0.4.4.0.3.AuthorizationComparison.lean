import Aleph.«0.4.4.0.2.AuthIncompleteness»
import Aleph.«0.4.4.0.57.GlobalLift»
import Aleph.«0.4.4.0.84.PDBridge»
import Computation.AuthorizationBoundary
import Computation.DiagonalHalting

/-!
# Aleph.«0.4.4.0.3.AuthorizationComparison»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/AuthorizationComparison.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

namespace OmegaCodex.TFQM.AuthorizationComparison

open Aleph.AuthorizationIncompleteness
open OmegaCodex.Computation

section Reports

variable {P R : Type} (report : P → R) (valid : P → Bool) (authorize : R → Bool)

theorem same_factorization :
    Aleph.AuthorizationIncompleteness.FactorsThrough report valid authorize ↔
      AuthorizationBoundary.FactorsThrough report valid authorize := Iff.rfl

theorem same_adequacy :
    Aleph.AuthorizationIncompleteness.Adequate report valid ↔
      AuthorizationBoundary.Adequate report valid := Iff.rfl

theorem source_split_blocks_omega_authorizer
    (split : ∃ x y, report x = report y ∧ valid x ≠ valid y) :
    ¬ ∃ d, AuthorizationBoundary.FactorsThrough report valid d :=
  Aleph.AuthorizationIncompleteness.split_fiber_blocks_total_authorization report valid split

end Reports

section Quotients

variable {X D : Type}

def toKernel (p : ProjectionFiber.Core.PrimitiveDifference X D) : ZeroEquivalence.Kernel X D :=
  ⟨p.δ, p.Zero, fun x => p.zero_refl x,
    fun {x y} => p.zero_symm x y, fun {x y z} => p.zero_trans x y z⟩

def toPrimitive (k : ZeroEquivalence.Kernel X D) : ProjectionFiber.Core.PrimitiveDifference X D :=
  ⟨k.delta, k.Zero, fun x => k.zero_refl x, @k.zero_symm, @k.zero_trans⟩

theorem primitive_round_trip (p : ProjectionFiber.Core.PrimitiveDifference X D) :
    toPrimitive (toKernel p) = p := rfl

theorem kernel_round_trip (k : ZeroEquivalence.Kernel X D) : toKernel (toPrimitive k) = k := rfl

theorem same_projected_class (p : ProjectionFiber.Core.PrimitiveDifference X D) (x : X) :
    ProjectionFiber.J011.pdProj p x = ZeroEquivalence.classOf (toKernel p) x := rfl

theorem source_class_equality_on_omega_terms (p : ProjectionFiber.Core.PrimitiveDifference X D)
    (x y : X) :
    ZeroEquivalence.classOf (toKernel p) x = ZeroEquivalence.classOf (toKernel p) y ↔
      ZeroEquivalence.ZeroRel (toKernel p) x y :=
  ProjectionFiber.J011.pdProj_eq_iff_zeroRel p x y

end Quotients

section Transport

variable {H P : Type} {hard : H → Prop} {valid : P → Prop}
variable {sourceClass : (H → Bool) → Prop} {targetClass : (P → Bool) → Prop}

theorem same_no_decider :
    GlobalComputabilityLift.NoTotalDecider sourceClass hard ↔
      DiagonalHalting.NoTotalDecider sourceClass hard := Iff.rfl

/-- The TFQM reduction stores the iff in the reverse direction from Omega's map hypothesis. -/
theorem omega_pullback_on_source_terms
    (r : GlobalComputabilityLift.ValidityReduction hard valid)
    (closed : GlobalComputabilityLift.ClosedUnderReduction sourceClass targetClass r)
    (hasDecider : ∃ d, targetClass d ∧ GlobalComputabilityLift.Decides valid d) :
    ∃ d, sourceClass d ∧ GlobalComputabilityLift.Decides hard d := by
  obtain ⟨d, hd, correct⟩ := hasDecider
  exact ⟨fun x => d (r.map x), DiagonalHalting.total_decider_pullback hard valid r.map
    (fun x => (r.preserves x).symm) sourceClass targetClass closed d hd correct⟩

/-- Apply the recovered obstruction directly to an Omega map, closure and no-decider premise. -/
theorem source_transport_on_omega_terms (map : H → P)
    (agrees : ∀ x, hard x ↔ valid (map x))
    (closed : ∀ d, targetClass d → sourceClass (fun x => d (map x)))
    (none : DiagonalHalting.NoTotalDecider sourceClass hard) :
    DiagonalHalting.NoTotalDecider targetClass valid :=
  GlobalComputabilityLift.no_source_decider_blocks_total_authorizer
    (⟨map, fun x => (agrees x).symm⟩ : GlobalComputabilityLift.ValidityReduction hard valid)
    closed none

end Transport

#print axioms same_factorization
#print axioms same_adequacy
#print axioms source_split_blocks_omega_authorizer
#print axioms primitive_round_trip
#print axioms kernel_round_trip
#print axioms same_projected_class
#print axioms source_class_equality_on_omega_terms
#print axioms same_no_decider
#print axioms omega_pullback_on_source_terms
#print axioms source_transport_on_omega_terms

end OmegaCodex.TFQM.AuthorizationComparison
