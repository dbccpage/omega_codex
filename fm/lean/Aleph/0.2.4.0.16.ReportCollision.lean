import Aleph.«1.2.0.0.34.MirrorNonIdentification»
import Aleph.«0.4.4.0.99.PresentationRelativity»

/-!
# Aleph.«0.2.4.0.16.ReportCollision»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/ReportCollision.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

set_option autoImplicit false
namespace OmegaCodexEschaton.ReportCollision

open OmegaCodex
open OmegaCodex.MirrorNonIdentification (Model Decodes FiberConstant)
universe u v w
variable {X : Type u} {R : Type v} {A : Type w}

def twoReports (a b : R) : Model → R
  | .oneReferent => a
  | .twoReferents => b

theorem pair_criterion (a b : R) :
    FiberConstant (twoReports a b) ↔ a ≠ b :=
  MirrorNonIdentification.fiber_constant_iff_separates _

theorem pair_decoder [DecidableEq R] (a b : R) :
    Decodes (twoReports a b) ↔ a ≠ b := by
  rw [MirrorNonIdentification.decodes_iff_fiber_constant, pair_criterion]

/-- Necessity uses no equality decision for either the state or the report. -/
theorem no_decoder_of_collision (report : X → R) (task : X → A) (x y : X)
    (same : report x = report y) (different : task x ≠ task y) :
    ¬ ∃ decoder : R → A, ∀ z, task z = decoder (report z) := by
  rintro ⟨decoder, correct⟩
  exact ReadoutDescent.not_descends_of_pair report task x y same different
    (ReadoutDescent.descends_of_factor report task decoder correct)

/-- Any further reported task that factors through the common report remains equal on the pair. -/
theorem supplied_factor_agrees (report : X → R) (task : X → A) (decode : R → A)
    (correct : ∀ z, task z = decode (report z)) {x y : X} (same : report x = report y) :
    task x = task y := ReadoutDescent.descends_of_factor report task decode correct x y same

theorem mirror_extra_criterion [DecidableEq R] (a b : R) :
    Decodes (MirrorNonIdentification.enhanced (twoReports a b)) ↔ a ≠ b :=
  MirrorNonIdentification.extra_observation_completion _

/-- The cutoff concerns distinct points strictly inside both boundaries at radius d. -/
theorem two_deep_positions_iff (n d : Nat) :
    (∃ i j : Nat, i ≠ j ∧ d < i ∧ i + d < n ∧ d < j ∧ j + d < n) ↔ 2*d + 3 ≤ n := by
  constructor
  · rintro ⟨i, j, hne, hi, hi', hj, hj'⟩
    omega
  · intro h
    exact ⟨d+1, d+2, by omega, by omega, by omega, by omega, by omega⟩

#print axioms twoReports
#print axioms pair_criterion
#print axioms pair_decoder
#print axioms no_decoder_of_collision
#print axioms supplied_factor_agrees
#print axioms mirror_extra_criterion
#print axioms two_deep_positions_iff

end OmegaCodexEschaton.ReportCollision
