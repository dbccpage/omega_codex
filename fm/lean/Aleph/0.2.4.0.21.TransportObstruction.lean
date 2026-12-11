import WitnessedDifference.ChordSquareRepairPrice

/-!
# Aleph.«0.2.4.0.21.TransportObstruction»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/TransportObstruction.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
`import LGGR.PrimitiveDifference` does not resolve in this package. The declarations that needed it are not a proof of that missing target.
-/

namespace OmegaCodexEschaton.TransportObstruction

open WitnessedDifference.ChordSquareRepairPrice
open WitnessedDifference.FamilyClosureNaturality
open OmegaCore

variable {G : Type} (P : Grp G)

/-- A compatible family of concrete pairs for the declared five-edge transport. -/
def hasSection (w : E5 → G) : Prop :=
  ∃ s : HSec (family (chord P w)), HIsNatural (family (chord P w)) s

/-- Two assignments receive the same class exactly when their boundary products agree. -/
def outerObserver : PrimitiveDifference (E5 → G) Prop where
  δ := fun x y => fluxOuter P x = fluxOuter P y
  Zero := id
  zero_refl := fun _ => rfl
  zero_symm := fun _ _ h => h.symm
  zero_trans := fun _ _ _ h k => h.trans k

/-- The two face products determine the proposition that a section exists. -/
theorem face_report_factors :
    ∃ F : G × G → Prop, ∀ w : E5 → G, F (flux1 P w, flux2 P w) ↔ hasSection P w :=
  ⟨fun f => f.1 = P.e ∧ f.2 = P.e, fun w => (section_iff_faces_flat P w).symm⟩

/-- The boundary product descends to its own quotient. Adding section existence prevents descent. -/
theorem boundary_pair_obstruction (Φ : G) (hΦ : Φ ≠ P.e) :
    fluxOuter P (wCtr P P.e) = fluxOuter P (wCtr P Φ) ∧
    (fluxOuter P (wCtr P P.e), hasSection P (wCtr P P.e)) ≠
      (fluxOuter P (wCtr P Φ), hasSection P (wCtr P Φ)) ∧
    (∃ F : (outerObserver P).ResidualQuotient → G,
      ∀ w, F ((outerObserver P).classOf w) = fluxOuter P w) ∧
    ¬ (∃ F : (outerObserver P).ResidualQuotient → G × Prop,
      ∀ w, F ((outerObserver P).classOf w) = (fluxOuter P w, hasSection P w)) := by
  apply PrimitiveDifference.localGreenGlobalRed_pair_witness_and_obstruction
    (outerObserver P) (fluxOuter P) (hasSection P) (fun _ _ h => h)
  · exact (ctr_fluxOuter P P.e).trans (ctr_fluxOuter P Φ).symm
  · intro same
    exact (outer_zero_but_obstructed P Φ hΦ).2 (Eq.mp same (ctr_identity_has_section P))

/-- An obstructed assignment with trivial boundary product costs exactly one residual edge,
minimized over all four-vertex potentials. -/
theorem minimum_one_of_outer_flat_obstruction [DecidableEq G] (w : E5 → G)
    (hOuter : fluxOuter P w = P.e) (hNo : ¬ hasSection P w) :
    (∃ θ : V4 → G, suppMass P (residual P w θ) = 1) ∧
    (∀ θ : V4 → G, 1 ≤ suppMass P (residual P w θ)) := by
  have lower : ∀ θ : V4 → G, 1 ≤ suppMass P (residual P w θ) := by
    intro θ
    apply Nat.one_le_iff_ne_zero.mpr
    intro zero
    exact hNo ((repair_mass_zero_iff_section P w).mp ⟨θ, zero⟩)
  have anti := P.eq_inv_of_op_eq_e_right ((outer_flux_eq_sum P w).symm.trans hOuter)
  obtain ⟨θ, upper⟩ := (repair_mass_le_one_iff P w).mpr (Or.inr (Or.inr anti))
  exact ⟨⟨θ, Nat.le_antisymm upper (lower θ)⟩, lower⟩

end OmegaCodexEschaton.TransportObstruction

#print axioms OmegaCodexEschaton.TransportObstruction.hasSection
#print axioms OmegaCodexEschaton.TransportObstruction.outerObserver
#print axioms OmegaCodexEschaton.TransportObstruction.face_report_factors
#print axioms OmegaCodexEschaton.TransportObstruction.boundary_pair_obstruction
#print axioms OmegaCodexEschaton.TransportObstruction.minimum_one_of_outer_flat_obstruction
