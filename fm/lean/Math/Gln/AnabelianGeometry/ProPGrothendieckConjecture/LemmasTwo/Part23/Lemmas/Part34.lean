import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.FrattiniQuotient

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
theorem trivial_on_frattini_quotient_near_id (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : ∃ N : OpenSubgroup Y.Q, ∀ κ : MulAut Y.Q, Continuous κ → (∀ u, u⁻¹ * κ u ∈ N) → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ κ := by
  obtain ⟨d, y, l, H, -⟩ := VirtuallySolubleAction.exists_integral_dual_basis_layer Y (O := ⊤) isOpen_univ
  exact HyperbolicCurves.exists_openSubgroup_trivialOnFrattini H isOpen_univ fun _ _ _ => Iff.rfl
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
