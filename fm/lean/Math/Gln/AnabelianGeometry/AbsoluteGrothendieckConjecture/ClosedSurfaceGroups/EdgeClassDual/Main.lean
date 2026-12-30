import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EdgeClassDual.FiniteLevel

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ClosedSurfaceGroups MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem edgeClassDual_vanishes_on_stabilizers : EdgeDualKillsStabilisers p := by
  intro hU F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT hM hN s hs l hl v d hd
  obtain ⟨l0, hl0, hl0s⟩ := hs
  have hd' : d • v = v := MulAction.mem_stabilizer_iff.mp hd
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [map_zero]
  cases n with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    exact Subsingleton.elim _ _
  | succ m => exact toZModPow_edgeClassDual_stabilizer_eq_zero p hU hP hS hT hM hN s l0 hl0 hl0s hl v d hd' m
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
