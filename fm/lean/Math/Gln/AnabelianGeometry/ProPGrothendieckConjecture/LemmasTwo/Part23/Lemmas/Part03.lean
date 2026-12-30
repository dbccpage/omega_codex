import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
def deepLevelsNoFiniteOrbit : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : MarkedSurfaceGroups.MarkedGroupWithDouble p) (E : Type) [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (κ : E →* MulAut M.Q) (χ : E → ℤ_[p]ˣ), (Continuous fun z : E × M.Q => κ z.1 z.2) → MulAut.conj.range ≤ κ.range →
  TowerLevels₃.IsStableUnderAction κ (⋃₀ MarkedSurfaceGroups.In M.x) → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (χ e) τ) → (¬ ∀ᶠ e in 𝓝 1, χ e = 1) → (∀ y, MaxCyc y → y ∉ Cusp M.x → ¬ ∀ᶠ e in 𝓝 1, ∃ q, κ e y ∈ Cyc (q * y * q⁻¹)) →
  ∀ N : OpenNormalSubgroup M.Q, ∃ l : SO.M.MarkedLevel M, l.O ≤ N ∧ MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ ∀ x, (∀ᶠ e in 𝓝 1, ∀ u v : l.O.toSubgroup, v.1 = κ e u → l.q u = x → ∃ q, l.q v ∈ Cyc (q * x * q⁻¹)) → x = 1
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
