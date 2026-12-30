import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Steps.Part10

namespace ProPGrothendieck.SO.N
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ ProPGrothendieck.SO.SurfaceGraphMultiplier
def SimpleLinesExample : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (s : MulAut Y.Q) (u : _), HasMultiplier₂ s u ∧ ¬ IsOfFinOrder u ∧ ∃ y, MaxCyc y ∧ HasFiniteLineOrbit (.zpowers s) y
theorem simpleLinesExample_of_functionFieldQuotients (am : A.ExistsAffineActionExample) (af : SurfaceGraphMultiplier.MultiplierAndInnerOnVertexGroups) : SimpleLinesExample := fun p _ o => by
  obtain ⟨Y, τ, s, q, u, tp⟩ := am p o
  obtain ⟨f, k, G, k0, gd, n, n0, -, h⟩ := af p Y τ s q u tp
  have c := C.continuous_coe_pow tp.2.1.1 n
  refine ⟨Y, _, _, C.hasMultiplier_pow tp.2.1 n, fun z => tp.2.2.1 (by simpa using (z.of_pow n0).mul f.inv), _, (gd.2.1.1 ⟨0, k0⟩).1, {G.c ⟨0, k0⟩}, ?_⟩
  rintro _ ⟨i | i, rfl⟩ <;> refine ⟨_, Finset.mem_singleton_self _, ?_⟩
  · exact conjCyc_pow_apply₂ c (h _) i
  simpa using conjCyc_symm₂ (conjCyc_map_of_continuous₃ (C.continuous_inv_mulAut_of_t2 (C.continuous_coe_pow c (i + 1))) (conjCyc_pow_apply₂ c (h _) (i + 1)))
end ProPGrothendieck.SO.N
