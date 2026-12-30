import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve

noncomputable section
namespace ProPGrothendieck
theorem surfaceQuotientCurveDescent_of_towerComparison (hA : CurvesBelowTowersStatements.B3A) (hB : CurvesBelowTowersStatements.B3B) (hU : CurvesBelowTowersStatements.AllSurfaceTowerSolutionUnique) (h0 : SurfaceQuotientIsProfinite) (h1 : SurfaceQuotientTowerComparison) : SurfaceQuotientCurveDescent := by
  intro p _ K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hL hS hQ _ _ hι T e hR
  have hA' := hA p K Ω Q L C g a b h hp hL hS hQ hι T e hR
  rw [CurvesBelowTowersStatements.co_iff]
  constructor
  · rintro ⟨M, hM, -⟩
    obtain ⟨K1, hK, -⟩ := hA' M hM
    exact ⟨K1, hK⟩
  · intro hK
    obtain ⟨_, _, hSg⟩ := h0 p K Ω Q L C g a b h hp hL hS hQ
    have hs := (h1 p K Ω Q L C g a b h hp hL hS hQ).2.1
    have hle : ∀ M M', CurvesBelowTowersStatements.IsCompleteCurveBelow L p h M → CurvesBelowTowersStatements.IsCompleteCurveBelow L p h M' → M ≤ M' := by
      intro M M' hM hM' x hx
      obtain ⟨K1, hK1, e1⟩ := hA' M hM
      obtain ⟨K2, hK2, e2⟩ := hA' M' hM'
      have e3 : K1 = K2 := hU p _ Q g _ _ hSg hι T K1 K2 hK1 hK2
      have := (Cv_of_le_of_trdeg_eq_one hL hM'.1 hM'.2.1).2.2.2.1
      refine mem_of_mem_of_mem_constantExtension hM'.1 hs x (hM.1 hx) ?_
      rw [← e2, ← e3, e1]
      exact IntermediateField.subset_adjoin _ _ hx
    obtain ⟨M, hM⟩ := hB p K Ω Q L C g a b h hp hL hS hQ hι T e hR hK
    exact ⟨M, hM, fun M' hM' => le_antisymm (hle _ _ hM' hM) (hle _ _ hM hM')⟩
end ProPGrothendieck
