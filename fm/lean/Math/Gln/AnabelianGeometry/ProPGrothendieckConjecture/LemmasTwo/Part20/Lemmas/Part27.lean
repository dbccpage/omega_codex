import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.UniversalProperty

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.IR AbsoluteGrothendieck.MarkedGraphOfGroups
open scoped MvPowerSeries.WithPiTopology
theorem mv_holds : CutAlongEdges := by
  intro p _ Y k G k0 gd _ O h x χ uv _ D hD
  obtain ⟨o, -, cχ, -⟩ := uv
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨n, S, hn, hS, dv⟩ := mv_S (G := G) o (fun d => MotivicMarkedExtensions.W.eq_one_of_isOfFinOrder_torsionFree (MotivicMarkedExtensions.W.closedSurfaceGroupNoCusps Y) (by have := Y.sf.1; omega) d) fun e => (gd.2.1.1 e).1.1
  have : CompactSpace (SurfacePowerSeriesRing p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : TotallyDisconnectedSpace (SurfacePowerSeriesRing p h) := inferInstanceAs (TotallyDisconnectedSpace (_ → ℤ_[p]))
  have hp : Tendsto (fun n => (p : SurfacePowerSeriesRing p h) ^ n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((MvPowerSeries.WithPiTopology.continuous_C (σ := Fin h ⊕ Fin h) (R := ℤ_[p])).tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)))
  refine ⟨S, hS, ?_⟩
  rintro d rfl
  refine ⟨mv_one (SO.C.proP_surfaceGroup Y) gd.1 (Pt.lim_main p _ _ _ G gd.2.2.2.2.1) o hp χ cχ n hn _ (fun e g z hz => dv e g z hz _ χ) hD,
    fun R _ _ _ _ e ce ne => mv_two gd.2.2.1 gd.1 k0 o _ (ce.comp cχ) n hn fun i g z hz h1 => ne ?_⟩
  obtain ⟨δ, hδ⟩ := dv i g z hz _ χ
  rw [hδ, map_mul, map_sub, map_one, show e (χ z) = 1 from h1, sub_self, zero_mul]
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
