import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.GrowthChangeOfCentre

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem sectionsOfGrowthLe_of_radius_le (B : polydiscConnectionBundle p C' g act d) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hrad : r ∈ admissibleNormRadii C' p) (hrad' : r' ∈ admissibleNormRadii C' p) (hle : r' ≤ r) {x : C'} {t : ℝ}
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ sectionsOfGrowthLe B x t r) :
    w ∈ sectionsOfGrowthLe B x t r' := by
  refine ⟨sec_restr B hr' hrad hrad' hle hw.1, fun s hs => ?_⟩
  obtain ⟨K, hK⟩ := hw.2 s hs
  refine ⟨K, fun k => ?_⟩
  set W : bundleSectionSpace B hr := normedSections.mk hr w hw.1
  have hmem := ((shiftedConnectionLinear B hr hrad x ^ k) W).vec_mem
  rw [shiftedConnectionLinear_pow_vec] at hmem
  exact ((vnorm_restr hr' hle hmem.1).2).trans (hK k)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
