import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthSetModule

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem hasPieceDecomposition_of_growth (B : polydiscConnectionBundle p C' g act d) (x : C')
    (hall : ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (B.e r) r, w ∈ sectionsOfGrowthLe B x p r) :
    hasPieceDecomposition B := by
  refine ⟨Unit, inferInstance, fun _ => x, fun _ r => B.e r, ⟨fun r hr i => ⟨fun a b => B.e_mem r hr a b,
    B.e_idem r hr, B.e_idem r hr, B.e_idem r hr, fun j hj => absurd (Subsingleton.elim j i) hj,
    fun w hw _ => hall r hr w hw, fun w hw _ => (B.connectionMem r hr w hw).2⟩,
    fun r hr r' hr' hle _ => B.idempotent_compat r hr r' hr' hle, fun r hr => ?_⟩⟩
  simp

theorem growth_zero_of_bound (B : polydiscConnectionBundle p C' g act d) {la0 : ℝ} (hb : connectionSplittingBound B la0)
    {r : ℝ} (hr : r ∈ admissibleNormRadii C' p) {w : Fin B.n → MvPowerSeries (Fin g) C'}
    (hw : w ∈ idempotentBundleSections (B.e r) r) : w ∈ sectionsOfGrowthLe B 0 la0 r := by
  refine ⟨hw, fun s hs => ?_⟩
  obtain ⟨K, hK⟩ := hb s hs r hr w hw
  refine ⟨K, fun k => ?_⟩
  have h : shiftedConnection B 0 = ⇑B.na := by
    funext v; simp [shiftedConnection]
  rw [h]
  exact hK k

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
