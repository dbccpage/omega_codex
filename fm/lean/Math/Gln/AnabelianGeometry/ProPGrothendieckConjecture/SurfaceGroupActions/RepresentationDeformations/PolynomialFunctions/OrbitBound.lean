import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck Filter Matrix SenTheoryCharts
theorem wh_holds₂ : RelativeSenInput := by
  intro p _ F Ω _ _ _ _ _ _ _ _ _ D d ρ hp fg dm hD c ur V v
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have hd := trdeg_eq_one_of_isAlgebraic₂ p F Ω dm
  obtain ⟨S, hS⟩ := exists_isFiniteGeneratingSet_of_fg (X := frameOfTrdegOne p Ω hd) fg
  obtain ⟨Θ, h, -⟩ := (senTheorem_head.1 p F Ω D d ρ hp fg dm hD c ur V v).1
  refine ⟨Θ, h, fun w P e => ?_, fun W u Ξ k Φ b => (wr_holds₂ p F Ω D d ρ hp fg dm hD c ur V v W u Θ Ξ _ Φ h k (fun _ a => a) fun T θ a e => b T θ e a).symm⟩
  exact (Hot_iff_Ht_repExtendByOne (X := frameOfTrdegOne p Ω hd) ρ fg V w).2 (((un_holds₂ p _ hp d S _ V (Rp_repExtendByOne_of_continuous (X := frameOfTrdegOne p Ω hd) ρ hS c) v.1).2 w).2 ⟨Θ, (sen_iff_sen_repExtendByOne (X := frameOfTrdegOne p Ω hd) ρ fg V Θ).1 h, P, e⟩)
theorem C.largeOrbitsLoewyLength_of_orbit_bounds (a : C.O1) (b : C.O2) : LargeOrbitsLoewyLength := fun p _ X O j => by
  obtain ⟨c, u, v⟩ := (((a p X).1 O).and (b p X O j)).exists
  obtain ⟨c', w, z⟩ := (((a p X).2 c).and v).exists
  refine ⟨c, c', fun m h => ?_⟩
  obtain ⟨N, e, l⟩ := w m h
  exact ⟨N, e, fun q k => u m h (e.subset k), l, z m h N e⟩
end ProPGrothendieck.SurfaceGroupOuterActions
