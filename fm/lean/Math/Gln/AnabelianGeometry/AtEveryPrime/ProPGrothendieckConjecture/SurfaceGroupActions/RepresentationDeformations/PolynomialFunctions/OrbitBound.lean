import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitBound
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.Main


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck Filter Matrix SenTheoryCharts

theorem wh_holds₂_atEveryPrime : RelativeSenInputAtEveryPrime := by
  intro p _ F Ω _ _ _ _ _ _ _ _ _ D d ρ hp fg dm hD c ur V v
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have hd := trdeg_eq_one_of_isAlgebraic₂ p F Ω dm
  obtain ⟨S, hS⟩ := exists_isFiniteGeneratingSet_of_fg (X := frameOfTrdegOne p Ω hd) fg
  obtain ⟨Θ, h, -⟩ := (senTheorem_head_atEveryPrime.1 p F Ω D d ρ hp fg dm hD c ur V v).1
  refine ⟨Θ, h, fun w P e => ?_, fun W u Ξ k Φ b => (wr_holds₂_atEveryPrime p F Ω D d ρ hp fg dm hD c ur V v W u Θ Ξ _ Φ h k (fun _ a => a) fun T θ a e => b T θ e a).symm⟩
  exact (Hot_iff_Ht_repExtendByOne (X := frameOfTrdegOne p Ω hd) ρ fg V w).2 (((un_holds₂_atEveryPrime p _ hp d S _ V (Rp_repExtendByOne_of_continuous (X := frameOfTrdegOne p Ω hd) ρ hS c) v.1).2 w).2 ⟨Θ, (sen_iff_sen_repExtendByOne_atEveryPrime (X := frameOfTrdegOne p Ω hd) ρ fg V Θ).1 h, P, e⟩)

end ProPGrothendieck.SurfaceGroupOuterActions
