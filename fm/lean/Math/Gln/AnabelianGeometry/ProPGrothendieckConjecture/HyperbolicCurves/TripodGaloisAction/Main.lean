import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.ThreePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.InducedAutomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.Reflection

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts
variable {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2)
include p2
theorem tripodGalois_3 : M3' p := by
  obtain ⟨Ω, _, _, _, L, cv, na⟩ := exists_complete_curve_nonabelian p2 (PadicAlgCl p)
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq fun _ => rfl
  exact tripodGalois_3of p2 cv na
theorem tripodGalois_6 : M6' p := by
  obtain ⟨Ω, _, _, _, L, cv, na⟩ := exists_complete_curve_nonabelian p2 ℚ_[p]
  obtain ⟨X, c, -⟩ := me_holds₃ p
  have := ((ev_holds₂ p X p2).2 _ c.tr).1
  obtain ⟨D, -, tp⟩ := exists_cv_and_tp (K := ℚ_[p]) (t := c.τ 0) fun a => c.tr (a.tower_top _)
  obtain ⟨θ, e⟩ := exists_algEquiv_map_transcendental_eq X.dim c.tr (transcendental_inv_and_one_sub c.tr).2.2
  refine tripodGalois_6of tp p2 ⟨ℚ_[p], _, _, inferInstance, subPadic_self⟩ ((nonclosedMissesAlgebraic_holds p ℚ_[p] (not_isAlgClosed_base p2 subPadic_self cv na)).2 inferInstance) (θ.restrictScalars ℚ_[p]) e fun x a => ?_
  obtain ⟨a, rfl⟩ := isAlgebraic_padic_iff_mem_Cs.1 a
  exact θ.commutes _
omit p2 in
theorem proPExamplesConjunction_holds : ProPExamplesConjunction := fun q hq p2 =>
  have : Fact q.Prime := ⟨hq⟩
  ⟨tripodGalois_1 p2, tripodGalois_2 p2, tripodGalois_3 p2, tripodGalois_4 p2, tripodGalois_5 p2, tripodGalois_6 p2, tripodGalois_7 p2⟩
end ProPGrothendieck.HyperbolicCurves
