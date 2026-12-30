import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacy
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {L : IntermediateField (Qb p) X.Ω} {n : ℕ} {V : X.ValuationRings} {b : Place (Qb p) L}

theorem curveGroupComparison_holds_atEveryPrime : CurveGroupComparisonAtEveryPrime := fun _ _ X _ L _ hL =>
  have := isAlgebraic_of_gn hL
  ⟨this, algEquivMulEquivFixing X L, fun _ _ => rfl, isOpen_preimage_algEquivMulEquivFixing_iff, fun V => ⟨pl_iff_exists_place_comap_eq₂ V, fun b hb => ⟨exists_isUnif_of_gn hL b, un_iff_isUnif hL hb, fun γ => cg_iff_nuO hL hb γ _ fun _ => rfl,
    fun V' => hb ▸ comap_eq_comap_iff_exists_smul_eq V V', exists_valuation_eq_uniformizer_pow₄ hL hb, fun u h _ => mem_fixing_of_uniformizer_of_smul_eq ((pl_iff_exists_place_comap_eq₂ V).2 ⟨b, hb⟩) (fun z => ((un_iff_isUnif hL hb ⟨u, h.1⟩).1 h).1 (Subtype.ext z)) h⟩⟩⟩

theorem curveGroupComparison_of_ev_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → CurveGroupComparisonAtEveryPrime := fun _ => curveGroupComparison_holds_atEveryPrime

end ProPGrothendieck.SurfaceActionWeightCriterion
