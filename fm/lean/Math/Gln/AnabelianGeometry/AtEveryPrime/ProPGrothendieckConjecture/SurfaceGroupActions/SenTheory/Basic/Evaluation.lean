import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω}

theorem ev_holds₂_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime := fun _ _ _ _ => ⟨fun _ v => ⟨⟨placeValueRingHom v, fun f => ⟨rfl, valuation_sub_placeValue_lt_one v f.2⟩⟩, placeValue_const v, fun s => ⟨Pl_smul_valuationSubring v s, fun _ => ev_smul_apply_eq_res_ev v s⟩, fun _ => exists_openSubgroup_res_lift_stabilizer v⟩,
  fun _ ht => ⟨isAlgebraic_adjoin_simple_of_transcendental ht, fun z => ⟨PP_singleton_nonempty ht z, fun _ a _ => exists_smul_eq_of_mem_PP_singleton ht a⟩, fun f n => ((eventually_cofinite_mem_of_mem_PP ht f).and (eventually_cofinite_mem_of_mem_PP ht f⁻¹)).mono fun _ h V v =>
    ((V.valuation_le_one_iff _).2 (h.1 V v)).eq_of_not_lt fun l => (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 l).elim n (· (h.2 V v))⟩⟩

end ProPGrothendieck.SenTheoryCharts
