import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
open Filter
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω}
theorem eventually_cofinite_stabilizer_fixes₂ (E : PlaceValuesAndConjugacy) (o : p ≠ 2) (ht : Transcendental (Qb p) t) (f : X.Ω) :
    ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s f = f := by
  obtain ⟨C, hC, -⟩ := prod_conjugates_eq_map_minpoly ht f
  have k : ∀ y ∈ C, ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, y = f ∨ V.valuation (y - f) = 1 := fun y _ => by
    by_cases e : y = f
    · exact .of_forall fun _ _ _ => .inl e
    · exact (((E p X o).2 t ht).2.2 _ (sub_ne_zero.2 e)).mono fun _ h V v => .inr (h V v)
  filter_upwards [(eventually_all_finset C).2 k, eventually_cofinite_mem_of_mem_PP ht f] with z a b V v s m e
  refine (a _ ((hC _).2 ⟨s, m, rfl⟩) V v).resolve_right (ne_of_lt ?_)
  have l := valuation_sub_placeValue_lt_one v.1 (b V v)
  have l' := (valuation_smul_apply_lt_one_iff (s := s)).2 l
  rw [e, map_sub, (mem_Fx_insert_Cs_iff.1 m).2] at l'
  simpa using V.valuation.map_sub_lt l' l
theorem eventually_cofinite_comap_ne {L : IntermediateField (Qb p) X.Ω} (m : t ∈ L) (d : ValuationSubring L) :
    ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, V.comap (algebraMap L _) ≠ d := by
  refine Set.Subsingleton.finite fun z a w b => ?_
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_not] at a b
  obtain ⟨V, v, a⟩ := a
  obtain ⟨U, u, b⟩ := b
  have l := (mem_and_ev_eq_iff_valuation_sub_c_lt_one v.1).1 v.2
  refine (ev_eq_of_valuation_sub_c_lt_one u.1 (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 ((Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 l).imp_right fun h k => h ?_))).symm.trans u.2.2
  have : (⟨_, inv_mem (sub_mem m (L.algebraMap_mem z))⟩ : L) ∈ U.comap (algebraMap L _) := k
  rwa [b, ← a] at this
end
theorem fixedPlaces_of_ev_kt : PlaceValuesAndConjugacy → CurveGroupComparison → BaseCoordinateStatement := fun E _ p _ Y Z W t m ht => by
  have := ((eventually_all_finite W.fin.1).2 fun f _ => eventually_cofinite_stabilizer_fixes₂ E Y.odd ht f).and ((eventually_all_finite W.fin.2.1).2 fun d _ => eventually_cofinite_comap_ne m d)
  refine ⟨_, this, fun V v => ?_⟩
  obtain ⟨a, b⟩ := not_not.1 v.2.2
  have w : V ∈ W.X.PP t {W.X.ev V t} := ⟨v.1, v.2.1, rfl⟩
  exact ⟨(W.plc V).1.2 ⟨v.1, fun h => b _ h V w rfl⟩, fun s k e => mem_Fx_iff_forall_apply_eq.2 fun f l => a f l V w s k e⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
