import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.ConjugateValuations
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology NNReal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X) {f : X.Ω}

theorem gm_of_ev_ku_lp_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → KummerTowerGroupAtEveryPrime → LaurentPolynomialChartBoundAtEveryPrime → MaximumPrinciple₂AtEveryPrime := by
  intro ev ku _ p _ X hp c
  obtain ⟨-, ne, un⟩ := (ev p X hp).2 _ c.tr
  replace ne := fun z => (ne z).1
  have ex : ∀ b ∈ c.chartEndRadii, ∃ w : Valuation X.Ω ℝ≥0, (∀ a, w (X.c a) = ‖a‖₊) ∧ ∀ a, w (c.τ 0 - X.c a) = max ‖b‖₊ ‖a‖₊ := fun b m =>
    have := circleGenericPlacesFilter_ne ne m.1
    exists_valuation_over_circle c.tr (nnnorm_ne_zero_iff.2 m.1)
  have o : (1 : Qb p) ∈ c.chartEndRadii := ⟨one_ne_zero, .inl rfl⟩
  refine (fun h => ⟨h, fun f k => ?ga, fun w w' => exists_conj_valuation_of_same_end c fun j => ?gb⟩ : _ → _) fun f M => ?_
  case ga =>
    obtain ⟨w, a, b⟩ := ex 1 o
    simpa using ((h f 0).1.1 k).2 w ⟨a, 1, o.1, o.2, b⟩
  case gb =>
    obtain ⟨c', a, -, -, -, -, b⟩ := (ku p X hp c).2.2.2 j
    exact ⟨c', by simpa using a 0, b⟩
  obtain ⟨C, n, a, hC, k, e, up⟩ := exists_equation_isSizePredicate_coeff c.tr f
  have dn : ∀ N : ℝ≥0, (∀ i < n, c.Bd (a i) (N ^ (n - i) : ℝ≥0)) → c.Bd f N := fun N h V v => root_mem_place_and_value_le v.1 e fun i l => h i l V v
  choose G hG wG using fun (b : c.chartEndRadii) i => exists_generic_value_eq_gauss_valuation c.tr (k i) (nnnorm_ne_zero_iff.2 b.2.1)
  have mp : ∀ N : ℝ≥0, (∀ V ∈ c.Y, f ∈ V) → (∀ b, ∀ i < n, G b i ≤ N ^ (n - i)) → c.Bd f N := fun N y h => dn N fun i l => chart_maximumPrinciple_rationalFunction c ne (k i)
    (fun V v => up _ 1 (isSizePredicate_mem_place V) (fun s m => ((inv_smul_mem_placesOver m v).2 (y _ (inv_smul_mem_placesOver (f := f) m v).1)).1) i l) fun b m => (hG ⟨b, m⟩ i).mono fun V u => u.2.trans_le (h _ i l)
  have gp : ∀ b : c.chartEndRadii, ∃ V ∈ c.Y0, ∀ i < n, ‖X.ev V (a i)‖₊ = G b i := fun b => by
    have := circleGenericPlacesFilter_ne ne b.2.1
    obtain ⟨V, u, r⟩ := ((circleGenericPlacesFilter_y c b.2 0).and (((Finset.range n).eventually_all).2 fun i _ => hG b i)).exists
    exact ⟨V, u.1, fun i l => (r i (Finset.mem_range.2 l)).2⟩
  choose W y0 hW using gp
  refine ⟨⟨fun h => ⟨fun V v => (h V v).1, fun w ⟨u, b, b0, b1, g⟩ => valuation_root_le_of_coeff_le w e fun i l => ?_⟩, fun h => mp M h.1 fun b i l => ?_⟩, fun h => dn M fun i l => Bd_of_rational_of_eventually_bounded c ne (k i) ?_, fun h => ?_⟩
  · rw [wG ⟨b, b0, b1⟩ i w u g, ← hW _ i l]
    exact (up _ M (sz_bd c) (fun s m => Bd_apply_of_mem_G (mem_chartGroup_iff_fixes_coord.2 (mem_Fx_insert_Cs_iff.1 m).1) h) i l _ (Y0_subset_Y (y0 _))).2
  · obtain ⟨w, u, g⟩ := ex b b.2
    rw [← wG b i w u g]
    refine up _ M (isSizePredicate_valuation w) (fun s m => h.2 (w.comap (s : X.Ω →+* X.Ω)) ⟨fun x => (congrArg w ((mem_Fx_insert_Cs_iff.1 m).2 x)).trans (u x), b, b.2.1, b.2.2, fun x => ?_⟩) i l
    rw [← g x]
    exact congrArg w (show s _ = _ by rw [map_sub, (mem_Fx_insert_Cs_iff.1 m).1, (mem_Fx_insert_Cs_iff.1 m).2])
  · have m : ∀ᶠ z in cofinite, ∀ V ∈ X.PP (c.τ 0) {z}, f ∈ V := by
      by_cases z : f = 0
      · exact .of_forall fun _ _ _ => z ▸ zero_mem _
      · exact (un f z).mono fun _ u V v => (V.valuation_le_one_iff _).1 (u V v).le
    filter_upwards [h, m] with z h m u V v
    refine up _ M (sz_at v.1) (fun s r => ?_) i l
    obtain ⟨x, y⟩ := inv_smul_mem_placesOver (f := f) r v
    exact ⟨(y (m _ x)).1, by rw [(y (m _ x)).2]; exact h u _ x⟩
  · have : Finite c.chartEndRadii := ((Set.toFinite {1, c.ϖ}).subset fun _ u => u.2).to_subtype
    have : Nonempty (c.chartEndRadii × C) := ⟨⟨1, o⟩, f, (hC f).2 ⟨1, one_mem _, rfl⟩⟩
    obtain ⟨⟨b, y, m⟩, mx⟩ := Finite.exists_max fun q : c.chartEndRadii × C => ‖X.ev (W q.1) q.2‖₊
    obtain ⟨s, r, rfl⟩ := (hC y).1 m
    obtain ⟨x, y⟩ := inv_smul_mem_placesOver (f := f) r (y0 b)
    refine ⟨_, x, (y (h _ (Y0_subset_Y x)).1).2 ▸ mp ‖X.ev (W b) (s f)‖₊ (fun V v => (h V v).1) fun b' i l => ?_⟩
    rw [← hW b' i l]
    exact (up _ _ (sz_at (y0 b').1) (fun s' r' => ⟨(Bd_apply_of_mem_G (mem_chartGroup_iff_fixes_coord.2 (mem_Fx_insert_Cs_iff.1 r').1) h _ (Y0_subset_Y (y0 b'))).1, mx ⟨b', s' f, (hC _).2 ⟨s', r', rfl⟩⟩⟩) i l).2

end ProPGrothendieck.SenTheoryCharts
