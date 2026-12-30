import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.ZeroLocus.PolynomialEquation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CharacterAndRepresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OrbitOfCusps

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Topology Metric
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X}
theorem exists_dv_ne_zero_of_not_Ze (p2 : p ≠ 2) (c0 : A.C = ∅) (hy : A.IsHyperbolic₂) {e d φ} (nz : ¬ IsClassWithoutForm A e) (pn : IsPointOnSheet A d) (lz : IsFormSeriesOnSheet A e d φ) : ∃ j, dv φ d.z j ≠ 0 := by
  obtain ⟨r, c, r0, er⟩ := (ev_holds p X p2 A).1 hy
  obtain ⟨k, b, -, sp⟩ := (smallTowerSecondLemma_holds p X p2 A).1
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 lz.2.2.1)
  obtain ⟨-, -, -, -, -, -, -, n, -⟩ := exists_zeros_root_of_polynomial p2 c0 hy er r0 sp x nz
  exact exists_formCoeff_ne_zero lz.2.1.2.2.2.1.1 lz.1 pn.2.2.2.2.2.2.1 fun o => n _ _ _ _ pn.2.2.2.2.2.1 (o ▸ lz :)
theorem zeroCountLowerBound_holds : ZeroCountLowerBound := by
  intro p _ X p2 A e r c hy c0 er hz nz
  obtain rfl | r0 := eq_or_ne r 0
  · exact ⟨0, Fin.elim0, Fin.elim0, (·.elim0), le_rfl⟩
  obtain ⟨k, b, -, sp⟩ := (smallTowerSecondLemma_holds p X p2 A).1
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 hz)
  obtain ⟨t, u, P, ht, ft, u1, u2, n, P0, fr⟩ := exists_zeros_root_of_polynomial p2 c0 hy er r0 sp x nz
  generalize hY : (P.map (MvPolynomial.eval (zC p ∘ x))).roots.toFinset = Y
  obtain ⟨ε, ⟨e1, e2⟩, e0⟩ := ((((eventually_all.2 fun y : Y => eventually_all.2 fun y' : Y => eventually_all.2 fun o : y ≠ y' => eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 (Subtype.val_injective.ne o)))).and (eventually_all.2 fun y : Y =>
    (show ContinuousAt (fun ε : ℝ => (ε + ‖y.1‖) * ε) 0 by fun_prop).eventually_lt_const (u := 1) (by simp))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have t0 : t ≠ 0 := fun o => ht (o ▸ isAlgebraic_zero)
  choose κ _ v β V ρ z z1 h1 h2 using show ∀ o : Option Y, zlC A (o.elim t⁻¹ fun _ => t) (o.elim 0 (·.1)) ε from fun o => by
    cases o with
    | none => simpa using zeroLocus_condition_of_algebraic p2 c0 (fun o => ht (IsAlgebraic.inv_iff.1 o)) (fun s m => mem_Fx_iff_forall_apply_eq.2 fun _ o => o ▸ (map_inv₀ s t).trans (congrArg _ (mem_Fx_iff_forall_apply_eq.1 (ft m) t rfl))) e0 0
    | some y => exact zeroLocus_condition_of_stabilizer p2 c0 ht ft e0 u1 u2 _
  choose d μ δ d0 D i1 i2 using fun i : Σ o, κ o => exists_zero_subsheet_containing_ball p2 c0 (fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)) (n _ _ _ _ (h1 _ i.2).1) (h1 _ i.2).1 (z1 _)
  have dj : ∀ i j, ∀ W ∈ (d i).P, W ∈ (d j).P → i = j := by
    have q : ∀ (y : Y) i j, ∀ W ∈ (d ⟨none, i⟩).P, W ∉ (d ⟨some y, j⟩).P := fun y i j W w w' => by
      obtain ⟨a, a'⟩ := ((h1 _ _).2 W (i1 _ w)).1
      obtain ⟨b, b'⟩ := ((h1 _ _).2 W (i1 _ w')).1
      have := congrArg (fun a : Qb p => ‖algebraMap _ ℂ_[p] a‖) (place_ev_mul w.1.1 b a)
      simp only [Option.elim, mul_inv_cancel₀ t0, placeValue_one w.1.1, map_one, norm_one, map_mul, sub_zero] at this a' b'
      exact (e2 y).not_ge (this.trans_le (padicComplex_norm_mul_le_mul (sub_le_iff_le_add.1 ((norm_sub_norm_le _ _).trans b')) a'))
    rintro ⟨_ | y, i⟩ ⟨_ | y', j⟩ W w w'
    · exact congrArg _ (((h1 _ _).2 W (i1 _ w)).2 j (i1 _ w'))
    · exact (q _ _ _ W w w').elim
    · exact (q _ _ _ W w' w).elim
    obtain rfl : y = y' := by_contra fun o => (e1 y y' o).not_ge (by simpa using ultrametric_norm_sub_le₂ ((h1 _ _).2 W (i1 _ w')).1.2 ((h1 _ _).2 W (i1 _ w)).1.2)
    exact congrArg _ (((h1 _ _).2 W (i1 _ w)).2 j (i1 _ w'))
  obtain ⟨γ, g1, g0⟩ := (((eventually_all.2 fun i => eventually_le_nhds (d0 i)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  choose η n0 h2 using fun o => h2 o γ g0
  obtain ⟨θ, f1, f0⟩ := (((eventually_all.2 fun i => eventually_le_nhds (n0 i)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  obtain ⟨w, ⟨W, w1, w2⟩, w3, w4⟩ := (fr.and_eventually ((eventually_root_large_or_near_root P P0 f0).and (eventually_all.2 fun i => (D i).2))).exists
  choose g hg using fun l => show ∃ i, W l ∈ (d i).P by
    have m := (w2 l).1
    obtain a | ⟨y, a, a'⟩ := w3 _ (w2 l).2.2
    · obtain ⟨s, s'⟩ := inv_mem_and_ev_inv m.1 m.2.1 fun o => by simpa [o] using (inv_pos.2 f0).trans a
      exact (h2 none _ ⟨m.1, s, trivial⟩ (show ‖algebraMap _ ℂ_[p] (X.ev _ t⁻¹) - 0‖ < _ by rw [s', sub_zero, map_inv₀, norm_inv]; exact (inv_lt_of_inv_lt₀ f0 a).trans_le (f1 _))).elim fun j o => ⟨⟨_, j⟩, i2 _ _ o.1 (o.2.trans (g1 _))⟩
    exact (h2 (some ⟨y, hY ▸ Multiset.mem_toFinset.2 a⟩) _ m (a'.trans_le (f1 _))).elim fun j o => ⟨⟨_, j⟩, i2 _ _ o.1 (o.2.trans (g1 _))⟩
  have := Fintype.ofFinite (Σ o, κ o)
  let σ := (Fintype.equivFin {i // μ i ≠ 0}).symm
  refine ⟨_, fun i => d (σ i), fun i => μ (σ i), fun i => ⟨⟨(D _).1.1, (D _).1.2.1, (σ i).2, (D _).1.2.2⟩, fun j s m U a a' => have o := (D (σ i)).1.2.1.2.1
    σ.injective (Subtype.ext (dj _ _ _ (smul_mem_sheetPlaces o.2.2.2.1 (l1_le o.2.1) m a) a'))⟩, ?_⟩
  rw [σ.sum_comp fun i => μ i, ← Finset.sum_subtype (Finset.univ.filter (μ · ≠ 0)) (by simp), Finset.sum_filter_ne_zero, ← Finset.card_fin r, Finset.card_eq_sum_card_fiberwise (f := g) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_le_sum fun i _ => (Finset.card_image_of_injective _ (.of_comp (f := (X.ev · t)) w1)).ge.trans (w4 i _ (Finset.forall_mem_image.2 fun l m => ⟨(Finset.mem_filter.1 m).2 ▸ hg l, (w2 l).2.1, Finset.forall_mem_image.2 fun l' _ s a o => congrArg W (w1 ?_)⟩))
  exact (o ▸ smul_mem_PP_of_mem_Fx_insert_Cs (Z := {X.ev (W l) t}) (l1_le ft a) ⟨(w2 l).1.1, (w2 l).1.2.1, rfl⟩).2.2.symm
end ProPGrothendieck.CurvesOverTowers
