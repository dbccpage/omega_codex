import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Surjectivity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem z5m_of (zb : Z5B) : Z5M := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg r5 inj P _ _ _ _ _ _ A₀ y u t0 fr₀ uq fq
  obtain ⟨⟨-, -, nh, -⟩, -, n, l, G, g, -, ⟨li, lw, hl, gen⟩, li₀, -, hg, -⟩ := zb p X hp Q A _ r x r1 fr rfl tg r5 inj P A₀ y u t0 fr₀ uq
  obtain ⟨i, j, tr⟩ := exists_transcendental_logForm_ratio hp nh li lw
  have zl := fun i => (hl i).1.1
  have G0 := li.ne_zero j
  have g0 := li₀.ne_zero j
  have GV := fun k => (hl k).2.1.2.1
  have gV := fun k => (hg k).2.1.2.1
  have b1 : ∀ (b : Fin n → ℂ_[p]) V, A.bz 1 (∑ i, b i • l i) V = ∑ i, b i * X.ev V (G i) := fun b V => by
    rw [(cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ zl b).2]; simp [(hl _).2.2]
  have b2 : ∀ (b : Fin n → ℂ_[p]) V, A₀.bz 1 (u (∑ i, b i • l i)) V = ∑ i, b i * X.ev V (g i) := fun b V => by
    rw [isInjectiveLinearOnHoms_map_sum hp uq _ zl, (cocycle_finset_sum_and_form_sum (A := A₀) hp co_holds ⊤ .univ (fun i => (hg i).1.1) b).2]
    simp [fun i => show A₀.bz 1 (u (l i)) V = _ from (hg i).2.2 V]
  have ij : i ≠ j := by
    rintro rfl
    exact tr (by rw [div_self G0]; exact isAlgebraic_one)
  have tr' : Transcendental (Qb p) (g i / g j) := fun q => by
    obtain ⟨a, q⟩ := isAlgebraic_Qb_iff_mem_Cs.1 q
    have := (LinearIndependent.pair_iff.1 (show LinearIndependent (Qb p) ![g i, g j] from by
      convert li₀.comp ![i, j] (fun a b => by fin_cases a <;> fin_cases b <;> simp [ij, ij.symm]) using 1
      exact funext fun a => by fin_cases a <;> rfl) 1 (-a) (by rw [one_smul, Algebra.smul_def, map_neg, ← c_eq_algebraMap₂, q]; field_simp; ring)).1
    exact one_ne_zero this
  have ht := A₀.mp.rc.1
  have un1 := fun f (o : f ≠ 0) => eventually_places_of_eventually_cofinite (A := A₀) (((ev_holds₂ p X hp).2 _ ht).2.2 f o)
  have inj := fun x => map_eq_zero (algebraMap (Qb p) ℂ_[p]) (a := x)
  obtain ⟨θ, hθ⟩ := exists_algEquiv_of_equal_values hp (x := fun k => G k / G j) (y := fun k => g k / g j) ht tr tr' ((frequently_comap.1 (fq.and_eventually (un1 _ g0))).mono fun z ⟨V, v, ⟨W, w⟩, o⟩ => by
    classical
    have a := ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 o).2
    have b : X.ev W (G j) ≠ 0 := fun q => a ((inj _).1 (((hg j).2.2 V).symm.trans ((w _ (zl j)).2 (((hl j).2.2 W).trans ((inj _).2 q)))))
    refine ⟨V, ⟨V.2.1, V.2.2.1, v⟩, W, W.2.1, fun k => ?_⟩
    obtain ⟨c1, c2⟩ := div_mem_and_ev_div V.2.1 (gV k V) (gV j V) a
    obtain ⟨d1, d2⟩ := div_mem_and_ev_div W.2.1 (GV k W) (GV j W) b
    refine ⟨c1, d1, ?_⟩
    have := w _ (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ zl (Pi.single j ((-(X.ev W (G k) / X.ev W (G j)) : Qb p) : ℂ_[p]) + Pi.single k 1)).1
    rw [b1, b2] at this
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul] at this
    simp only [coe_Qb_eq_algebraMap, ← map_mul, ← map_add, inj] at this
    rw [c2, d2, div_eq_iff a]
    linear_combination this.2 (by field_simp; ring))
  let τ : X.Au := θ.restrictScalars ℚ_[p]
  have hJ : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J := fun s o => by
    have cs := fz_geo τ (A₀.mp.rc.2.2.1 o)
    refine mem_geometric_of_fixes_logForm_ratios hp tg nh cs G0 fun H q => ?_
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((lw H).1 q)
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (τ⁻¹ * s * τ) (G k / G j) = G k / G j := θ.symm_apply_eq.2 (by
      change s (θ _) = _
      rw [hθ, map_div₀, (hg k).2.1.1 s ⟨o, trivial⟩, (hg j).2.1.1 s ⟨o, trivial⟩])
    rw [map_div₀, div_eq_div_iff ((map_ne_zero _).2 G0) G0] at this
    rw [Algebra.smul_def, ← c_eq_algebraMap₂, map_mul, mem_Fx_iff_forall_apply_eq.1 cs _ ⟨_, rfl⟩, mul_assoc, this]; ring
  have tw : Transcendental (Qb p) (τ A.t) := fun q => A.mp.rc.1 ((isAlgebraic_algHom_iff θ.toAlgHom θ.injective).1 q)
  refine ⟨θ, τ, fun _ => rfl, hJ, ?_⟩
  filter_upwards [un1 _ g0, un1 _ ((map_ne_zero θ).2 G0), eventually_places_of_eventually_cofinite (eventually_places_over_mem_compl hp tw ht A.mp.rc.2.1)] with V a1 a2 a4
  obtain ⟨W, w⟩ : ∃ W, τ • W = V.1 := ⟨_, smul_inv_smul τ _⟩
  have v : IsPlaceTrivialOnConstants ℚ_[p] W := by simpa [← w] using Pl_smul_valuationSubring V.2.1 τ⁻¹
  have ev : ∀ f ∈ W, X.ev V (θ f) = X.ev W f := fun f o => w ▸ ev_smul_apply_of_fixes_c v (s := τ) θ.commutes o
  have tW : A.t ∈ W := apply_mem_smul_valuationSubring_iff.1 (w ▸ a4.2.1)
  have pW : W ∈ X.PP A.t A.Bᶜ := ⟨v, tW, ev _ tW ▸ a4.2.2⟩
  refine ⟨⟨W, pW⟩, w, fun c z => ?_⟩
  obtain ⟨b, rfl⟩ := gen c z
  have n1 := ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 a1).2
  have n2 := ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 a2).2
  rw [ev _ (GV j ⟨W, pW⟩)] at n2
  have m := fun k => show θ (G k) ∈ V.1 from w ▸ apply_mem_smul_valuationSubring_iff.2 (GV k ⟨W, pW⟩)
  have R : ∀ k, (X.ev W (G k) : ℂ_[p]) * X.ev V (g j) = X.ev V (g k) * X.ev W (G j) := fun k => by
    have R := congrArg (X.ev V) ((div_eq_div_iff ((map_ne_zero θ).2 G0) g0).1 ((map_div₀ θ _ _).symm.trans (hθ k)))
    rw [place_ev_mul V.2.1 (m k) (gV j V), place_ev_mul V.2.1 (gV k V) (m j), ev _ (GV k ⟨W, pW⟩), ev _ (GV j ⟨W, pW⟩)] at R
    simpa only [map_mul, coe_Qb_eq_algebraMap] using congrArg (algebraMap (Qb p) ℂ_[p]) R
  rw [b1, b2, ← mul_eq_zero_iff_right (mt (inj _).1 n2), ← mul_eq_zero_iff_right (a := ∑ i, _) (mt (inj _).1 n1), Finset.sum_mul, Finset.sum_mul]
  simp only [mul_assoc, ← coe_Qb_eq_algebraMap, R]
end ProPGrothendieck.HyperbolicCurves
