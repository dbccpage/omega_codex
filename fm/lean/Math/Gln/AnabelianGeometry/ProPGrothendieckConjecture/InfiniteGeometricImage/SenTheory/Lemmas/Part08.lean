import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac UnramifiedBaseExtension)
open scoped Pointwise
open ProPGrothendieck.SurfaceActionLimitTower.M
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y}
theorem exists_transcendental_of_dimension_one (W : HigherBaseExtension Z) (d1 : W.d = 1) : ∃ W' : UnramifiedBaseExtension Z, ∃ t ∈ W'.S, Transcendental (Qb p) t := by
  let i : Fin W.d := ⟨0, by omega⟩
  have ti : Transcendental (Qb p) (W.t i) := W.tb.1.transcendental i
  obtain ⟨X, l, kl, tr, rg, -, D, φ, S, -, hD, mv, fS, uS, rφ, oφ⟩ := lineField_of_rationalPointProperties pts_holds₂ p Y Z W ⊥ i ⟨Ideal.isPrime_bot, fun j => by
    obtain rfl : j = i := Fin.ext (by have := j.2; omega)
    refine iff_of_false (fun ⟨a, h⟩ => ti ?_) (by simp)
    exact (show W.t i = algebraMap _ _ a from congrArg Subtype.val (sub_eq_zero.1 h)) ▸ isAlgebraic_algebraMap a⟩
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  have ab : ∀ e, ∀ a ∈ CoordinateIntegralClosure (Qb p) W.t, W.π e a ∈ CoordinateIntegralClosure (Qb p) W.t := fun e =>
    ((pts_holds₂ (Qb p) W.d W.Ω W.t W.tb).2.1 (W.π e).toRingEquiv (Z.pr e).toRingEquiv (action_fixes_parameter W e) (W.pr e)).1
  have all : ∀ s, s ∈ D := fun s => (hD s).2 fun a b e => by rw [Ideal.mem_bot, Ideal.mem_bot, ← ZeroMemClass.coe_eq_zero, ← ZeroMemClass.coe_eq_zero, e, map_eq_zero]
  let θ : Z.E →* D := W.π.codRestrict D fun _ => all _
  let ψ : Z.E →* X.Au := φ.comp θ
  have mψ : ∀ e (a b : CoordinateIntegralClosure (Qb p) W.t), b.1 = W.π e a → l b = ψ e (l a) := fun e => mv (θ e)
  have rψ : ∀ e, X.res (ψ e) = Z.pr e := fun e => AlgEquiv.ext fun c => X.c.injective (by
    have := mψ e (algebraMap _ _ c) (algebraMap _ _ (Z.pr e c)) (W.pr e c).symm
    rw [l.commutes, l.commutes] at this
    exact (c_res_eq_apply_c _ c).trans this.symm)
  refine ⟨affineCurveExtension ψ fS uS tr (le_antisymm (by rintro _ ⟨e, rfl⟩; exact rφ.le ⟨θ e, rfl⟩) fun s hs => by
      obtain ⟨⟨g, hg⟩, rfl⟩ := rφ.ge hs
      obtain ⟨e, rfl⟩ := W.con.2.1 g
      exact ⟨e, rfl⟩) (fun q => (congrArg φ (Subtype.ext (show W.π (Z.j q) = 1 from W.con.2.2.ge ⟨q, rfl⟩))).trans φ.map_one) rψ
    (fun z => (oφ z).preimage (show Continuous θ from W.con.1.subtype_mk _)) (fun e a b => ?_) fun V v e a b => ?_, _, uS, tr⟩
  · have f : ∀ x ∈ CoordinateIntegralClosure (Qb p) W.t, W.π e x = x := fun x m => congrArg Subtype.val (((RingHom.injective_iff_ker_eq_bot l).2 kl) ((mψ e ⟨x, m⟩ ⟨_, ab e x m⟩ rfl).trans (by rw [b]; rfl) : l _ = l ⟨x, m⟩))
    obtain ⟨q, rfl⟩ := W.con.2.2.le (show W.π e = 1 from AlgEquiv.ext fun x => by
      obtain ⟨y, y0, h⟩ := (W.tb.isAlgebraic.1 x).exists_integral_multiple
      have := f _ h
      rw [Algebra.smul_def, map_mul, f _ isIntegral_algebraMap] at this
      exact mul_left_cancel₀ (fun o => y0 (Subtype.ext o)) this)
    rw [eq_one_of_conj_action_eq_one q a, map_one]
  · have lv : ∀ a, l a ∈ V := fun a => (rg _).1 ⟨a, rfl⟩ V v
    refine W.unr (placeEvaluationPoint l v.1 lv) e ((W.de _ e).2 fun x y k => ?_) b
    show X.ev V (l y) = Z.pr e (X.ev V (l x))
    rw [mψ e x y k, ← rψ, ← ev_smul_apply_eq_res_ev v.1 _ (lv x), a]
variable (W : UnramifiedBaseExtension Z) {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]}
theorem projection_eq_restriction_comp (e : Z.E) : Z.pr e = W.X.res (W.π e) := by rw [W.rng.2.2]; rfl
theorem eventually_mem_fixingSubgroup_of_finite {T : Set W.X.Ω} (f : T.Finite) : ∀ᶠ e in 𝓝 1, W.π e ∈ W.X.PointwiseFixingSubgroup T := by
  simp only [mem_Fx_iff_forall_apply_eq]
  exact (eventually_all_finite f).2 fun z _ => (W.con z).mem_nhds (by simp)
theorem s_sub {A : Set Z.E} (a : A ∈ 𝓝 1) : ∃ T : Set W.X.Ω, T.Finite ∧ ∀ s ∈ W.X.PointwiseFixingSubgroup T, ∃ e ∈ A, W.π e = s := by
  obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 a)
  obtain ⟨T, f, -, h⟩ := SurfaceActionWeightCriterion.exists_finite_map_eq_fixing W U.toOpenSubgroup
  exact ⟨T, f, fun s m => (h.ge m).imp fun e o => ⟨interior_subset (k o.1), o.2⟩⟩
theorem s_dn (h : F.IsVirtuallyOuterModule ρ) : ∃ (U : OpenSubgroup Z.E) (T : Set W.X.Ω) (σ : W.X.Au → Matrix (Fin n) (Fin n) ℤ_[p]), U.toSubgroup.Normal ∧ Z.κ.ker ≤ U.toSubgroup ∧ W.S ⊆ T ∧ U.toSubgroup.map W.π = W.X.PointwiseFixingSubgroup T ∧
    W.X.IsFixingGroupRep T σ ∧ ∀ e ∈ U, (σ (W.π e)).map (↑) = ρ e := by
  classical
  have f : (Set.range (ρ ∘ Z.j)).Finite := IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).2 fun q => by
    have : Tendsto (q⁻¹ * ·) (nhds q) (nhds 1) := (continuous_const_mul q⁻¹).tendsto' _ _ (by simp)
    filter_upwards [this h.2.2] with y m
    have m : ρ (Z.j (q⁻¹ * y)) = 1 := m
    simpa [← map_mul] using congrArg (ρ (Z.j q) * ·) m)
  obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ρ ⁻¹' ((Set.range (ρ ∘ Z.j) \ {1})ᶜ ∩ ⋂ i, ⋂ j, {A | A i j ∈ Metric.closedBall 0 1}))
    ((((f.subset Set.sdiff_subset).isClosed.isOpen_compl).inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (continuous_id.matrix_elem i j))).preimage h.1) (by
      simp only [Set.mem_preimage, map_one, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨by simp, fun i j => by by_cases e : i = j <;> simp [one_apply, e]⟩)
  let N : OpenSubgroup Z.E := ⟨U.toSubgroup ⊔ ρ.toHomUnits.ker, Subgroup.isOpen_mono le_sup_left U.isOpen⟩
  have a : ∀ e ∈ N, ∃ u ∈ U, ρ e = ρ u := fun e m => by
    obtain ⟨u, b, c, d, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
    exact ⟨u, b, by rw [map_mul, show ρ c = 1 from congrArg Units.val d, mul_one]⟩
  have b : ∀ e ∈ N, ∀ e' ∈ N, W.π e = W.π e' → ρ e = ρ e' := fun e m e' m' o => by
    obtain ⟨q, w⟩ := W.rng.2.1.le (show W.π (e⁻¹ * e') = 1 by simp [o])
    obtain ⟨u, c, d⟩ := a _ (mul_mem (inv_mem m) m')
    have : ρ (e⁻¹ * e') = 1 := d.trans (by_contra fun o => (k c).1 ⟨⟨q, by rw [← d, ← w]; rfl⟩, o⟩)
    simpa [← map_mul] using (congrArg (ρ e * ·) this).symm
  have c : ∀ e ∈ N, ∀ i j, ‖ρ e i j‖ ≤ 1 := fun e m i j => by
    obtain ⟨u, c, d⟩ := a e m
    simpa [d] using Set.mem_iInter₂.1 (k c).2 i j
  obtain ⟨T, fT, sT, hT⟩ := SurfaceActionWeightCriterion.exists_finite_map_eq_fixing W N
  let σ : W.X.Au → Matrix (Fin n) (Fin n) ℤ_[p] := fun s => if o : ∃ e ∈ N, W.π e = s then of fun i j => ⟨_, c _ o.choose_spec.1 i j⟩ else 1
  have d : ∀ e ∈ N, (σ (W.π e)).map (↑) = ρ e := fun e m => by
    have o : ∃ e' ∈ N, W.π e' = W.π e := ⟨e, m, rfl⟩
    simp only [σ, dif_pos o]
    exact b _ o.choose_spec.1 e m o.choose_spec.2
  let ι := (PadicInt.Coe.ringHom (p := p)).mapMatrix (m := Fin n)
  have inj : Function.Injective ι := Matrix.map_injective Subtype.val_injective
  have d' : ∀ e ∈ N, ι (σ (W.π e)) = ρ e := d
  refine ⟨N, T, σ, Subgroup.sup_normal _ _, fun e o => Subgroup.mem_sup_right (Units.ext (h.2.1 o)), sT, hT, ⟨fT, inj (by simpa using d' 1 (one_mem _)), fun s m s' m' => ?_, fun ε e => ?_⟩, d⟩
  · obtain ⟨e, x, rfl⟩ := hT.ge m
    obtain ⟨e', y, rfl⟩ := hT.ge m'
    exact inj (by rw [← map_mul, d' _ (mul_mem x y), map_mul, map_mul, d' e x, d' e' y])
  · obtain ⟨R, fR, hR⟩ := s_sub W (A := N ∩ {x | ∀ i j, ‖(ρ x - 1) i j‖ ≤ ε}) (inter_mem (N.isOpen.mem_nhds (one_mem N)) (eventually_all.2 fun i => eventually_all.2 fun j =>
      (((h.1.sub continuous_const).matrix_elem i j).norm.tendsto' 1 0 (by simp)).eventually_le_const e))
    refine ⟨R, fR, fun s m i j => ?_⟩
    obtain ⟨x, y, rfl⟩ := hR s m
    have := y.2 i j
    rwa [← d' x y.1, ← map_one ι, ← map_sub] at this
end ProPGrothendieck.SO.G
