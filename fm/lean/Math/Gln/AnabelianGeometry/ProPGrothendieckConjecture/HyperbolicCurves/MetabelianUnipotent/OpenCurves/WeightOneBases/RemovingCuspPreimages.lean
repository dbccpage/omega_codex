import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.WeightOneBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A₀ : Cu X P} {A : Cu X Q} {u : (Q → ℂ_[p]) → P → ℂ_[p]}
  [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (hp : p ≠ 2) (tg : A.IsProPGroupOfCurve₂) (t0 : A₀.IsProPGroupOfCurve₂)
include hp tg t0
theorem u5_m (nh : A.NonhyperellipticSeparation) (uq : IsInjectiveLinearOnHoms A₀ A u) (fq : ∃ᶠ z in A₀.𝓩, ∃ z', IsParallelPair A₀ A u z z') : ∃ (θ : X.Ω ≃ₐ[Qb p] X.Ω) (τ : X.Au), (∀ x, τ x = θ x) ∧ (∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J) ∧
    ∀ᶠ z in A₀.𝓩, ∃ W : A.P, τ • W.1 = z.1 ∧ IsParallelPair A₀ A u z W := by
  obtain ⟨n, l, G, g, -, li, lw, hl, -, li₀, -, hg, gen⟩ := u5_b hp tg t0 uq (r := 0) ⟨nofun, nofun, linearIndependent_empty_type⟩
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
  obtain ⟨b, b1, b2⟩ := gen c z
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
theorem u5_c3 {τ : X.Au} (cτ : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (h : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J) : ∃ (B : _) (h : A₀.B ⊆ B) (f : B.Finite) (R : Type) (_ : Group R) (_ : TopologicalSpace R)
  (_ : IsTopologicalGroup R) (_ : CompactSpace R) (_ : T2Space R) (_ : TotallyDisconnectedSpace R) (A₂ : Cu X R) (φ : R →* P) (ψ : R →* Q),
    A₂.IsProPGroupOfCurve₂ ∧ (A₀.enlargeMarkedValues B h f).IsComposedWith A₂ φ ∧ Continuous φ ∧ Continuous ψ ∧ ∀ s ∈ A₀.J, A.π (τ⁻¹ * s * τ) = ψ (A₂.π s) := by
  classical
  have pro := u5_pro t0
  have on := (galoisActionAndLayers_holds p X hp _ A₀ t0).1
  obtain ⟨M, -, -, ⟨⟨fg, hd, ac, ha, -⟩, -⟩, eJ, -⟩ := t0
  obtain ⟨t₀, B₀, J, π, mp⟩ := A₀
  obtain rfl : J = _ := eJ
  have gm := homomorphismSpace_gm_of_rc mp.rc
  have cs : ∀ a, τ (X.c a) = X.c a := fun a => mem_Fx_iff_forall_apply_eq.1 cτ _ ⟨a, rfl⟩
  have tw : Transcendental (Qb p) (τ A.t) := fun q => by
    obtain ⟨a, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 q
    exact A.mp.rc.1 (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, τ.injective ((cs a).trans e)⟩)
  obtain ⟨C, fC, hC⟩ := finite_places_over_values_and_infinity hp mp.rc.1 (re_le mp.rc mp.ft) gm mp.rc.2.1
  obtain ⟨D, fD, hD⟩ := finite_places_over_values_and_infinity hp tw (fun s m => mem_Fx_insert_Cs_iff.2 ⟨τ.symm_apply_eq.1 (mem_Fx_iff_forall_apply_eq.1 (A.mp.ft (h s m)) _ rfl), fun a => mem_Fx_iff_forall_apply_eq.1 (mp.rc.2.2.1 m) _ ⟨a, rfl⟩⟩) gm A.mp.rc.2.1
  obtain ⟨R, _, _, _, _, k, g⟩ := exists_isProPCurveGroup (p := p) (M := M) ⟨fg, hd, ac, ha, fC.union fD⟩
  obtain ⟨q1, q2, -⟩ := compact_totallyDisconnected_proP_of_qt M (C := C ∪ D) (p := p) (h := k) ⟨g.2.1, g.2.2.1, g.2.2.2.ge, g.2.2.2 ▸ normal_map_Nu ..⟩
  have mJ : ∀ {s : X.Au} {u : ProPGrothendieck.Ge M}, (∀ x, s x = u.1 x) → s ∈ X.PointwiseFixingSubgroup M := fun {s u} a => mem_Fx_iff_forall_apply_eq.2 fun x m => (a x).trans (u.1.commutes ⟨x, m⟩)
  obtain ⟨φ, cφ, hφ⟩ := exists_continuous_hom_lift_conj (A := ⟨t₀, B₀, _, π, mp⟩) pro g (τ := 1) (by simp) fun V v n s u a e _ => by
    simpa using mp.ur V (hC V v fun o => n (.inl o)) s (mJ a) e
  simp only [inv_one, one_mul, mul_one] at hφ
  obtain ⟨ψ, cψ, hψ⟩ := exists_continuous_hom_lift_conj (u5_pro tg) g h fun V v n s u a e _ => by
    have w := hD V v fun o => n (.inr o)
    obtain ⟨W, rfl⟩ : ∃ W, τ • W = V := ⟨_, smul_inv_smul τ _⟩
    have v' : IsPlaceTrivialOnConstants ℚ_[p] W := by simpa using Pl_smul_valuationSubring v τ⁻¹
    have tW : A.t ∈ W := apply_mem_smul_valuationSubring_iff.1 w.2.1
    exact A.mp.ur W ⟨v', tW, ev_smul_apply_of_fixes_c v' cs tW ▸ w.2.2⟩ _ (h s (mJ a)) (by rw [mul_smul, mul_smul, e, inv_smul_smul])
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (by rw [hd]; exact one_ne_zero) : Algebra.Transcendental (Qb p) M).transcendental
  have tM : t₀ ∈ M := (forall_fx_apply_eq_iff_mem ev_holds₂ hp (fun a => ht (IntermediateField.isAlgebraic_iff.2 a)) t.2 t₀).1 fun s m => mem_Fx_iff_forall_apply_eq.1 (mp.ft m) _ rfl
  have ev := (eventually_all_finite (fC.union fD)).2 fun d _ => eventually_cofinite_comap_ne tM d
  let ι : X.PointwiseFixingSubgroup M ≃* ProPGrothendieck.Ge M := (algEquivMulEquivFixing X M).symm.trans (geometricGroupEquiv₂ M)
  have su : ∀ q, ∃ a, φ a = q := fun q => by
    obtain ⟨s, m, e⟩ := on q
    exact ⟨_, (hφ s (ι ⟨s, m⟩) fun _ => rfl).trans e⟩
  obtain ⟨ρ, hr, hr'⟩ : ∃ r : X.Au → R, (∀ s m, r s = k (ι ⟨s, m⟩)) ∧ π = φ ∘ r := by
    refine ⟨fun s => if m : s ∈ X.PointwiseFixingSubgroup M then k (ι ⟨s, m⟩) else (su (π s)).choose, fun s m => dif_pos m, funext fun s => ?_⟩
    by_cases m : s ∈ X.PointwiseFixingSubgroup M
    · rw [Function.comp, dif_pos m, hφ s _ fun _ => rfl]
    · rw [Function.comp, dif_neg m, (su _).choose_spec]
  have fB := mp.rc.2.1.union (mem_cofinite.1 ev)
  have mp' := (Cu.enlargeMarkedValues ⟨t₀, B₀, _, π, mp⟩ _ Set.subset_union_left fB).mp
  refine ⟨_, Set.subset_union_left, fB, R, _, _, inferInstance, q1, inferInstance, q2, ⟨_, _, _, ρ, mp'.rc, mp'.ft, mp'.ne, fun s a s' a' => ?_, fun N => ?_, fun V v s m b => ?_⟩, φ, ψ,
    ⟨M, _, k, g, rfl, fun s m => ⟨ι ⟨s, m⟩, fun _ => rfl, (hr s m).symm⟩⟩, ⟨rfl, rfl, rfl, hr'⟩, cφ, cψ, fun s m => ?_⟩
  · rw [hr s a, hr s' a', hr _ (mul_mem a a'), ← map_mul, ← map_mul]; rfl
  · obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset {γ | k (geometricGroupEquiv₂ M γ) ∈ N}).1 ((N.isOpen.preimage (g.2.1.comp (continuous_geometricGroupEquiv M))).mem_nhds (by simp))
    refine gm_imp (gm_and_homomorphismSpace gm (Q := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, T.finite_toSet, fun s => (Fx_le_Fx_of_subset Set.subset_union_left ·)⟩) fun s m => ?_
    rw [hr s m.1]
    exact hT ((algEquivMulEquivFixing X M).symm ⟨s, m.1⟩) (mem_Fx_iff_forall_apply_eq.1 m.2)
  · have : ι ⟨s, m⟩ ∈ k.ker := g.2.2.2 ▸ Subgroup.mem_sInf.2 fun N hN => hN.2.2.2 V (Pl_Qb_iff_Pl_padic.2 v.1) (fun h => not_not.1 (fun o => v.2.2 (.inr o)) _ h V ⟨v.1, v.2.1, rfl⟩ rfl) _
      ((inertia_iff_decomposition v.1 _).2 fun z => (smul_valuationSubring_eq_iff₂.1 b z).symm)
    exact (hr s m).trans this
  · exact ((congrArg ψ (hr s m)).trans (hψ s _ fun _ => rfl)).symm
end ProPGrothendieck.HyperbolicCurves
