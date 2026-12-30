import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.GaloisActionOnZeros.NormalSubgroupFixingZero

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem exists_algebraic_point_sum_eq_zero (z : ℂ_[p]) {I : Type} [Fintype I] {F : I → ℂ_[p] → ℂ_[p]} (an : ∀ i, AnalyticAt ℂ_[p] (F i) z) {S : Set (I → ℂ_[p])} (U : OpenSubgroup (padicAbsGaloisGroup p)) (h : ∀ σ ∈ U, ∀ w ∈ S, ∑ i, w i * F i (σ • z) = 0)
    {P : ℂ_[p] → Prop} (k : ∀ᶠ y in 𝓝 z, P y) : ∃ a : Qb p, P a ∧ ∀ w ∈ S, ∑ i, w i * F i a = 0 := by
  have on : (1 : padicAbsGaloisGroup p) • z = z := instMulSemiringActionAbsGaloisPadicComplex.one_smul z
  by_cases c : ∀ᶠ σ : padicAbsGaloisGroup p in 𝓝 1, σ • z = z
  · obtain ⟨V, v⟩ := exists_openSubgroup_of_eventually_nhds_one₂ c
    obtain ⟨a, rfl⟩ := axSenTateInvariants_holds p V z v
    exact ⟨a, k.self_of_nhds, on ▸ h 1 (one_mem _)⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] S
  have : ∀ j, ∀ᶠ y in 𝓝 z, ∑ i, f j i * F i y = 0 := fun j => (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (an i)).frequently_zero_iff_eventually_zero.1 (frequently_nhdsWithin_iff.2
    (((continuous_padicAbsGalois_orbit z).tendsto' 1 z on).frequently (((not_eventually.1 c).and_eventually (U.isOpen.mem_nhds U.one_mem)).mono fun σ o => ⟨h σ o.2 _ (f1 j), o.1⟩)))
  refine (exists_algebraic_of_eventually_nhds z (k.and (eventually_all.2 this))).imp fun a o => ⟨o.1, fun w m => ?_⟩
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (f2.ge (Submodule.subset_span m))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, o.2, mul_zero, Finset.sum_const_zero]
theorem sum_mul_series_theta_eq_char_mul_sum_conj (hp : p ≠ 2) {X : ClosedCurveField p} {A : CurveWithCusps X} {t V ρ b} {I : Type} [Fintype I] {e : I → X.Au → ℤ_[p]} {φ : I → ℕ → ℂ_[p]} (al : A.AllClassesExpandOnSheet t V ρ b) (u : ∀ i, A.Lo t V ρ b (e i) 0 (φ i)) :
    HyperbolicCurves.HoldsNearIdentity₃ X fun s => A.NormalisesGroupAndCusps s ∧ ∀ w w' : I → ℂ_[p], (∀ x ∈ A.J, ∑ i, w' i * zC p (e i x) = ∑ i, w i * zC p (e i (s * x * s⁻¹))) → ∀ z, ‖z‖ ≤ ‖ρ‖ →
      ∑ i, w' i * ser (CurvesOverTowers.th (φ i)) z = zC p (X.χ s) * ∑ i, w i * (X.res s)⁻¹ • ser (CurvesOverTowers.th (φ i)) (X.res s • z) := by
  refine nearOne_mono (nearOne_inter (nearOne_inter (levelsRanksParameters_holds p X hp A).2.2.1 ((levelsRanksParameters_holds p X hp A).2.2.2.1 V al.1.2.2.2.1.2.1.1.1).2) (R' := (· ∈ X.PointwiseFixingSubgroup {t, b, X.c ρ})) ⟨_, Set.toFinite _, fun _ => id⟩) ?_
  rintro s ⟨⟨n, a, j, v⟩, f⟩
  refine ⟨n, fun w w' h z l => ?_⟩
  have r : X.res (a * s) = X.res s := by rw [map_mul, res_eq_one_of_mem_J j, one_mul]
  have f' := mem_Fx_iff_forall_apply_eq.1 (inv_mem (mul_mem (show a ∈ X.PointwiseFixingSubgroup {t, b, X.c ρ} from mem_Fx_iff_forall_apply_eq.2 (by
    rintro _ (rfl | rfl | rfl)
    exacts [mem_Fx_iff_forall_apply_eq.1 (al.1.2.1 j) _ rfl, al.1.2.2.2.1.2.2.1 a j, mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 j) _ ⟨_, rfl⟩])) f))
  have k := fun i => l2_nat hp (u i) (normalizes_inv (normalizes_mul₂ (normalizes_of_mem_group j) n))
  rw [f' t (by simp), f' b (by simp), inv_smul_eq_iff.2 v.symm, show X.res (a * s)⁻¹ ρ = ρ from X.c.injective ((c_res_eq_apply_c _ ρ).trans (f' _ (by simp))), map_inv X.res, r, map_inv X.χ, show X.χ (a * s) = X.χ s from congrArg padicCyclotomicChar r] at k
  have := sum_mul_series_theta_eq_zero_of_sum_class_eq_zero hp (e := Sum.elim e _) (φ := Sum.elim φ _) (w := Sum.elim w' fun i => -(zC p (X.χ s) * w i)) al (Sum.rec u k) (fun x m => by
    rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
    refine (h x m).trans (Finset.sum_congr rfl fun i _ => ?_)
    have q : cj ℤ_[p] (a * s)⁻¹ (e i) x = e i (s * x * s⁻¹) := (congrArg (e i) (by group)).trans (class_conj_eq (u i).2.2.1 j ((n.1 x).2 m))
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, q, neg_mul, neg_neg]
    rw [mul_right_comm, ← map_mul, Units.mul_inv_cancel_left, mul_comm]) l
  rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at this
  rw [Finset.mul_sum]
  refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [galois_smul_series_theta (norm_pos_iff.2 al.1.2.2.2.1.1) (u i).1 ((norm_padicAbsGalois_smul _ z).trans_le l), ← padicGalois_mul_smul, inv_mul_cancel, show (1 : padicAbsGaloisGroup p) • z = z from instMulSemiringActionAbsGaloisPadicComplex.one_smul z]
  simp only [Sum.elim_inr, neg_mul, neg_neg, mul_assoc]
set_option maxHeartbeats 400000 in
theorem zeroValuesInfiniteOrbits_of_smallGroupProperties₂ (sm : SmallGroupProperties) (bv : SmallTowerSecondLemma) : ZeroValuesInfiniteOrbits := by
  intro p hp X p2 A e₀ d hy z
  have L := levelsRanksParameters_holds p X p2
  obtain ⟨N, n1, n2, n3⟩ := exists_normal_closedSubgroupSmCondition_fixing_zero p2 sm bv z
  refine ⟨N, n1, n2.1, top_inf_eq N ▸ n2.2 ⊤ (sm p p2).2.2.1 isClosed_univ, n2.2, n3, fun n B bN sn b0 => ?_⟩
  obtain ⟨D, dl, dp⟩ := im_of levelsRanksParameters_holds p X p2 A hy n B sn b0
  obtain ⟨Y, S, E, cp, io⟩ := dp D le_rfl
  obtain ⟨S₀, f₀, ir⟩ := op_holds p X Y S E cp.1 cp.2.1
  obtain ⟨O, -, ch, big⟩ := bigLayersCofinal_holds p X Y S E cp.1 cp.2.1 _ B S₀ ⊤ sn io f₀
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨i⟩ : Nonempty (Ix h) := let ⟨_, _, c⟩ := sx.2; ⟨.inl ⟨0, zero_lt_two.trans_le c.1⟩⟩
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  obtain ⟨ζ, tr, bz⟩ := big h x r i e sx en
  have dH := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds sx ch (fun i j => (koszulCocycleRows_holds p Y S O h x sx ch X E i j).1) i
  obtain ⟨K, hK⟩ := go_ker O.isOpen tr
  obtain ⟨H₂, o₂, r₂⟩ := go_op cp K
  obtain ⟨D₂, d₂, rfl⟩ := (L D).1 _ o₂
  refine ⟨D₂, hz_le p2 dl d₂, fun A₂ e₂ c₂ l₂ z₂ ⟨γ, γ1, α, γ2, γ3, γ4⟩ H rt => by_contra fun fi => ?_⟩
  obtain ⟨m, y, g, g1, g2⟩ := go_co levelsRanksParameters_holds cp d₂ K r₂
  choose φ hφ using fun i => exists_Lz_of_Zo_of_Hz p2 z₂ (hom_indicator_of_le (g1 i).2.1 l₂)
  have al := z₂.2.2.2.2
  have sh := al.1
  have r0 := norm_pos_iff.2 sh.2.2.2.1.1
  obtain ⟨η, hη⟩ := (kummerExponentsExist_holds p p2 2).1
  obtain ⟨-, -, -, -, zn, z0, -⟩ := z₂.1 η hη
  have R : ∀ {j c}, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup (ζ.1 ^ (j : ℕ)) c → ∀ s ∈ A₂.J, c (E.π s) = ∑ i, c (y i) * zC p (Set.indicator A₂.J (g i) s) := fun z s o => by
    simpa [o] using g2 _ (d1_mono (N := K.toSubgroup) (fun u b => ((hK u).1 b).1) z fun u b => by simp [((hK u).1 b).2]) s (l₂.1.1 o)
  have jE : ∀ s ∈ A₂.J, s ∈ E.J := fun s o => ((r₂ s).1 (l₂.1.1 o)).1
  have mv := sum_mul_series_theta_eq_char_mul_sum_conj p2 al hφ
  obtain ⟨T, fT, hT⟩ := nearOne_inter (nearOne_inter (Nr_res_mem_of_closed_relIndex_ne_zero (isClosed_subgroup_of_isSimpleZeroOffCusps p2 z₂) (mt (Subgroup.relIndex_eq_zero_of_le_left fun σ o => (mem_hzK_iff_Rz p2 z₂ σ).2 (rt σ o)) fi) X) mv) (R' := (· ∈ X.PointwiseFixingSubgroup {X.c α})) ⟨_, Set.finite_singleton _, fun _ => id⟩
  have v0 : ∀ j, ¬ p ∣ j → ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup (ζ.1 ^ j) c → ∑ i, c (y i) * ser (CurvesOverTowers.th (φ i)) c₂.z = 0 := fun j j0 c w => by
    let f : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ∑ i, ser (CurvesOverTowers.th (φ i)) c₂.z • LinearMap.proj (y i)
    have ef : ∀ c, f c = ∑ i, c (y i) * ser (CurvesOverTowers.th (φ i)) c₂.z := fun c => by simp [f, mul_comm]
    refine (ef c).symm.trans (ir B _ h x r i e ζ T j (by cases n; exacts [sn ▸ isClosed_univ, sn.1]) sx ch en tr bz fT j0 f (fun c ⟨β, o⟩ => ?_) ?_ c w)
    · rw [ef]
      exact Finset.sum_eq_zero fun i _ => by simp [o _ ((hK _).1 (g1 i).1).1, ((hK _).1 (g1 i).1).2]
    rintro κ ⟨s, s1, s2, s3⟩ tv
    obtain ⟨⟨t1, t2, t3⟩, t4⟩ := hT s s1
    have sz : X.res s • c₂.z = c₂.z := by
      have := n3 _ (bN s2)
      rw [← γ4, padicAbsGalois_smul_def, map_add, galoisExtendCompletion_coe, show X.res s α = α from X.c.injective ((c_res_eq_apply_c s α).trans (mem_Fx_iff_forall_apply_eq.1 t4 _ rfl))] at this
      exact add_right_cancel this
    have sz' : (X.res s)⁻¹ • c₂.z = c₂.z := by nth_rw 1 [← sz]; rw [← padicGalois_mul_smul, inv_mul_cancel]; exact instMulSemiringActionAbsGaloisPadicComplex.one_smul _
    obtain ⟨⟨δ, _⟩, ⟨⟨-, u, u0, q⟩, δ1⟩, rfl' : _ = _⟩ := inv_mem (t1 s2)
    refine ⟨zC p (X.χ s) * u⁻¹, fun c w => ?_⟩
    have w' := dp_comp ch tv.1 w
    rw [show (ζ.1 ^ j) ∘ κ = ζ.1 ^ j from congrArg (· ^ j) (character_comp_eq_of_tv dH tv ζ)] at w'
    rw [ef, ef, t3 (c ∘ y) _ (fun a o => (R w' a o).symm.trans ((congrArg c (s3.2 a (jE a o)).2.2.symm).trans (R w _ ((t2.1 a).2 o)))) _ zn, sz, mul_assoc, Finset.mul_sum _ _ u⁻¹]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have := Az_unique p2 ⟨_, hφ i, rfl⟩ (cj_eq_self_of_mem_J (hφ i).2.2.1 δ1 ▸ q _ _ ⟨_, hφ i, rfl⟩)
    rw [← mul_dv_zero_eq_ser_th r0 (hφ i).1 zn, padicComplex_galois_smul_mul₂, sz', ← rfl']
    exact (congrArg (c (y i) * ·) (congrArg (c₂.z * ·) ((eq_inv_mul_iff_mul_eq₀ u0).2 this.symm))).trans (by ring)
  obtain ⟨k, tk⟩ := id tr
  obtain ⟨T', fT', hT'⟩ := nearOne_inter (nearOne_inter mv ((galoisActionAndLayers_holds p X p2 _ E cp.1).2.2.1 K).1) (R' := (· ∈ X.PointwiseFixingSubgroup {X.c (X.ζ k)})) ⟨_, Set.finite_singleton _, fun _ => id⟩
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer sh.2.2.2.1.2.1.1.1 fT'
  obtain ⟨a, ⟨a0, an⟩, va⟩ := exists_algebraic_point_sum_eq_zero c₂.z (F := fun i => ser (CurvesOverTowers.th (φ i))) (fun i => analyticAt_hnS (coeffBound_theta_of_pos r0 (hφ i).1) (norm_lt_prime_mul_of_norm_le r0 zn)) (S := {w | ∃ j c, ¬ p ∣ j ∧ NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup (ζ.1 ^ j) c ∧ w = c ∘ y}) U (by
      rintro σ o _ ⟨j, c, j0, w, rfl⟩
      obtain ⟨s, s1, -, rfl⟩ := hU σ o
      obtain ⟨⟨⟨t2, t3⟩, κ, s3, s4⟩, t4⟩ := hT' s s1
      let τ := galoisExtendCompletion (X.res s)⁻¹
      have w1 := dp_comp ch s3.1 w
      have q : ∀ u ∈ O.toSubgroup, τ (((ζ.1 ^ j) ∘ κ) u) = (ζ.1 ^ j) u := fun u b => by
        have := (ζ.2.1.2.2.2 u b _ ((hK _).1 (s4 u)).1).1
        rw [mul_inv_cancel_left, ((hK _).1 (s4 u)).2, mul_one] at this
        obtain ⟨l, -, f⟩ := ((X.ep k).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective).eq_pow_of_pow_eq_one (tk u b)
        rw [Function.comp_apply, Pi.pow_apply, Pi.pow_apply, this, ← f, map_pow, map_pow]
        exact congrArg (fun x => (x ^ l) ^ j) ((galoisExtendCompletion_coe _ _).trans (congrArg _ ((X.res s).symm_apply_eq.2 (X.c.injective ((c_res_eq_apply_c s _).trans (mem_Fx_iff_forall_apply_eq.1 t4 _ rfl))).symm)))
      have w' : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup (ζ.1 ^ j) (τ ∘ c ∘ κ) := ⟨w.1, (galoisExtendCompletion_continuous _).comp_continuousOn w1.2.1, w.2.2.1, fun u a v b => ⟨(w.2.2.2 u a v b).1,
        (congrArg τ (w1.2.2.2 u a v b).2).trans (by rw [map_add, map_mul, q u a]; rfl)⟩⟩
      have := (v0 j j0 _ w').symm.trans (t3 (τ ∘ c ∘ y) _ (fun a o => (R w' a o).symm.trans ((congrArg τ ((congrArg c (s3.2 a (jE a o)).2.2.symm).trans (R w _ ((t2.1 a).2 o)))).trans
        ((map_sum τ _ _).trans (Finset.sum_congr rfl fun i _ => (map_mul τ _ _).trans (congrArg _ (padicAbsGalois_smul_algebraMap _ _)))))) _ zn)
      exact τ.injective ((map_sum τ _ _).trans ((Finset.sum_congr rfl fun i _ => map_mul τ _ _).trans (((mul_eq_zero.1 this.symm).resolve_left ((X.χ s).isUnit.map (zC p)).ne_zero).trans (map_zero τ).symm))))
    (P := fun y => y ≠ 0 ∧ ‖y‖ ≤ ‖c₂.ρ‖) ((eventually_ne_nhds z0).and (by simpa using (IsUltrametricDist.isOpen_closedBall (0 : ℂ_[p]) r0.ne').eventually_mem (mem_closedBall_zero_iff.2 zn)))
  obtain ⟨W, w, rfl⟩ := (sh.2.2.2.1.2.2.2.1 a (by simpa [sh.2.2.1] using (norm_algebraMap' ℂ_[p] a).symm.trans_le an)).2.1
  have wC := (sheet_recentre_at_place_and_places_subset p2 sh z₂.2.2.2.1 w sh.2.2.2.1.1 le_rfl).1
  have v := w.1.1
  have sA := z.2.2.2.2.1
  have w₁ := γ3 (Set.smul_mem_smul_set w)
  have s₁ := sheet_smul_of_normalizes (sheet_recentre_at_place_and_places_subset p2 sA z.2.2.2.1 w₁ sA.2.2.2.1.1 le_rfl).2.1 (normalizes_of_mem_group (inv_mem γ1))
  have tW : d.τ 1 ∈ W := (sub_const_mem_iff_and_ev_sub_const v).1.1 (γ2 ▸ w.1.2.1)
  rw [inv_smul_smul, map_sub, mem_Fx_iff_forall_apply_eq.1 (sA.2.1 (inv_mem γ1)) _ rfl, mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 (inv_mem γ1)) _ ⟨_, rfl⟩, (ev_smul_place_eq_res (mem_Fx_iff_forall_apply_eq.1 (sA.2.1 γ1) _ rfl) v tW).2, res_eq_one_of_mem_J γ1, AlgEquiv.one_apply,
    show d.τ 1 - X.c (X.ev W (d.τ 1)) = c₂.τ 1 - X.c (X.ev W (c₂.τ 1)) by rw [γ2, (sub_const_mem_iff_and_ev_sub_const v).2 tW, map_sub]; ring] at s₁
  obtain ⟨ρ₁, b₁, sh₁⟩ := go_sh sheetWeierstrassFactorization_holds p2 s₁ dl (dl.1.2.2 W v fun o => wC ((l₂.2.trans (d₂.2.trans dl.2)).ge o))
  obtain ⟨j, k, e₀, a₀, w₀, c₀, j0, z₀, q₀, v₀, n₀⟩ := sheetCentre_of j_g localExpansionComparison_holds p Y S O h x sx ch X E cp.1 cp.2.1 D D₂ ζ _ W ρ₁ b₁ cp.2.2 d₂ tr ⟨_, dH.U.m i, bz.1⟩
    (fun s => (r₂ s).trans ((and_congr_right' (hK _)).trans and_assoc.symm)) sh₁
  have : ∀ i, ∃ ψ, IsFormSeriesOnSheet A₂ (Set.indicator A₂.J (e₀ i)) c₂ ψ ∧ X.ev W (c₂.τ 1) * a₀ i = ser (CurvesOverTowers.th ψ) (X.ev W (c₂.τ 1)) := fun i => by
    obtain ⟨r, b, ψ, o, q⟩ := v₀ i
    obtain ⟨r', ⟨r1, r2⟩, r3⟩ := ((((eventually_norm_lt_norm_of_ne_zero r).and (eventually_norm_lt_norm_of_ne_zero c₂.ρ)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    exact (exists_Lz_of_Zo_of_Hz p2 z₂ (hom_indicator_of_le o.2.2.1 l₂)).imp fun χ u => ⟨u, ev_mul_value_eq_series_theta p2 u z₂.2.2.2.1 w ⟨r', _, ψ, (l2_holds p X p2 D₂ _ W r b _ 0 ψ o).2.2.1 A₂ r' _ l₂ (r1 o.2.1.2.2.2.1.1).le
      (sheet_recentre_at_place_and_places_subset p2 sh z₂.2.2.2.1 w r3 (r2 sh.2.2.2.1.1).le).2.1, q⟩⟩
  choose ψ h1 h2 using this
  have := sum_mul_series_theta_eq_zero_of_sum_class_eq_zero p2 (e := Sum.elim _ _) (φ := Sum.elim φ ψ) (w := Sum.elim (c₀ ∘ y) (-w₀)) al (Sum.rec hφ h1) (fun s o => by
    rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg]
    exact (R z₀ s o).symm.trans ((q₀ s (l₂.1.1 o)).trans (by simp [o]))) an
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, va _ ⟨j, c₀, j0, z₀, rfl⟩, zero_add, ← h2, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_eq_zero, mul_left_comm (w₀ _), ← Finset.mul_sum] at this
  exact mul_ne_zero a0 n₀ this
end ProPGrothendieck.CurvesOverTowers
