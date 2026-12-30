import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.GaloisActionOnZeros.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.V
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology IntermediateField
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {D : CurveWithCusps X}
theorem pi_eq_one_of_mem_kp {Y : ClosedProPSurfaceGroup p} {E : HyperbolicCurves.Cu X Y.Q} (c : IsProPGroupOfCompletion E D) {s} (m : s ∈ K.ProPQuotientKernel₂ D) : E.π s = 1 :=
  K.apply_eq_one_of_mem_proPKernel Y.pro (c.2.2 ▸ E.mp.mul :) (fun O => (go_op c O).imp fun _ a => ⟨a.1, fun s => (a.2 s).trans (and_congr_left' (iff_of_eq (congrArg (s ∈ ·) c.2.2)))⟩) m
theorem exists_closed_projective_stabilizer {I : Type} (x : I → ℂ_[p]) : ∃ T : Subgroup (padicAbsGaloisGroup p), IsClosed (T : Set (padicAbsGaloisGroup p)) ∧ ∀ σ, ((∀ i j, σ • x i * x j = x i * σ • x j) → σ ∈ T) ∧ (σ ∈ T → ∃ u ≠ 0, ∀ i, x i = u * σ • x i) := by
  by_cases h : ∀ i, x i = 0
  · exact ⟨⊤, isClosed_univ, fun σ => ⟨fun _ => trivial, fun _ => ⟨1, one_ne_zero, fun i => by rw [h, padicAbsGalois_smul_def, map_zero, mul_zero]⟩⟩⟩
  obtain ⟨j, n⟩ := not_forall.1 h
  have m : ∀ σ : padicAbsGaloisGroup p, σ • x j ≠ 0 := fun σ => (map_ne_zero (galoisExtendCompletion σ)).2 n
  have e : ∀ (σ : padicAbsGaloisGroup p) i, σ • (x i / x j) = x i / x j ↔ σ • x i * x j = x i * σ • x j := fun σ i => (Eq.congr_left (map_div₀ (galoisExtendCompletion σ) ..)).trans (div_eq_div_iff (m σ) n)
  refine ⟨⨅ i, MulAction.stabilizer _ (x i / x j), by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun i => isClosed_eq (continuous_padicAbsGalois_orbit _) continuous_const, fun σ => ⟨fun a => Subgroup.mem_iInf.2 fun i => (e σ i).2 (a i j),
    fun a => ⟨x j / σ • x j, div_ne_zero n (m σ), fun i => ?_⟩⟩⟩
  rw [div_mul_eq_mul_div, eq_div_iff (m σ), mul_comm (x j), (e σ i).1 (Subgroup.mem_iInf.1 a i)]
theorem exists_cp_and_io (gq : SurfaceGroupCocycleLayers.TorsionFreeNonabelianGroupStatement) (p2 : p ≠ 2) (c0 : D.C = ∅) (cc : MotivicMarkedExtensions.CurveAtEachPlace.V.SecondAutomorphismAuxCondition D) {n B} (sn : Birational₂.IsSubnormalUpToFiniteIndex n B) (it : HasTripodInfiniteImage {p} (fixedField B)) : ∃ (Y : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y.Q Y.g) (E : HyperbolicCurves.Cu X Y.Q), IsProPGroupOfCompletion E D ∧ HasInfiniteOuterImage₃ E B := by
  have cB : IsClosed (B : Set (padicAbsGaloisGroup p)) := by cases n; exacts [sn ▸ isClosed_univ, sn.1]
  have eB : (fixedField B).fixingSubgroup = B := InfiniteGalois.fixingSubgroup_fixedField ⟨B, cB⟩
  have gt := im_gt n B sn
  generalize fixedField B = K at *
  have : IsScalarTower ℚ_[p] K X.Ω := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω x
  obtain ⟨S, f, j, ⟨t, t1, t2⟩, nm⟩ := im_gen D (geometric_le_curveStabilizer D) (levelsRanksParameters_holds p X p2 D).2.2.1
  lift S to Finset X.Ω using f
  have tr := fun (L : IntermediateField K X.Ω) (m : t ∈ L) => trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (trdeg_ambient_eq_one (K := K)) L m fun a => t2 (isAlgebraic_Qb_iff_mem_Cs.2 (isAlgebraic_iff_mem_Cs.1 a))
  have m := subset_adjoin K (S : Set X.Ω) t1
  have := (tr _ m).2
  have j' := (range_adjoin_eq_Fx_union_Cs (K := K) (S : Set X.Ω)).trans j.symm
  have n' : ∀ g, D.NormalisesGroupAndCusps (restrictScalarsToAut (adjoin K (S : Set X.Ω)) g) := fun g => nm (mem_Fx_iff_forall_apply_eq.2 fun x a => g.commutes ⟨x, subset_adjoin _ _ a⟩)
  have fg := fg_adjoin_of_finite (F := K) S.finite_toSet
  have na : ∃ x y, x * y * x⁻¹ * y⁻¹ ∉ NuS (adjoin K (S : Set X.Ω)) (diC _ D) {p} := by
    obtain ⟨Y, -, E, c⟩ := cc
    obtain ⟨x, y, o⟩ := (gq p Y.Q p2 (.inl ⟨_, _, _, Y.sf⟩) Y.pro).2.1
    let π : D.J →* Y.Q := .mk' (fun s => E.π s) fun s t => E.mp.mul _ (c.2.2.ge s.2) _ (c.2.2.ge t.2)
    obtain ⟨⟨x, u, rfl⟩, y, v, rfl⟩ := And.intro ((galoisActionAndLayers_holds p X p2 _ E c.1).1 x) ((galoisActionAndLayers_holds p X p2 _ E c.1).1 y)
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (j'.ge (c.2.2.le u)) (j'.ge (c.2.2.le v))
    refine ⟨x, y, fun q => o ?_⟩
    have : π (⟨_, c.2.2.le u⟩ * ⟨_, c.2.2.le v⟩ * ⟨_, c.2.2.le u⟩⁻¹ * ⟨_, c.2.2.le v⟩⁻¹) = 1 := pi_eq_one_of_mem_kp c (Subgroup.mem_sInf.2 fun H ⟨a, b, _, d⟩ => unramified_kernel_le_comap_of_relIndex_prime_pow j' n' a b d q)
    rwa [map_mul π, map_mul π, map_mul π, map_inv π, map_inv π, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  rw [diC, c0, Set.image_empty] at na
  exact exists_hasInfiniteOuterImage p2 S (fun g => eB.le fun z => X.c.injective ((c_res_eq_apply_c _ _).trans (g.commutes (algebraMap K _ z)))) na (towerInfiniteImageOfTripod_of_finiteImage galois_tower_basic_holds towerCoveringProperty_holds n constantsFixedByKernel_ft_holds (towerFiniteImageAutomorphism_holds n) p {p} K X.Ω _ _ p2 rfl gt fg (tr _ m).1 Set.finite_empty na (.inl it)) j
end
theorem zeroValuesInfiniteOrbits_of_smallGroupProperties (gq : SurfaceGroupCocycleLayers.TorsionFreeNonabelianGroupStatement) (sm : SmallGroupProperties) (bv : SmallTowerSecondLemma) (it : MotivicMarkedExtensions.CurveAtEachPlace.V.InfiniteOnThricePuncturedLine) : MotivicMarkedExtensions.CurveAtEachPlace.V.FirstTailReductionStatement := by
  intro p hp X p2 D e₀ d cc z
  have L := levelsRanksParameters_holds p X p2
  obtain ⟨N, n1, n2, n3⟩ := exists_normal_closedSubgroupSmCondition_fixing_zero p2 sm bv z
  obtain ⟨B, bN, sn, wl, i⟩ := it p p2 N n1 n2.1 (top_inf_eq N ▸ n2.2 ⊤ (sm p p2).2.2.1 isClosed_univ)
  obtain ⟨Y, S, E, cp, io⟩ := exists_cp_and_io (D := ⟨D.J, ∅, D.lv, by simp, ∅, Set.finite_empty, by simp⟩) gq p2 rfl cc sn i
  replace cp : IsProPGroupOfCompletion E D := cp
  have dl := curveWithCusps_le_self D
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
  refine ⟨D₂, B, d₂, fun s m => (r₂ s).2 ⟨cp.2.2.ge (sInf_le (s := {H | D.IsCoveringGroup H ∧ _}) ⟨dl.1, by rw [Subgroup.subgroupOf_self]; infer_instance, 0, by simp⟩ m), Set.mem_of_eq_of_mem (pi_eq_one_of_mem_kp cp m) K.one_mem⟩, wl, fun A₂ e₂ c₂ l₂ z₂ ⟨γ, γ1, α, γ2, γ3, γ4⟩ H rt => by_contra fun fi => ?_⟩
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
  have rf : ∀ i, MotivicMarkedExtensions.CurveAtEachPlace.V.IsResidueFree A₂ (Set.indicator A₂.J (g i)) := fun i => ⟨hom_indicator_of_le (g1 i).2.1 l₂, fun V v s m o => (Set.indicator_of_mem m _).trans ((g1 i).2.2 s (by_contra fun q => cp.2.1 V ⟨(A₂.st V v).1, s, jE s m, o, q⟩))⟩
  obtain ⟨Θ, T1, T2⟩ := exists_closed_projective_stabilizer fun i => dv (φ i) c₂.z 0
  have mv := sum_mul_series_theta_eq_char_mul_sum_conj p2 al hφ
  obtain ⟨T, fT, hT⟩ := nearOne_inter (nearOne_inter (Nr_res_mem_of_closed_relIndex_ne_zero T1 (mt (Subgroup.relIndex_eq_zero_of_le_left fun σ o => (T2 σ).1 fun i j => rt σ o _ _ _ _ (rf i) (rf j) ⟨_, hφ i, rfl⟩ ⟨_, hφ j, rfl⟩) fi) X) mv) (R' := (· ∈ X.PointwiseFixingSubgroup {X.c α})) ⟨_, Set.finite_singleton _, fun _ => id⟩
  have v0 : ∀ j, ¬ p ∣ j → ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup (ζ.1 ^ j) c → ∑ i, c (y i) * ser (CurvesOverTowers.th (φ i)) c₂.z = 0 := fun j j0 c w => by
    let f : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ∑ i, ser (CurvesOverTowers.th (φ i)) c₂.z • LinearMap.proj (y i)
    have ef : ∀ c, f c = ∑ i, c (y i) * ser (CurvesOverTowers.th (φ i)) c₂.z := fun c => by simp [f, mul_comm]
    refine (ef c).symm.trans (ir B _ h x r i e ζ T j sn.1 sx ch en tr bz fT j0 f (fun c ⟨β, o⟩ => ?_) ?_ c w)
    · rw [ef]
      exact Finset.sum_eq_zero fun i _ => by simp [o _ ((hK _).1 (g1 i).1).1, ((hK _).1 (g1 i).1).2]
    rintro κ ⟨s, s1, s2, s3⟩ tv
    obtain ⟨⟨t1, t2, t3⟩, t4⟩ := hT s s1
    have sz : X.res s • c₂.z = c₂.z := by
      have := n3 _ (bN s2)
      rw [← γ4, padicAbsGalois_smul_def, map_add, galoisExtendCompletion_coe, show X.res s α = α from X.c.injective ((c_res_eq_apply_c s α).trans (mem_Fx_iff_forall_apply_eq.1 t4 _ rfl))] at this
      exact add_right_cancel this
    have sz' : (X.res s)⁻¹ • c₂.z = c₂.z := by nth_rw 1 [← sz]; rw [← padicGalois_mul_smul, inv_mul_cancel]; exact instMulSemiringActionAbsGaloisPadicComplex.one_smul _
    obtain ⟨u, u0, q⟩ := (T2 _).2 (inv_mem (t1 s2))
    refine ⟨zC p (X.χ s) * u⁻¹, fun c w => ?_⟩
    have w' := dp_comp ch tv.1 w
    rw [show (ζ.1 ^ j) ∘ κ = ζ.1 ^ j from congrArg (· ^ j) (character_comp_eq_of_tv dH tv ζ)] at w'
    rw [ef, ef, t3 (c ∘ y) _ (fun a o => (R w' a o).symm.trans ((congrArg c (s3.2 a (jE a o)).2.2.symm).trans (R w _ ((t2.1 a).2 o)))) _ zn, sz, mul_assoc, Finset.mul_sum _ _ u⁻¹]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have := q i
    rw [← mul_dv_zero_eq_ser_th r0 (hφ i).1 zn, padicComplex_galois_smul_mul₂, sz']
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
  rw [inv_smul_smul, map_sub, mem_Fx_iff_forall_apply_eq.1 (sA.2.1 (inv_mem γ1)) _ rfl, mem_Fx_iff_forall_apply_eq.1 ((go_geo D).1 (inv_mem γ1)) _ ⟨_, rfl⟩, (ev_smul_place_eq_res (mem_Fx_iff_forall_apply_eq.1 (sA.2.1 γ1) _ rfl) v tW).2, res_eq_one_of_mem_J γ1, AlgEquiv.one_apply,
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
end ProPGrothendieck.CurvesOverTowers.V
