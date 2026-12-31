import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part18

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.V
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open scoped Pointwise
theorem exists_mem_forall_ne_zero_of_add_closed₂ {J R : Type} [Finite J] [CommRing R] [IsDomain R] [CharZero R] {S : Set (J → R)} (ne : S.Nonempty) (ad : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) (h : ∀ j, ∃ v ∈ S, v j ≠ 0) : ∃ v ∈ S, ∀ j, v j ≠ 0 := by
  suffices ∀ F : Set J, F.Finite → ∃ v ∈ S, ∀ j ∈ F, v j ≠ 0 from (this _ Set.finite_univ).imp fun v a => ⟨a.1, fun j => a.2 j trivial⟩
  refine fun F f => f.induction_on _ (ne.imp fun v m => ⟨m, by simp⟩) fun {i F} _ f ⟨u, a, b⟩ => ?_
  obtain ⟨v, c, d⟩ := h i
  have m : ∀ n : ℕ, u + n • v ∈ S := fun n => n.rec (by simpa using a) fun n q => by rw [succ_nsmul, ← add_assoc]; exact ad _ q _ c
  obtain ⟨n, q⟩ := ((eventually_all_finite (f.insert i)).2 fun j o => eventually_cofinite.2 (Set.Subsingleton.finite fun x y z w => by
    simp only [Set.mem_setOf, not_not, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at y w
    refine Nat.cast_injective (mul_right_cancel₀ (fun e : v j = 0 => ?_) (add_left_cancel (y.trans w.symm)))
    exact o.elim (fun t => d (t ▸ e)) fun t => b j t (by simpa [e] using y)) : ∀ᶠ n : ℕ in cofinite, ∀ j ∈ insert i F, (u + n • v) j ≠ 0).exists
  exact ⟨_, m n, q⟩
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {D : CurveWithCusps X} (p2 : p ≠ 2)
include p2
theorem exists_lz_of_hz {d b} (z : IsPointOnSheet D d) (h : D.IsPadicClass p b) : ∃ φ, IsFormSeriesOnSheet D b d φ := by
  obtain ⟨c, φ, o⟩ := z.2.2.2.2.2.1.2 b h
  obtain rfl := (((l1_holds p X p2 D _ _ _ _ o.2.1).2 p X.ζ _ X.ep h).2 c _ o.2).1.2 fun s m r => Hz_apply_eq_zero_of_mem_K h (Subgroup.mem_sInf.2 fun H k => k.2.2 _ o.2.1.2.2.2.1.2.1.1.1 z.2.2.2.2.1 s m r)
  exact ⟨φ, o⟩
theorem exists_formSeries_ne_zero_on_sheet (gq : SurfaceGroupCocycleLayers.TorsionFreeNonabelianGroupStatement) (sm : SmallGroupProperties) (it : MotivicMarkedExtensions.CurveAtEachPlace.V.InfiniteOnThricePuncturedLine) (cc : MotivicMarkedExtensions.CurveAtEachPlace.V.SecondAutomorphismAuxCondition D) : ∃ A₁, D.IsCoveringWithSameCusps A₁ ∧ K.ProPQuotientKernel₂ D ≤ A₁.J ∧ ∀ A₂ d d₂, A₁.IsCoveringWithSameCusps A₂ → IsPointOnSheet D d → IsPointOnSheet A₂ d₂ → LiesOverPoint₃ D d d₂ → ∃ b, MotivicMarkedExtensions.CurveAtEachPlace.V.IsResidueFree A₂ b ∧ ∃ φ, IsFormSeriesOnSheet A₂ b d₂ φ ∧ ser (CurvesOverTowers.th φ) d₂.z ≠ 0 := by
  have L := levelsRanksParameters_holds p X p2
  obtain ⟨B, -, sn, -, i⟩ := it p p2 ⊤ inferInstance isClosed_univ (sm p p2).2.2.1
  obtain ⟨Y, S, E, cp, io⟩ := exists_cp_and_io (D := ⟨D.J, ∅, D.lv, by simp, ∅, Set.finite_empty, by simp⟩) gq p2 rfl cc sn i
  replace cp : IsProPGroupOfCompletion E D := cp
  have dl := curveWithCusps_le_self D
  obtain ⟨S₀, f₀, -⟩ := op_holds p X Y S E cp.1 cp.2.1
  obtain ⟨O, -, ch, big⟩ := bigLayersCofinal_holds p X Y S E cp.1 cp.2.1 _ B S₀ ⊤ sn io f₀
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨i⟩ : Nonempty (Ix h) := let ⟨_, _, c⟩ := sx.2; ⟨.inl ⟨0, zero_lt_two.trans_le c.1⟩⟩
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  obtain ⟨ζ, tr, bz⟩ := big h x r i e sx en
  have dH := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds sx ch (fun i j => (koszulCocycleRows_holds p Y S O h x sx ch X E i j).1) i
  obtain ⟨K, hK⟩ := go_ker O.isOpen tr
  obtain ⟨H₂, o₂, r₂⟩ := go_op cp K
  obtain ⟨D₂, d₂, rfl⟩ := (L D).1 _ o₂
  refine ⟨D₂, d₂, fun s m => (r₂ s).2 ⟨cp.2.2.ge (sInf_le (s := {H | D.IsCoveringGroup H ∧ _}) ⟨dl.1, by rw [Subgroup.subgroupOf_self]; infer_instance, 0, by simp⟩ m), Set.mem_of_eq_of_mem (pi_eq_one_of_mem_kp cp m) K.one_mem⟩, fun A₂ d c₂ l₂ z z₂ ⟨γ, γ1, α, γ2, γ3, γ4⟩ => by_contra fun fi => ?_⟩
  obtain ⟨m, y, g, g1, g2⟩ := go_co levelsRanksParameters_holds cp d₂ K r₂
  choose φ hφ using fun i => exists_lz_of_hz p2 z₂ (hom_indicator_of_le (g1 i).2.1 l₂)
  have al := z₂.2.2.2.2.2.1
  have sh := al.1
  have r0 := norm_pos_iff.2 sh.2.2.2.1.1
  obtain ⟨zn, z0⟩ := z₂.2.2.2.2.2.2
  have R : ∀ {j c}, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup (ζ.1 ^ (j : ℕ)) c → ∀ s ∈ A₂.J, c (E.π s) = ∑ i, c (y i) * zC p (Set.indicator A₂.J (g i) s) := fun z s o => by
    simpa [o] using g2 _ (d1_mono (N := K.toSubgroup) (fun u b => ((hK u).1 b).1) z fun u b => by simp [((hK u).1 b).2]) s (l₂.1.1 o)
  have jE : ∀ s ∈ A₂.J, s ∈ E.J := fun s o => ((r₂ s).1 (l₂.1.1 o)).1
  have rf : ∀ i, MotivicMarkedExtensions.CurveAtEachPlace.V.IsResidueFree A₂ (Set.indicator A₂.J (g i)) := fun i => ⟨hom_indicator_of_le (g1 i).2.1 l₂, fun V v s m o => (Set.indicator_of_mem m _).trans ((g1 i).2.2 s (by_contra fun q => cp.2.1 V ⟨(A₂.st V v).1, s, jE s m, o, q⟩))⟩
  have mv := sum_mul_series_theta_eq_char_mul_sum_conj p2 al hφ
  have v0 : ∀ j, ¬ p ∣ j → ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup (ζ.1 ^ j) c → ∑ i, c (y i) * ser (CurvesOverTowers.th (φ i)) c₂.z = 0 := fun j _ c _ => Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (by_contra fun o => fi ⟨_, rf i, _, hφ i, o⟩)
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
  have wC := (sheet_recentre_at_place_and_places_subset p2 sh z₂.2.2.2.2.1 w sh.2.2.2.1.1 le_rfl).1
  have v := w.1.1
  have sA := z.2.2.2.2.2.1.1
  have w₁ := γ3 (Set.smul_mem_smul_set w)
  have s₁ := sheet_smul_of_normalizes (sheet_recentre_at_place_and_places_subset p2 sA z.2.2.2.2.1 w₁ sA.2.2.2.1.1 le_rfl).2.1 (normalizes_of_mem_group (inv_mem γ1))
  have tW : d.τ 1 ∈ W := (sub_const_mem_iff_and_ev_sub_const v).1.1 (γ2 ▸ w.1.2.1)
  rw [inv_smul_smul, map_sub, mem_Fx_iff_forall_apply_eq.1 (sA.2.1 (inv_mem γ1)) _ rfl, mem_Fx_iff_forall_apply_eq.1 ((go_geo D).1 (inv_mem γ1)) _ ⟨_, rfl⟩, (ev_smul_place_eq_res (mem_Fx_iff_forall_apply_eq.1 (sA.2.1 γ1) _ rfl) v tW).2, res_eq_one_of_mem_J γ1, AlgEquiv.one_apply,
    show d.τ 1 - X.c (X.ev W (d.τ 1)) = c₂.τ 1 - X.c (X.ev W (c₂.τ 1)) by rw [γ2, (sub_const_mem_iff_and_ev_sub_const v).2 tW, map_sub]; ring] at s₁
  obtain ⟨ρ₁, b₁, sh₁⟩ := go_sh sheetWeierstrassFactorization_holds p2 s₁ dl (dl.1.2.2 W v fun o => wC ((l₂.2.trans (d₂.2.trans dl.2)).ge o))
  obtain ⟨j, k, e₀, a₀, w₀, c₀, j0, z₀, q₀, v₀, n₀⟩ := sheetCentre_of j_g localExpansionComparison_holds p Y S O h x sx ch X E cp.1 cp.2.1 D D₂ ζ _ W ρ₁ b₁ cp.2.2 d₂ tr ⟨_, dH.U.m i, bz.1⟩
    (fun s => (r₂ s).trans ((and_congr_right' (hK _)).trans and_assoc.symm)) sh₁
  have : ∀ i, ∃ ψ, IsFormSeriesOnSheet A₂ (Set.indicator A₂.J (e₀ i)) c₂ ψ ∧ X.ev W (c₂.τ 1) * a₀ i = ser (CurvesOverTowers.th ψ) (X.ev W (c₂.τ 1)) := fun i => by
    obtain ⟨r, b, ψ, o, q⟩ := v₀ i
    obtain ⟨r', ⟨r1, r2⟩, r3⟩ := ((((eventually_norm_lt_norm_of_ne_zero r).and (eventually_norm_lt_norm_of_ne_zero c₂.ρ)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    exact (exists_lz_of_hz p2 z₂ (hom_indicator_of_le o.2.2.1 l₂)).imp fun χ u => ⟨u, ev_mul_value_eq_series_theta p2 u z₂.2.2.2.2.1 w ⟨r', _, ψ, (l2_holds p X p2 D₂ _ W r b _ 0 ψ o).2.2.1 A₂ r' _ l₂ (r1 o.2.1.2.2.2.1.1).le
      (sheet_recentre_at_place_and_places_subset p2 sh z₂.2.2.2.2.1 w r3 (r2 sh.2.2.2.1.1).le).2.1, q⟩⟩
  choose ψ h1 h2 using this
  have := sum_mul_series_theta_eq_zero_of_sum_class_eq_zero p2 (e := Sum.elim _ _) (φ := Sum.elim φ ψ) (w := Sum.elim (c₀ ∘ y) (-w₀)) al (Sum.rec hφ h1) (fun s o => by
    rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg]
    exact (R z₀ s o).symm.trans ((q₀ s (l₂.1.1 o)).trans (by simp [o]))) an
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, va _ ⟨j, c₀, j0, z₀, rfl⟩, zero_add, ← h2, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_eq_zero, mul_left_comm (w₀ _), ← Finset.mul_sum] at this
  exact mul_ne_zero a0 n₀ this
omit hp p2
theorem auxiliary_statement_of_smallGroupProperties (gq : SurfaceGroupCocycleLayers.TorsionFreeNonabelianGroupStatement) (sm : SmallGroupProperties) (it : MotivicMarkedExtensions.CurveAtEachPlace.V.InfiniteOnThricePuncturedLine) : NoCommonZeroOnLevel := fun p _ X p2 A cc => (exists_formSeries_ne_zero_on_sheet p2 gq sm it cc).imp fun A₁ h => ⟨h.1, h.2.1, fun A₂ k d y l z => by
  have r0 := fun i => norm_pos_iff.2 (z i).2.1.2.2.2.2.2.1.1.2.2.2.1.1
  have zn := fun i => (z i).2.1.2.2.2.2.2.2.1
  have ex : ∀ b, MotivicMarkedExtensions.CurveAtEachPlace.V.IsResidueFree A₂ b → ∃ w : Fin k → ℂ_[p], ∀ i, ∃ φ, IsFormSeriesOnSheet A₂ b (y i) φ ∧ w i = ser (CurvesOverTowers.th φ) (y i).z := fun b o => by
    choose φ h using fun i => exists_lz_of_hz p2 (z i).2.1 o.1
    exact ⟨_, fun i => ⟨_, h i, rfl⟩⟩
  obtain ⟨w, ⟨b, o, u⟩, n⟩ := exists_mem_forall_ne_zero_of_add_closed₂ (S := {w | ∃ b, MotivicMarkedExtensions.CurveAtEachPlace.V.IsResidueFree A₂ b ∧ ∀ i, ∃ φ, IsFormSeriesOnSheet A₂ b (y i) φ ∧ w i = ser (CurvesOverTowers.th φ) (y i).z}) ((ex 0 ⟨l2_h0 (pure_le_nhds 0), fun _ _ _ _ _ => rfl⟩).imp fun w a => ⟨0, ⟨l2_h0 (pure_le_nhds 0), fun _ _ _ _ _ => rfl⟩, a⟩) (by
      rintro u ⟨b, o, s⟩ v ⟨b', o', s'⟩
      refine ⟨b + b', ⟨(baM A₂).add_mem o.1 o'.1, fun V c t m q => by rw [Pi.add_apply, o.2 V c t m q, o'.2 V c t m q, add_zero]⟩, fun i => ?_⟩
      obtain ⟨⟨φ, f, g⟩, φ', f', g'⟩ := And.intro (s i) (s' i)
      refine ⟨φ + φ', by simpa [IsFormSeriesOnSheet] using (l2_holds p X p2 A₂ _ _ _ _ _ _ _ f).2.1 1 _ _ _ f', ?_⟩
      rw [Pi.add_apply, g, g', show CurvesOverTowers.th (φ + φ') = CurvesOverTowers.th φ + (1 : ℂ_[p]) • CurvesOverTowers.th φ' from funext fun j => by simp [CurvesOverTowers.th, mul_add], (l2_lin (coeffBound_theta_of_pos (r0 i) f.1) (coeffBound_theta_of_pos (r0 i) f'.1) (r0 i).le norm_one.le).2 _ (zn i), one_mul]) fun i => by
      obtain ⟨b, o, φ, f, g⟩ := h.2.2 A₂ _ _ l (z i).1 (z i).2.1 (z i).2.2
      exact (ex b o).imp fun w a => ⟨⟨b, o, a⟩, (a i).elim fun ψ c => by rwa [c.2, (localForm_unique p2 c.1 f).2]⟩
  exact ⟨b, o, fun i q => (u i).elim fun φ c => n i (by rw [c.2, ← mul_dv_zero_eq_ser_th (r0 i) c.1.1 (zn i), q φ c.1 0 one_pos, mul_zero])⟩⟩
end ProPGrothendieck.CurvesOverTowers.V
