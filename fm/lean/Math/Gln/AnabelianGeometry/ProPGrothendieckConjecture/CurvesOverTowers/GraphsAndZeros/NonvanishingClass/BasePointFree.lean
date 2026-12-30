import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PairsNearIdentity.IsolatedZeros

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {d : SheetWithZero 2 X} (p2 : p ≠ 2)
include p2
theorem exists_Lz_of_Pn (z : IsPointOnSheet A d) {b} (h : A.IsPadicClass p b) : ∃ φ, IsFormSeriesOnSheet A b d φ := by
  obtain ⟨c, φ, o⟩ := z.2.2.2.2.2.1.2 b h
  obtain rfl := (((l1_holds p X p2 A _ _ _ _ o.2.1).2 p X.ζ _ X.ep h).2 c _ o.2).1.2 fun s m r => Hz_apply_eq_zero_of_mem_K h (Subgroup.mem_sInf.2 fun H k => k.2.2 _ o.2.1.2.2.2.1.2.1.1.1 z.2.2.2.2.1 s m r)
  exact ⟨φ, o⟩
theorem exists_algebraic_common_zero (z : IsPointOnSheet A d) (h : ∀ b, A.IsPadicClass p b → FormVanishesToOrder A b d 1) : ∃ W ∈ d.P, ∀ b a, A.HasValueAtPlace₅ (d.τ 1 - X.c (X.ev W (d.τ 1))) W b a → a = 0 := by
  obtain ⟨k, e, -, sp⟩ := (smallTowerSecondLemma_holds p X p2 A).1
  choose φ u using fun i => exists_Lz_of_Pn p2 z ((sp _).2 (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨-, -, -, -, nc, al, zn, z0⟩ := id z
  have sh := al.1
  have r0 := norm_pos_iff.2 sh.2.2.2.1.1
  obtain ⟨T, fT, hT⟩ := nearOne_inter (levelsRanksParameters_holds p X p2 A).2.2.1 (R' := (· ∈ X.PointwiseFixingSubgroup {d.τ 1, d.b, X.c d.ρ})) ⟨_, Set.toFinite _, fun _ => id⟩
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer sh.2.2.2.1.2.1.1.1 fT
  obtain ⟨a, ⟨a0, an⟩, va⟩ := exists_algebraic_point_sum_eq_zero d.z (F := fun i => ser (CurvesOverTowers.th (φ i))) (fun i => analyticAt_hnS (coeffBound_theta_of_pos r0 (u i).1) (norm_lt_prime_mul_of_norm_le r0 zn)) (S := Set.univ) U (by
      intro σ o w _
      obtain ⟨s, s1, s2, s3⟩ := hU _ (inv_mem o)
      obtain ⟨n, f⟩ := hT s s1
      refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
      have k := l2_nat p2 (u i) n
      have f' := mem_Fx_iff_forall_apply_eq.1 f
      rw [f' (d.τ 1) (by simp), f' d.b (by simp), s2, show X.res s d.ρ = d.ρ from X.c.injective ((c_res_eq_apply_c _ d.ρ).trans (f' _ (by simp))), s3] at k
      have q := galois_smul_series_theta r0 k.1 zn σ
      rw [← mul_dv_zero_eq_ser_th r0 k.1 zn, h _ k.2.2.1 _ k 0 one_pos, mul_zero, padicAbsGalois_smul_def, map_zero] at q
      refine Eq.trans (congrArg (fun ψ => ser (CurvesOverTowers.th ψ) (σ • d.z)) (funext fun j => ?_)) q.symm
      rw [← padicGalois_mul_smul, mul_inv_cancel]
      exact (instMulSemiringActionAbsGaloisPadicComplex.one_smul _).symm)
    (P := fun y => y ≠ 0 ∧ ‖y‖ ≤ ‖d.ρ‖) ((eventually_ne_nhds z0).and (by simpa using (IsUltrametricDist.isOpen_closedBall (0 : ℂ_[p]) r0.ne').eventually_mem (mem_closedBall_zero_iff.2 zn)))
  obtain ⟨W, w, rfl⟩ := (sh.2.2.2.1.2.2.2.1 a (by simpa [sh.2.2.1] using (norm_algebraMap' ℂ_[p] a).symm.trans_le an)).2.1
  refine ⟨W, w, fun b x v => ?_⟩
  have hb : A.IsPadicClass p b := let ⟨_, _, _, o, _⟩ := v; o.2.2.1
  obtain ⟨ψ, l⟩ := exists_Lz_of_Pn p2 z hb
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp b).1 hb)
  have := sum_mul_series_theta_eq_zero_of_sum_class_eq_zero p2 (e := Sum.elim e fun _ : Unit => b) (φ := Sum.elim φ fun _ => ψ) (w := Sum.elim (fun i => zC p (y i)) fun _ => -1) al (Sum.rec u fun _ => l) (fun s _ => by
    simp [← hy]) an
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, va _ (Set.mem_univ _), zero_add, Fintype.sum_unique, ← ev_mul_value_eq_series_theta p2 l nc w v, neg_mul, one_mul, neg_eq_zero] at this
  exact (mul_eq_zero.1 this).resolve_left a0
theorem exists_level_base_point_free (hy : A.IsHyperbolic₂) : ∃ D, A.IsCoveringWithSameCusps D ∧ ∀ d, IsPointOnSheet D d → ∃ b, D.IsPadicClass p b ∧ ¬ FormVanishesToOrder D b d 1 := by
  have L := levelsRanksParameters_holds p X p2
  have sn : Birational₂.IsSubnormalUpToFiniteIndex 0 (⊤ : Subgroup (padicAbsGaloisGroup p)) := rfl
  obtain ⟨σ, -, -, σ1⟩ := (smallGroupProperties_holds p p2).2.1 ⊤ (smallGroupProperties_holds p p2).2.2.1 isClosed_univ
  obtain ⟨D, dl, dp⟩ := im_of levelsRanksParameters_holds p X p2 A hy 0 ⊤ sn fun o => σ1 (o.le (Subgroup.mem_top σ))
  obtain ⟨Y, S, E, cp, io⟩ := dp D le_rfl
  obtain ⟨O, -, ch, big⟩ := bigLayersCofinal_holds p X Y S E cp.1 cp.2.1 _ ⊤ ∅ ⊤ sn io Set.finite_empty
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨i⟩ : Nonempty (Ix h) := let ⟨_, _, c⟩ := sx.2; ⟨.inl ⟨0, zero_lt_two.trans_le c.1⟩⟩
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  obtain ⟨ζ, tr, bz⟩ := big h x r i e sx en
  have dH := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds sx ch (fun i j => (koszulCocycleRows_holds p Y S O h x sx ch X E i j).1) i
  obtain ⟨K, hK⟩ := go_ker O.isOpen tr
  obtain ⟨H₂, o₂, r₂⟩ := go_op cp K
  obtain ⟨D₂, d₂, rfl⟩ := (L D).1 _ o₂
  refine ⟨D₂, hz_le p2 dl d₂, fun d z => by_contra fun n => ?_⟩
  obtain ⟨W, w, q⟩ := exists_algebraic_common_zero p2 z fun b h => by_contra fun o => n ⟨b, h, o⟩
  have sh := z.2.2.2.2.2.1.1
  obtain ⟨t, ρ₁, b₁, sh₁⟩ := ((L D).2.2.2.1 W w.1.1).1
  obtain ⟨j, k, e₀, a₀, w₀, c₀, -, -, -, v₀, n₀⟩ := sheetCentre_of j_g localExpansionComparison_holds p Y S O h x sx ch X E cp.1 cp.2.1 D D₂ ζ _ W ρ₁ b₁ cp.2.2 d₂ tr ⟨_, dH.U.m i, bz.1⟩
    (fun s => (r₂ s).trans ((and_congr_right' (hK _)).trans and_assoc.symm)) sh₁
  refine n₀ (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_)
  obtain ⟨_, _, _, o, -⟩ := id (v₀ i)
  obtain ⟨u, u0, c⟩ := (l2_holds p X p2 D₂ _ _ _ _ _ _ _ o).2.2.2.2 _ _ _ (sheet_recentre_at_place_and_places_subset p2 sh z.2.2.2.2.1 w sh.2.2.2.1.1 le_rfl).2.1
  exact (mul_eq_zero.1 (q _ _ ((c _ _).1 (v₀ i)))).resolve_left ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 u0)
end ProPGrothendieck.CurvesOverTowers
