import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.WeightOneKernel.Elements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (A : Cu X Y.Q) {O : Subgroup Y.Q} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h}
theorem y0_ev (U : cocyclesDeterminedByValues₂ p O x) (o : IsOpen (O : Set Y.Q)) (en : EnumeratesComplementOfPair₂ i e) {ψ c : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {V} (b : A.bz ψ (ψ - 1) V = 0) :
    (ψ (x i) - 1) ^ 2 * A.bz ψ c V = ∑ k, signedCocycleCoordinates x i e ψ c k * A.bz ψ (kc O x i ψ (e k)) V := by
  obtain ⟨a1, a2⟩ := q3_sum Y.odd A o (dp_z0 z) (signedCocycleCoordinates x i e ψ c) _ (fun k => U.k z i (e k)) .univ
  obtain ⟨-, b2⟩ := q3_sum Y.odd A o (dp_z0 z) ![(ψ (x i) - 1) ^ 2, -((ψ (x i) - 1) * c (x i))] ![c, ψ - 1] (Fin.forall_fin_two.2 ⟨z, dp_bd z⟩) .univ
  have := congrFun (b2.symm.trans ((((co_holds p X Y.odd A.t A.B A.J _ A.π A.mp ⟨O, o⟩).2 ψ _ a1).1 ψ _ (fun _ _ => rfl) fun u m => by
    have := cocycle_eq_sum_coordinates_mul_koszulCocycle U en z m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← this]
    simp; ring).symm.trans a2)) V
  simpa [b] using this
variable (S : NodalCurveWithGroup p Y.Q Y.g) (sx : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (cq : KernelValuesFinrank) (we : WeightsZeroAndOne₂)
include S sx ch tg nc cq we
theorem y0_wt (sl : SL) (ga : GaloisActionAndLayers) {ζ : CharacterSpace₂ p O} (t : Tr ζ) : ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ A.bz ζ.1 c ≠ 0 ∧ ∀ u ∈ weightOneKernelSet A O, ζ.1 u = 1 → c u = 0 := by
  classical
  have hp := Y.odd
  obtain ⟨c₀, z₀, n₀⟩ : ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ A.bz ζ.1 c ≠ 0 := by
    by_contra! H
    have a := Submodule.finrank_mono (show LinearMap.ker (formLinearMap (ζ.1 ∘ x - 1)) ≤ A.KernelCocycleValues O x ζ.1 from fun w u => let ⟨c, a, b⟩ := (symplectic_eq_zero_iff_exists_cocycle sx t w).1 u; Submodule.subset_span ⟨c, a, b, H c a⟩)
    have b := q3_dim (ζ.1 ∘ x - 1)
    rw [cq p Y S O h x sx ch X A tg nc ζ t] at a
    have h2 : 2 ≤ h := let ⟨_, _, c⟩ := sx.2; c.1
    omega
  obtain ⟨m, tr⟩ := t
  obtain ⟨K₀, hK₀⟩ := d1_ker ⟨O, sx.1⟩ ζ.2.1 tr
  obtain ⟨K₁, le, cK⟩ := ((ga p X hp _ A tg).2.2.1 K₀.toOpenSubgroup).2.1
  let K : OpenNormalSubgroup Y.Q := ⟨K₁, normal_of_ch cK⟩
  have hK : ∀ u ∈ K, u ∈ O ∧ ζ.1 u = 1 := fun u h => hK₀ u (le h)
  obtain ⟨I, _, k, E, hk, E1, E2, -, E4, E5⟩ := exists_weight_basis co_holds we hp A tg K
  have f0 := fun c a => E5 ζ.1 c a fun u h => (hK u h).2
  obtain ⟨T, fS, hS⟩ := nearOne_and (nearOne_and E4 ((ga p X hp _ A tg).2.2.1 K₁).1) (k2_root X m)
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 A.t A.mp.rc.1).2.1 0).1
  obtain ⟨W, hW⟩ := exists_openSubgroup_res_lift_stabilizer v.1 fS
  let H : Submodule ℂ_[p] (I → ℂ_[p]) := .ofLinearComb {a | ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ ∀ u ∈ K, E a u = c u} ⟨0, 0, ζ.2.1, by simp⟩ (by
    rintro a ⟨c, z, f⟩ a' ⟨c', z', f'⟩ b b'
    exact ⟨_, dp_lin b (-b') z z', fun u m => by simp [f u m, f' u m]⟩)
  obtain ⟨a, ha⟩ := E2 _ (d1_mono (fun u h => (hK u h).1) z₀ fun u h => (hK u h).2.symm)
  obtain ⟨c, z, hc⟩ := sl p I W k H hp (by
    rintro σ s0 w ⟨c, z, hw⟩
    obtain ⟨s, s1, -, rfl⟩ := hW σ s0
    obtain ⟨⟨a, κ, g, b⟩, d⟩ := hS s s1
    refine ⟨_, d1_mono (ψ' := ζ.1) le_rfl (dp_gal (galoisExtendCompletion_continuous (X.res s)) (dp_comp ch (dp_sym g.1) z)) fun u h => ?_, fun u h => ?_⟩
    · have := (ζ.2.1.2.2.2 _ ((ch _ (dp_sym g.1) u).2 h) _ (hK _ (b (κ.symm u))).1).1
      rw [(hK _ (b _)).2, mul_inv_cancel_left, κ.apply_symm_apply, mul_one] at this
      rw [Function.comp, ← this]
      exact (d _ (tr u h)).symm
    have h' := (cK _ (dp_sym g.1) u).2 h
    have := a κ g w _ h'
    rwa [κ.apply_symm_apply, hw _ h'] at this) (-1) a ⟨c₀, z₀, ha⟩
  refine ⟨c, z, fun o => n₀ ((f0 _ a ha).2 fun j n => by simpa [(hk j).resolve_left n] using (f0 _ _ hc).1 o j n), fun u b f => cocycle_eq_zero_of_vanishing_on_powers K₁ z b.1 f fun n o => ?_⟩
  rw [← hc _ o, E.pi_apply_eq_sum_univ, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with q
  swap
  · simp
  refine mul_eq_zero_of_right _ (b.2 K cK n _ o ⟨E1 _, nearOne_mono E4 fun s g κ G u o => ?_⟩)
  rw [← g κ G _ u o, pow_one]
  refine Eq.trans (congrFun (congrArg E (funext fun j' => ?_)) _) (congrFun (E.map_smul (cyclotomicScalar (X.res s)) _) _)
  rw [Pi.smul_apply, weightedGaloisAction, padicAbsGalois_smul_def]
  split_ifs with q'
  · rw [← q', q, map_one, mul_one, zpow_neg_one, smul_eq_mul, mul_inv_cancel₀ (cyclotomicScalar_ne_zero _)]
  · simp
theorem y0_nz (qe : CharacterDiscOfFreeGroup) (qw : ProperRingLawsAndGerms) (vr : VanishingOnSubdisc) (U : cocyclesDeterminedByValues₂ p O x) (R : ∀ i j u, u ∈ O → (fun ψ : CharacterSpace₂ p O => kc O x i ψ.1 j u) ∈ AnalyticFunctionAlgebra₂ p O) {y} (nz : IsSeenByHom p O y) (m : y ∈ CommonHomKernel O {l | A.HasWeight₂ O 1 l}) :
    ∃ (r : ℕ) (i : Ix h) (e : Fin r → Ix h) (ζ : CharacterSpace₂ p O) (k : _), EnumeratesComplementOfPair₂ i e ∧ Tr ζ ∧ (∀ u ∈ CommonHomKernel O {l | A.HasWeight₂ O 1 l}, ζ.1 u = 1) ∧ ζ.1 (x i) ≠ 1 ∧ kc O x i ζ.1 (e k) y ≠ 0 := by
  classical
  by_contra! H
  have hp := Y.odd
  obtain ⟨e1, -, e3⟩ := qe p Y S O h x sx ch
  have H1 : ∀ i j (ζ : CharacterSpace₂ p O), Tr ζ → (∀ u ∈ CommonHomKernel O {l | A.HasWeight₂ O 1 l}, ζ.1 u = 1) → kc O x i ζ.1 j y = 0 := fun i j ζ t o => by
    by_cases b : ∀ a, ζ.1 (x a) = 1
    · exact U.ex (U.k ζ.2.1 i j) ζ.2.1 (fun a => by simp [U.v ζ.2.1, kv, b]) m.1
    obtain ⟨a, b⟩ := not_forall.1 b
    obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair a
    simpa [H r a e ζ _ en t o b, o y m, sub_eq_zero, b] using cocycle_eq_sum_coordinates_mul_koszulCocycle U en (U.k ζ.2.1 i j) m.1
  obtain ⟨ι, hι⟩ := (e1 1).1 (by simp)
  have i1 : ∀ u ∈ O, ι.1 u = 1 := (((systemsCocyclesSecondHomology_holds p Y O).2 h x sx).2.2.1 _ _ _ _ ι.2.1 (d1_zero O) hι).1
  let N : Ix h → ℂ_[p] := fun j => NodalCurveWithGroup.hm O x (standardSymplecticMatrix₃ j) y
  have hv := fun w a => congrFun (Zc_hm_and_hm_comp₂ sx w).2 a
  have H2 : ∀ l, IsBoundedHom O l → (∀ u ∈ CommonHomKernel O {l | A.HasWeight₂ O 1 l}, l u = 0) → ∀ i j, l (x i) * N j = l (x j) * N i := fun l hl o i j => by
    have := y0_c1 (sub_mem (mul_mem (sub_mem (exp_mem_seriesOnDisc (hl.2 _ (U.m i))) (one_mem _)) (C_mem_seriesOnDisc (N j))) (mul_mem (sub_mem (exp_mem_seriesOnDisc (hl.2 _ (U.m j))) (one_mem _)) (C_mem_seriesOnDisc (N i))))
      (K := ‖(standardSymplecticMatrix₃ j : _ → ℂ_[p])‖ + ‖(standardSymplecticMatrix₃ i : _ → ℂ_[p])‖) (fun z b => ?_) (by positivity)
    · simpa [ex, coeff_rescale, coeff_one, sub_eq_zero] using this
    obtain ⟨ψ, f⟩ := k2_pt hp hl ι b
    have c0 := vr p Y S O h x sx ch _ l 0 _ hl one_pos (((qw p Y S O h x sx ch).2 l hl).1 _ (R i j y m.1)) o (H1 i j) _ z ψ (isExponentialOnLine_and_eq_one hp hl ι b (m := 0) (by simpa using i1) ψ f).1
      fun u a => by rw [f u a.1, i1 u a.1, o u a]; simp
    replace f : ∀ u ∈ O, ψ.1 u = NormedSpace.exp (z * l u) := fun u a => by rw [f u a, i1 u a, one_mul]
    have g : ∀ u ∈ O, ‖ψ.1 u - 1‖ ≤ ‖z‖ := fun u a => by
      have := ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ 0 (norm_mul_line_le_inv hl b a) (by simp)).2.1
      rw [NormedSpace.exp_zero, sub_zero, norm_mul] at this
      rw [f u a, this]
      exact mul_le_of_le_one_right (norm_nonneg _) (hl.2 u a)
    obtain ⟨c, c1, c2, c3⟩ := (e3 ψ.1 (kv i j (ψ.1 ∘ x - 1)) ψ.2.1).2 (by rw [symplecticForm_koszulVector]; ring)
    have l1 := dp_lin (ψ.1 (x i) - 1) (ψ.1 (x j) - 1) (Zc_hm_and_hm_comp₂ sx (standardSymplecticMatrix₃ j)).1 (Zc_hm_and_hm_comp₂ sx (standardSymplecticMatrix₃ i)).1
    have := norm_le_of_almost_additive_of_vanish_on_generators sx (η := ‖z‖ * (‖z‖ * (‖(standardSymplecticMatrix₃ j : _ → ℂ_[p])‖ + ‖(standardSymplecticMatrix₃ i : _ → ℂ_[p])‖))) (l1.2.1.sub c1.2.1) (fun u a v b => by
      have := (l1.2.2.2 u a v b).2
      simp only [Pi.one_apply, one_mul] at this
      simp only [Pi.sub_apply, this, (c1.2.2.2 u a v b).2]
      rw [show ∀ a b c d e : ℂ_[p], a + b - (c + e * d) - (a - c) - (b - d) = -((e - 1) * d) from fun _ _ _ _ _ => by ring, norm_neg, norm_mul]
      refine mul_le_mul (g u a) ((c3 v b).trans ((norm_sub_le _ _).trans ?_)) (norm_nonneg _) (norm_nonneg _)
      rw [norm_smul, norm_smul, mul_add]
      gcongr <;> exact g _ (U.m _)) (fun a => sub_eq_zero.2 ((congrArg₂ _ (congrArg _ (hv _ a)) (congrArg _ (hv _ a))).trans (congrFun c2 a).symm)) y m.1
    rw [Pi.sub_apply, U.ex c1 (U.k c1 i j) (fun a => (congrFun c2 a).trans (U.v c1 i j a).symm) m.1, show kc O x i ψ.1 j y = 0 from c0, sub_zero, f _ (U.m _), f _ (U.m _)] at this
    exact this
  obtain ⟨j, nj⟩ : ∃ j, N j ≠ 0 := by
    by_contra! n
    obtain ⟨-, l, z, a⟩ := nz
    refine a ((U.ex z (dp_sum .univ (fun j => sy (Pi.single j 1) (l ∘ x)) z fun j => (Zc_hm_and_hm_comp₂ sx (standardSymplecticMatrix₃ j)).1) (fun a => (congrFun (eq_sum_symplectic_single_smul (l ∘ x)) a).trans ?_) m.1).trans
      (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (n j)))
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hv (standardSymplecticMatrix₃ j) a).symm
  have H3 : ∀ l, A.HasWeight₂ O 1 l → l ∘ x ∈ Submodule.span ℂ_[p] {N} := fun l w => by
    obtain ⟨M, b⟩ := (O.isClosed_of_isOpen sx.1).isCompact.exists_bound_of_continuousOn w.1.2.1
    obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt ℂ_[p] (show 0 < (|M| + 1)⁻¹ by positivity)
    have := H2 _ ⟨dp_lin z 0 w.1 w.1, fun u a => by
      rw [zero_mul, sub_zero, norm_mul]
      exact (mul_le_mul z1.le ((b u a).trans ((le_abs_self M).trans (lt_add_one _).le)) (norm_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))⟩ fun u a => by simp [a.2 l w w.1]
    refine Submodule.mem_span_singleton.2 ⟨l (x j) / N j, funext fun a => mul_left_cancel₀ (norm_pos_iff.1 z0) ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, div_mul_eq_mul_div, ← mul_div_assoc, div_eq_iff nj]
    linear_combination this j a
  obtain ⟨_, _, e, l, _, -, -, he, hl, ex⟩ := we p X hp _ A tg ⟨⟨O, sx.1⟩, normal_of_ch ch⟩
  have a := (Submodule.finrank_mono (show ⊤ ≤ A.KernelCocycleValues O x ι.1 ⊔ Submodule.span ℂ_[p] {N} from fun w _ => by
    obtain ⟨a, b, -⟩ := ex _ (Zc_hm_and_hm_comp₂ sx w).1
    have : w = ∑ k, a.1 k • e k ∘ x + ∑ k, a.2 k • l k ∘ x := funext fun c => ((hv w c).symm.trans (b _ (U.m c))).trans (by simp)
    rw [this]
    exact Submodule.add_mem_sup (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, d1_mono le_rfl (he k).1.1 i1, rfl,
      (((co_holds p X hp A.t A.B A.J _ A.π A.mp ⟨O, sx.1⟩).2 _ _ (he k).1.1).1 _ _ (fun u o => (i1 u o).symm) fun _ _ => rfl).symm.trans (he k).2⟩))
      (sum_mem fun k _ => Submodule.smul_mem _ _ (H3 _ (hl k).1)))).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [cq p Y S O h x sx ch X A tg nc ι ⟨0, by simpa using i1⟩, finrank_span_singleton (fun o => nj (congrFun o j))] at a
  have h2 : 2 ≤ h := let ⟨_, _, c⟩ := sx.2; c.1
  simp at a
  omega
end
end ProPGrothendieck.HyperbolicCurves
