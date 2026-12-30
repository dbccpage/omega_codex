import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.DifferenceQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.KoszulCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.PowersExistence

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
theorem corner_smul_eq_mul_rowDerivative {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : ClosedCurveField p} (A : Cu Z Y.Q) (V : A.P) {ψ μ : Y.Q → ℂ_[p]} {c : Y.Q → ℂ_[p]⟦X⟧} (F : isCocycleFamilyOnUnitDisc (fun a => ψ a • ex (μ a)) c) (hm : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 μ) (s : ℂ_[p]) :
    IsFirstOrderDeformation₂ ψ (s • μ) (fun a => coeff 0 (c a)) (fun a => s * coeff 1 (c a)) ∧
      A.co ψ (s • μ) (fun a => coeff 0 (c a)) (fun a => s * coeff 1 (c a)) V = s * daT (fun a => ψ a • ex (μ a)) c A V 1 0 (Fin.last 1) := by
  have z := cocycle_sv_of_cocycleFamily F (y := 0) (by simp)
  simp only [mp_smul, mp_ex, zero_mul, exp_zero, mul_one] at z
  simp only [mp_at_zero] at z
  have zm : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (s • μ) := by simpa using twistedCocycle_smul_add hm (twistedCocycle_zero hm) s
  have D : IsFirstOrderDeformation₂ ψ (s • μ) (fun a => coeff 0 (c a)) (fun a => s * coeff 1 (c a)) := ⟨z, zm, continuous_const.mul (F.2.1.1 1), fun a b => by
    simp [(F.2.2.2.2 a b).2, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_expSeries₂, -coeff_zero_eq_constantCoeff]; ring⟩
  refine ⟨D, ?_⟩
  have r := co_rc A.mp ⊤ (ρ := fun a => !![ψ a, ψ a * (s • μ) a, s * coeff 1 (c a); 0, ψ a, coeff 0 (c a); 0, 0, 1]) (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
      fin_cases i <;> fin_cases j
      exacts [z.1, z.1.mul zm.2.1, D.2.2.1.continuousOn, continuousOn_const, z.1, z.2.1, continuousOn_const, continuousOn_const, continuousOn_const])
    (by simp [show ψ 1 = 1 from z.2.2.1, twistedCocycle_one_eq_zero hm, F.2.2.2.1, Matrix.one_fin_three]) fun a _ b _ => by
      have u := z.2.2.2 a trivial b trivial
      have v := D.2.2.2 a b
      dsimp only at u v
      rw [u.1, u.2, v, (zm.2.2.2 a trivial b trivial).2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have := congrFun (congrFun ((fieldNaturality_holds p Z Y.odd _ _ _ _ _ (jetRepresentation_continuous_on_unitDisc A F (y := 0) (by simp) 1 ⊤) V V.2).1 _ _ _ !![0, s, 0; 1, 0, 0; 0, 0, 1] r (gm_of_forall fun u => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, affineMultiplicationMatrix, series_rd_at_zero_eq_coeff, coeff_expSeries₂, coeff_succ_mul_X, coeff_zero_mul_X, -coeff_zero_eq_constantCoeff] <;> ring)) 0) 2
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Cu.co, daT, Function.comp_def] using this.symm
theorem rowDerivativeAnalytic_of_smallRepresentationBound (un3 : SmallRepresentationBound) : RowDerivativeAnalytic := by
  rintro p _ Y S O h x hx ch Z A - - rfl l m i j V hl hm
  have qe := characterDiscOfFreeGroup_holds
  have p1 := rw_p1 (p := p)
  have p0 := zero_lt_one.trans p1
  have pi1 := inv_lt_one_of_one_lt₀ p1
  have pz := (SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).1
  obtain ⟨δ, d0, H⟩ := norm_second_difference_le A un3 V
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hm.2.1
  obtain ⟨w, w0, hw⟩ := NormedField.exists_norm_lt ℂ_[p] (r := min δ 1 / ((|K| + 1) * p)) (by positivity)
  have zm : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (w • m) := by simpa using twistedCocycle_smul_add hm (twistedCocycle_zero hm) w
  have nm : ∀ a, ‖(w • m) a‖ * p ≤ min δ 1 := fun a => by
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    refine le_trans ?_ ((lt_div_iff₀ (by positivity)).1 hw).le
    have := (hK a trivial).trans (le_abs_self K)
    gcongr; linarith
  obtain ⟨μ, eμ⟩ : ∃ μ, μ = w • m := ⟨_, rfl⟩
  rw [← eμ] at zm nm
  have n1 := fun a => (nm a).trans (min_le_right _ _)
  choose c F cb c1 cv using exists_koszul_cocycle_family qe S hx ch i j zm n1
  obtain ⟨f, f1, f2, f3⟩ := exists_bounded_germ_at_one hl (φ := fun z ψ => z / w * daT (fun a => ψ.1 a • ex (μ a)) (c ψ) A V 1 0 (Fin.last 1)) fun n => by
    obtain ⟨N₀, -, k⟩ := koszulCocycle_eq_series_on_small_subgroup qe S hx ch hl i j n
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (N₀.isOpen.inter (isOpen_lt (f := fun u => (p : ℝ) ^ n * ‖l u‖) (g := fun _ => min δ (p : ℝ)⁻¹)
      (continuous_const.mul (continuousOn_univ.1 hl.1.2.1).norm) continuous_const)) ⟨N₀.one_mem, by simp [twistedCocycle_one_eq_zero hl.1, d0, p0]⟩
    obtain ⟨M, hM⟩ := H N.toOpenSubgroup
    have ne : ∀ k : ℕ, ‖(p : ℂ_[p]) ^ (k + (n + 2))‖ * p ^ (n + 2) = (p : ℝ)⁻¹ ^ k := fun k => by rw [norm_pow, padicComplex_norm_prime₆, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ p0.ne', one_pow, mul_one]
    refine valueSeriesSum_uniform_limit hx hl (qe p Y S _ h x hx ch).1 ch (fun k => isValueSeriesSum_difference_quotient (B := fun ψ => A.bz ψ (kc ⊤ x i ψ j) V) (fun l hl => isValueSeriesSum_bz_kc qe S hx ch hl A i j V) hl
      ⟨zm, fun u _ => (le_mul_of_one_le_right (norm_nonneg _) p1.le).trans (n1 u)⟩ ((ne k).trans_le (pow_le_one₀ (by positivity) pi1.le)) ((p : ℂ_[p]) ^ (k + (n + 2)) * w)⁻¹)
      (ε := fun k => ‖w‖⁻¹ * p ^ n * |M| * (p : ℝ)⁻¹ ^ k) (fun a b c => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) pi1.le c) (by positivity))
      (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) pi1).const_mul _) fun r z ψ o => ?_
    have e0 := pow_ne_zero (r + (n + 2)) pz
    have ne := ne r
    generalize (p : ℂ_[p]) ^ (r + (n + 2)) = ε at e0 ne
    have y1 : ‖ε * z‖ < (p : ℝ)⁻¹ ^ r := by
      rw [← ne, norm_mul]
      exact mul_lt_mul_of_pos_left (o.1.trans_lt (pow_lt_pow_right₀ p1 (by omega))) (norm_pos_iff.2 e0)
    have hy := y1.trans_le (pow_le_one₀ (by positivity) pi1.le)
    have := hM _ _ (F ψ) (fun a ha => ⟨?_, cb ψ a⟩) _ hy
    · simp only [jetField_zero_eq_form, cv ψ _ hy, cv ψ 0 (by simp), mp_smul, mp_ex, zero_mul, exp_zero, mul_one] at this
      rw [show z / w = (ε * w)⁻¹ * (ε * z) by field_simp, mul_assoc, ← mul_sub, norm_mul]
      refine (mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left (le_abs_self M) (by positivity))) (norm_nonneg _)).trans ?_
      calc _ = ‖w‖⁻¹ * ‖z‖ * |M| * ‖ε * z‖ := by have := norm_ne_zero_iff.2 e0; simp only [norm_inv, norm_mul]; field_simp
        _ ≤ _ := by have := o.1; gcongr
    obtain ⟨g, -, q⟩ := k a (hN ha).1
    have b : ‖z * l a‖ ≤ min δ (p : ℝ)⁻¹ := (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_right o.1 (norm_nonneg _)).trans (le_of_lt (hN ha).2))
    rw [← exp_norm ex_holds₂ Y.odd norm_one.le (b.trans (min_le_right _ _)), ← (q z ψ o).1] at b
    rw [show ψ.1 a • ex (μ a) - 1 = ψ.1 a • (ex (μ a) - 1) + (ψ.1 a - 1) • 1 by simp [smul_sub, sub_smul]]
    exact series_bounded_add zero_le_one (bd_smul_le (norm_le_one_of_norm_sub_one_lt_one norm_one.le ((b.trans (min_le_right _ _)).trans_lt pi1)) (coeff_bound_exp_sub_one ((nm a).trans (min_le_left _ _)) (n1 a)))
      (series_bounded_mono (series_bounded_smul _ series_bounded_one) zero_le_one le_rfl (by simpa using b.trans (min_le_left _ _)))
  refine ⟨f, f1, f2, fun z ψ hz e => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_character_eq_exp_mul_boundedHom hl hz
  obtain rfl : ψ = χ.1 := funext fun a => (e a).trans (hχ a trivial).symm
  obtain ⟨D, E⟩ := corner_smul_eq_mul_rowDerivative A V (F χ) zm (z / w)
  have c0 := cv χ 0 (by simp)
  have w1 := norm_pos_iff.1 w0
  simp only [mp_at_zero, zero_mul, exp_zero, mul_one] at c0
  rw [c0, show (z / w) • μ = z • m by rw [eμ, smul_smul, div_mul_cancel₀ _ w1]] at D E
  refine ⟨_, D, funext fun k => ?_, E.trans (f3 z χ hz hχ)⟩
  simp only [Function.comp, c1]
  simp [kv, eμ]; field_simp
end ProPGrothendieck.HyperbolicCurves
