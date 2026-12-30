import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.ConnectionMatrixBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.EquivariantConnection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.ConnectionBound

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Z : LeafData₂AtEveryPrime p m} {lam ζ : Fin Z.M.h → ℂ_[p]} (hd : IsFixedTorsionPointAtEveryPrime Z lam ζ)
variable (hNu : CoordinateNormProperties p)
include hNu hd

omit hNu hd in
theorem level_radius_le_pow_mul_atEveryPrime (n : ℕ) (i : Fin (m + 1)) : rd p Z.R Z.δ n 0 i ≤ (p : ℝ) ^ n * Z.R := by
  have hR := m0_R_pos_atEveryPrime Z
  refine Fin.cases le_rfl (fun i => ?_) i
  simpa [rd] using mul_le_of_le_one_left (by positivity : 0 ≤ (p : ℝ) ^ n * Z.R) (Z.δ_le i)

theorem exists_levelNorm_shift_le_polyradiusGaussNorm_atEveryPrime (n1 : ℕ) : ∃ k : ℕ, n1 ≤ k ∧ ∀ n, ∀ f ∈ openDiscConvergentSubring p Z.M.h,
    m0_ν_atEveryPrime Z n (onL Z.G.io Z.β (shift p ζ f)) ≤ polyradiusGaussNorm (fun _ : Fin Z.M.h => torsionPointRadius p (n + k)) f := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨B, hB0, hB⟩ := exists_norm_linearForm_le Z.G.io_norm (m0_lin_atEveryPrime Z)
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (Z.R * B) hp
  obtain ⟨r', hr', -, hz⟩ := TransportRankOne.Res.exists_admissibleRadius_of_torsionPoint (torsion_exists_pow_prime_pow_eq_one_atEveryPrime hd) (s := 0) zero_lt_one
  obtain ⟨k1, hk1⟩ := MultivariableSenOperator.J.exists_le_rho_of_lt_one (p := p) hr'.2.1
  have hR := m0_R_pos_atEveryPrime Z
  refine ⟨k0 + k1 + n1 + 1, by omega, fun n f hf => ?_⟩
  have hY : ∀ l, m0_ν_atEveryPrime Z n (basisExpSubOne Z.β l) ≤ torsionPointRadius p (n + (k0 + k1 + n1) + 1) := fun l => by
    refine (hNu _ Z.G.io m _ Z.β Z.Q0 _ (m0_Lin_atEveryPrime Z) (m0_gen_atEveryPrime Z n)).2.2.2.1 (fun _ => Pi.single l 1) _ fun i => ?_
    calc _ ≤ (p : ℝ) ^ n * Z.R * B := mul_le_mul (level_radius_le_pow_mul_atEveryPrime n i) (hB _ _) (norm_nonneg _) (by positivity)
      _ ≤ (p : ℝ) ^ n * (p : ℝ) ^ k0 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk0.le (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hp.le (by omega)
  have hρ := MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) (n + (k0 + k1 + n1 + 1))
  have h := TransportRankOne.Res.shift_mem_and_gaussNorm_le (torsion_exists_pow_prime_pow_eq_one_atEveryPrime hd) (TransportRankOne.Res.rs_pos hρ)
    (fun i => (hz i).trans (hk1.trans (SenDataFromTilt.FormalGroupOperator.cyclotomicRadius_mono p _ _ (by omega)))) (hf _ hρ)
  exact (LeafRestrictionNorm.nu_leaf_restriction_le_polyradiusGaussNorm Z.Q0 Z.G.io_norm (m0_lin_atEveryPrime Z) (m0_gen_atEveryPrime Z n) _ h.1 hY).trans h.2

theorem levelNorm_iwasawa_image_le_one_atEveryPrime (n : ℕ) (g : padicIntMvPowerSeries p Z.M.h) : m0_ν_atEveryPrime Z n (iwasawaToTranslatedLeafAtEveryPrime hd g) ≤ 1 := by
  obtain ⟨k, -, h⟩ := exists_levelNorm_shift_le_polyradiusGaussNorm_atEveryPrime hd hNu 0
  have hρ := MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) (n + k)
  have h0 := (TransportRankOne.Res.rs_pos hρ).le
  rw [iwasawaToTranslatedLeaf_apply_atEveryPrime]
  refine (h n _ (zA_mem_H g)).trans (polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => mul_le_one₀ ?_
    (Finset.prod_nonneg fun _ _ => pow_nonneg h0 _)
    (Finset.prod_le_one₀ (fun _ _ => pow_nonneg h0 _) fun _ _ => pow_le_one₀ h0 hρ.2.1.le))
  rw [MvPowerSeries.coeff_map, W71.Fn.norm_zc_eq]; exact PadicInt.norm_le_one _

omit hd in
theorem exists_pos_le_levelNorm_bracket_sub_one_atEveryPrime (x : Fin Z.M.h → ℤ_[p]) (hx : br Z.β x - 1 ≠ 0) : ∃ c, 0 < c ∧ ∀ n, c ≤ m0_ν_atEveryPrime Z n (br Z.β x - 1) := by
  have hm : br Z.β x - 1 ∈ m0_S_atEveryPrime Z := sub_mem (character_mem_genericCharacterSums (Set.mem_univ _)) (one_mem _)
  have hs : ∀ n, m0_ν_atEveryPrime Z n (br Z.β x - 1) ≤ m0_ν_atEveryPrime Z (n + 1) (br Z.β x - 1) := fun n => by
    have h := ((hNu _ Z.G.io m _ Z.β Z.Q0 _ (m0_Lin_atEveryPrime Z) (m0_gen_atEveryPrime Z n)).2.1 (leafRadius_succ_atEveryPrime Z n ▸ m0_gen_atEveryPrime Z (n + 1)) _
      (holomorphic_of_mem_genericCharacterSums hm (m0_gen_atEveryPrime Z n))).2.1
    have e3 : m0_Φ_atEveryPrime Z (th p x) = br Z.β x := (m0_Φ_apply_atEveryPrime Z _).trans (tan_th_atEveryPrime Z.M (m0_hT_atEveryPrime Z) _)
    have e : sc p 1 (br Z.β x - 1) = m0_Φ_atEveryPrime Z (∑ k ∈ Finset.range p, th p x ^ k) * (br Z.β x - 1) := by
      simp only [map_sum, map_pow, e3]
      rw [geom_sum_mul, sc, ← seriesTwistRingHom_apply, map_sub, map_one, seriesTwistRingHom_apply, br, twist_expSeries, ← expSeries_nsmul]
      congr 2
      funext i
      simp
    rw [leafRadius_succ_atEveryPrime, e] at h
    rw [m0_ν_atEveryPrime, ← h]
    exact (m0_ν_mul_atEveryPrime Z hNu (n + 1) (m0_Φ_mem_atEveryPrime Z _) hm).trans_le
      (mul_le_of_le_one_left (m0_ν_nn_atEveryPrime Z hNu _ hm) (m0_ν_Φ_atEveryPrime Z _ _))
  refine ⟨m0_ν_atEveryPrime Z 0 (br Z.β x - 1), lt_of_le_of_ne (m0_ν_nn_atEveryPrime Z hNu 0 hm) fun h0 => hx ?_,
    fun n => monotone_nat_of_le_succ hs (Nat.zero_le n)⟩
  obtain ⟨C, hC⟩ := (isMultiplicativeSpectralNorm_levelZero_atEveryPrime Z hNu 0).2.2
  obtain ⟨T, g, -, e, hg⟩ := hC _ (hm _ (m0_gen_atEveryPrime Z 0))
  rw [← h0, mul_zero] at hg
  rw [e]
  exact Finset.sum_eq_zero fun a ha => by
    rw [eq_zero_of_Le (fun i => (m0_gen_atEveryPrime Z 0 i).1) le_rfl (hg a ha), mul_zero]

theorem exists_pos_le_levelNorm_leafMatrixData_D_atEveryPrime : ∃ c, 0 < c ∧ ∀ n, c ≤ m0_ν_atEveryPrime Z n (leafMatrixDataAtEveryPrime hd).D := by
  obtain ⟨c, hc, h⟩ := exists_pos_le_levelNorm_bracket_sub_one_atEveryPrime hNu ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) fun h0 =>
    m0_q_ne_atEveryPrime Z 0 (by rw [specialize_zero, LeafData₂AtEveryPrime.q, h0, mul_zero])
  refine ⟨c, hc, fun n => (h n).trans ?_⟩
  rw [← leafBoundaryCofactor_mul_D_atEveryPrime hd, m0_ν_mul_atEveryPrime Z hNu n (leafBoundaryCofactor_mem_atEveryPrime hd) (leafMatrixData_D_mem_atEveryPrime hd)]
  exact mul_le_of_le_one_left (m0_ν_nn_atEveryPrime Z hNu n (leafMatrixData_D_mem_atEveryPrime hd)) (levelNorm_iwasawa_image_le_one_atEveryPrime hd hNu n _)

omit hd in
theorem exists_levelNorm_correction_le_mul_pow_atEveryPrime : ∃ C, 0 ≤ C ∧ ∀ n, m0_ν_atEveryPrime Z n (lambdaOnLeafAtEveryPrime Z lam) ≤ C * (p : ℝ) ^ n := by
  have hR := m0_R_pos_atEveryPrime Z
  obtain ⟨y, hy⟩ : ∃ y : Fin (m + 1) → Z.G.CC, lambdaOnLeafAtEveryPrime Z lam = ∑ i, MvPowerSeries.C (y i) * MvPowerSeries.X i :=
    ⟨_, leafRestriction_sum_log _ _ lam⟩
  have hs : 0 ≤ ∑ i, ‖y i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(∑ i, ‖y i‖) * Z.R, by positivity, fun n => ?_⟩
  have hr := m0_Gen_nn (m0_gen_atEveryPrime Z n)
  refine (isMultiplicativeSpectralNorm_levelZero_atEveryPrime Z hNu n).2.1 _ _ (by positivity) (characterSumBound_of_polydiscBound (m0_add_atEveryPrime Z) (Set.mem_univ _) ?_)
  rw [hy]
  refine gaussLe_sum hr _ _ (by positivity) fun i _ => gaussLe_mono (gaussLe_mul hr (gaussLe_C _) (gaussLe_X hr i)) ?_
  rw [mul_assoc, mul_comm Z.R]
  exact mul_le_mul (Finset.single_le_sum (f := fun i => ‖y i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    (level_radius_le_pow_mul_atEveryPrime n i) (hr i) hs

theorem exists_levelNorm_leafConnectionMatrix_le_atEveryPrime : ∃ C, 0 ≤ C ∧ ∀ n i j, m0_ν_atEveryPrime Z n (leafConnectionMatrixAtEveryPrime hd i j) ≤ C * (p : ℝ) ^ n := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n1, c', hT⟩ := Z.M.T_bd
  obtain ⟨k, hk, h⟩ := exists_levelNorm_shift_le_polyradiusGaussNorm_atEveryPrime hd hNu n1
  obtain ⟨C, hC, hl⟩ := exists_levelNorm_correction_le_mul_pow_atEveryPrime (Z := Z) (lam := lam) hNu
  have hH : ∀ i j, Z.M.T i j ∈ openDiscConvergentSubring p Z.M.h := fun i j s hs => Z.M.T_hol s hs i j
  refine ⟨max ((p : ℝ) ^ ((k : ℝ) + c')) C, hC.trans (le_max_right _ _), fun n i j => ?_⟩
  have h1 : m0_ν_atEveryPrime Z n (onL Z.G.io Z.β (shift p ζ (Z.M.T i j))) ≤ max ((p : ℝ) ^ ((k : ℝ) + c')) C * (p : ℝ) ^ n := by
    refine (h n _ (hH i j)).trans ((hT _ (by omega) i j).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
    rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
    congr 1
    push_cast
    ring
  rw [leafConnectionMatrixAtEveryPrime, Matrix.add_apply, map_apply, diagonal_apply]
  have h2 := (((isMultiplicativeSpectralNorm_levelZero_atEveryPrime Z hNu n).1 _ (onL_shift_mem_S_atEveryPrime hd (hH i j) _ (m0_gen_atEveryPrime Z n))).2 _
    (lambdaOnLeaf_mem_S_atEveryPrime Z lam _ (m0_gen_atEveryPrime Z n))).2
  split_ifs
  · exact h2.trans (max_le h1 ((hl n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
  · rw [add_zero]; exact h1

theorem exists_levelZeroLeafModule_matrix_norm_le_atEveryPrime : ∃ la : ℝ, ∀ n i j, Z.Q0.nu (rd p Z.R Z.δ n 0) ((levelZeroLeafModuleAtEveryPrime hd).A i j) ≤
    la * Z.Q0.nu (rd p Z.R Z.δ n 0) Z.q ^ (levelZeroLeafModuleAtEveryPrime hd).N := by
  obtain ⟨c, hc, hD⟩ := exists_pos_le_levelNorm_leafMatrixData_D_atEveryPrime hd hNu
  obtain ⟨C, hC, hT⟩ := exists_levelNorm_leafConnectionMatrix_le_atEveryPrime hd hNu
  have hR := m0_R_pos_atEveryPrime Z
  refine ⟨C / (Z.R * c), fun n i j => ?_⟩
  have hX : (MvPowerSeries.X 0 : PS m Z.G.CC) ∈ m0_S_atEveryPrime Z := X_mem_genericCharacterSums (m0_add_atEveryPrime Z) (Set.mem_univ _) 0
  have e : (levelZeroLeafModuleAtEveryPrime hd).A i j = Z.q * leafBoundaryCofactorAtEveryPrime hd * ∑ l, iwasawaToTranslatedLeafAtEveryPrime hd (-(iwasawaAlgebraRelationDataAtEveryPrime Z.M Z.r0).P i l) * leafConnectionMatrixAtEveryPrime hd j l := by
    show -(Z.q * leafBoundaryCofactorAtEveryPrime hd) * ((leafMatrixDataAtEveryPrime hd).P * (leafConnectionMatrixAtEveryPrime hd)ᵀ) i j = _
    simp only [leafMatrixDataAtEveryPrime, vectorRelationData.map_P, mul_apply, map_apply, transpose_apply, map_neg, neg_mul, Finset.sum_neg_distrib,
      mul_neg]
  have h1 := m0_ν_sum_atEveryPrime Z hNu n Finset.univ (fun l => iwasawaToTranslatedLeafAtEveryPrime hd (-(iwasawaAlgebraRelationDataAtEveryPrime Z.M Z.r0).P i l) * leafConnectionMatrixAtEveryPrime hd j l)
    (K := C * (p : ℝ) ^ n) (by positivity) fun l _ => ⟨mul_mem (iwasawaToTranslatedLeaf_mem_S_atEveryPrime hd _) (leafConnectionMatrix_mem_atEveryPrime hd j l), by
      rw [m0_ν_mul_atEveryPrime Z hNu n (iwasawaToTranslatedLeaf_mem_S_atEveryPrime hd _) (leafConnectionMatrix_mem_atEveryPrime hd j l)]
      exact (mul_le_of_le_one_left (m0_ν_nn_atEveryPrime Z hNu n (leafConnectionMatrix_mem_atEveryPrime hd j l)) (levelNorm_iwasawa_image_le_one_atEveryPrime hd hNu n _)).trans (hT n j l)⟩
  have hq : m0_ν_atEveryPrime Z n Z.q = m0_ν_atEveryPrime Z n (MvPowerSeries.X 0) * m0_ν_atEveryPrime Z n (leafBoundaryCofactorAtEveryPrime hd) * m0_ν_atEveryPrime Z n (leafMatrixDataAtEveryPrime hd).D := by
    rw [eq_leafBoundaryQuotient_mul_D_atEveryPrime hd, m0_ν_mul_atEveryPrime Z hNu n (leafBoundaryQuotient_mem_atEveryPrime hd) (leafMatrixData_D_mem_atEveryPrime hd), leafBoundaryQuotientAtEveryPrime, m0_ν_mul_atEveryPrime Z hNu n hX (leafBoundaryCofactor_mem_atEveryPrime hd)]
  have hq0 := m0_ν_nn_atEveryPrime Z hNu n (m0_q_mem_atEveryPrime Z)
  have hG0 := m0_ν_nn_atEveryPrime Z hNu n (leafBoundaryCofactor_mem_atEveryPrime hd)
  have h2 : (p : ℝ) ^ n * Z.R * m0_ν_atEveryPrime Z n (leafBoundaryCofactorAtEveryPrime hd) * c ≤ m0_ν_atEveryPrime Z n Z.q := by
    rw [hq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (m0_ν_s_atEveryPrime Z hNu n) hG0) (hD n) hc.le
      (mul_nonneg (m0_ν_nn_atEveryPrime Z hNu n hX) hG0)
  show m0_ν_atEveryPrime Z n _ ≤ _ * m0_ν_atEveryPrime Z n Z.q ^ 2
  rw [e, m0_ν_mul_atEveryPrime Z hNu n (mul_mem (m0_q_mem_atEveryPrime Z) (leafBoundaryCofactor_mem_atEveryPrime hd))
    (sum_mem fun l _ => mul_mem (iwasawaToTranslatedLeaf_mem_S_atEveryPrime hd _) (leafConnectionMatrix_mem_atEveryPrime hd j l)), m0_ν_mul_atEveryPrime Z hNu n (m0_q_mem_atEveryPrime Z) (leafBoundaryCofactor_mem_atEveryPrime hd)]
  calc _ ≤ m0_ν_atEveryPrime Z n Z.q * m0_ν_atEveryPrime Z n (leafBoundaryCofactorAtEveryPrime hd) * (C * (p : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C / (Z.R * c) * (m0_ν_atEveryPrime Z n Z.q * ((p : ℝ) ^ n * Z.R * m0_ν_atEveryPrime Z n (leafBoundaryCofactorAtEveryPrime hd) * c)) := by field_simp
    _ ≤ _ := by rw [sq]; gcongr

omit hd in
theorem levelZeroModuleExists_holds_atEveryPrime : LevelZeroModuleExistsAtEveryPrime p := fun _ _ _ _ hd =>
  ⟨levelZeroLeafModuleAtEveryPrime hd, levelZeroLeafModule_connection_equivariant_atEveryPrime hd, fun a ψ => ⟨in_iff_mem_W1_and_apply_r0_eq_zero_atEveryPrime hd a ψ, in_na_and_na_sub_na_mem_W0_atEveryPrime hd a ψ⟩, exists_levelZeroLeafModule_matrix_norm_le_atEveryPrime hd hNu⟩

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.S
