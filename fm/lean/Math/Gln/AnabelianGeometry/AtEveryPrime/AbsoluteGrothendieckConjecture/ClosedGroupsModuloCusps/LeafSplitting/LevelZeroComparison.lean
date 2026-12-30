import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.LevelZeroComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.LeafComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.LeafCoboundaries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1 AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent AbsoluteGrothendieck.IwasawaAlgebraModules

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
  {Z : LeafData₂AtEveryPrime p m} {lam ζ : Fin Z.M.h → ℂ_[p]} (hd : IsFixedTorsionPointAtEveryPrime Z lam ζ)
include hd

section
variable (a : Fin m → ℕ∞)

theorem exists_spectralNormBound_nabla_atEveryPrime (n : ℕ) {ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (hψ : ∃ K, (LcAtEveryPrime Z lam ζ a).Bd (rd p Z.R Z.δ n a) ψ K) :
    ∃ K, (LcAtEveryPrime Z lam ζ a).Bd (rd p Z.R Z.δ n a) ((LcAtEveryPrime Z lam ζ a).na ψ) K := by
  have hr := fun i => (m1_gen_atEveryPrime Z n a i).1
  obtain ⟨K1, h1⟩ := exists_bd_nabla (LeafWithoutCorrectionAtEveryPrime Z ζ a) (leaf_admissible_atEveryPrime hd a).d_th hr (specializedExponent_add_atEveryPrime Z a) rfl
    (exists_norm_weight_mul_linearForm_le Z.tan.1 (specializedExponent_eq_sum_single_atEveryPrime Z a) (leafRadius_nonneg_atEveryPrime Z n a) _)
    (fun l k => onL_mem Z.tan.1 (specializedExponent_eq_sum_single_atEveryPrime Z a) hr _ (shift_H (torsion_exists_pow_prime_pow_eq_one_atEveryPrime hd) fun ρ hρ => Z.M.T_hol ρ hρ l k)) hψ
  obtain ⟨K, hK⟩ := hψ
  obtain ⟨K2, h2⟩ := onL_mem Z.tan.1 (specializedExponent_eq_sum_single_atEveryPrime Z a) hr _ (sum_log_mem_H lam)
  rw [leafWithCorrection_na_eq_na_sub_smul_atEveryPrime, lambdaOnLeafAtEveryPrime, specialize_leafRestriction]
  exact ⟨_, classNormLe_sub (LcAtEveryPrime Z lam ζ a) (leafRadius_nonneg_atEveryPrime Z n a) h1 (classNormLe_smul (LcAtEveryPrime Z lam ζ a) (leafRadius_nonneg_atEveryPrime Z n a) expSeries_mul_expSeries (specializedExponent_add_atEveryPrime Z a)
    (NLe_sK_inv_mul (hr 0) (NLe_of_HLe h2)) hK)⟩

theorem exists_spectralNormBound_polynomial_atEveryPrime (n : ℕ) (P : Polynomial Z.G.CC) {ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC}
    (hψ : ∃ K, (LcAtEveryPrime Z lam ζ a).Bd (rd p Z.R Z.δ n a) ψ K) :
    ∃ K, (LcAtEveryPrime Z lam ζ a).Bd (rd p Z.R Z.δ n a) ((LcAtEveryPrime Z lam ζ a).pol P ψ) K := by
  have hr' := leafRadius_nonneg_atEveryPrime Z n a
  have h1 : ∀ k, ∃ K, (LcAtEveryPrime Z lam ζ a).Bd (rd p Z.R Z.δ n a) ((LcAtEveryPrime Z lam ζ a).na^[k] ψ) K := fun k => by
    induction k with
    | zero => exact hψ
    | succ k ih => rw [Function.iterate_succ_apply']; exact exists_spectralNormBound_nabla_atEveryPrime hd a n ih
  refine Finset.sum_induction _ (fun φ => ∃ K, (LcAtEveryPrime Z lam ζ a).Bd (rd p Z.R Z.δ n a) φ K)
    (fun _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, classNormLe_add _ hr' h h'⟩)
    ⟨0, Bd_of_mem_W0 _ (Submodule.zero_mem _) 0⟩ fun k _ => ?_
  obtain ⟨K, hK⟩ := h1 k
  exact ⟨_, classNormLe_smul _ hr' expSeries_mul_expSeries (specializedExponent_add_atEveryPrime Z a) (NLe_of_HLe (HLe_C (additiveForm_apply_zero (specializedExponent_add_atEveryPrime Z a)) _)) hK⟩

theorem leaf_boundary_mem_level_ring_atEveryPrime (n : ℕ) (k : Fin Z.M.R) : (LcAtEveryPrime Z lam ζ a).d k ∈ levelZeroRingAtEveryPrime Z n a := by
  rw [leafWithCorrection_d_atEveryPrime hd]; exact specialize_mem_levelZeroRing_atEveryPrime Z n a (iwasawaToTranslatedLeaf_mem_S_atEveryPrime hd _)

theorem exists_leaf_boundary_mul_eq_atEveryPrime (n : ℕ) : ∃ S ∈ levelZeroRingAtEveryPrime Z n a, (LcAtEveryPrime Z lam ζ a).d Z.r0 * S = levelCharSubOneAtEveryPrime Z a := by
  refine ⟨sp a (leafBoundaryCofactorAtEveryPrime hd), specialize_mem_levelZeroRing_atEveryPrime Z n a (leafBoundaryCofactor_mem_atEveryPrime hd), ?_⟩
  rw [leafWithCorrection_d_atEveryPrime hd, ← specialize_mul, mul_comm]
  refine (congrArg (sp a) (leafBoundaryCofactor_mul_D_atEveryPrime hd)).trans ?_
  rw [← specializeRingHom_apply, map_sub, map_one, specializeRingHom_apply, specialisation_bracket_eq_bracket_zb, levelCharSubOneAtEveryPrime]

theorem polynomial_connections_sub_mem_W0_atEveryPrime (W : Z.M0) (h0 : IsLevelZeroQuotientModuleAtEveryPrime Z lam ζ W) (P : Polynomial Z.G.CC) {φ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (hφ : W.In a φ) :
    W.pol Z.B.wt a P φ - (LcAtEveryPrime Z lam ζ a).pol P φ ∈ (LcAtEveryPrime Z lam ζ a).W0 := by
  have h1 : ∀ k, W.In a ((W.na Z.B.wt a)^[k] φ) ∧ (W.na Z.B.wt a)^[k] φ - (LcAtEveryPrime Z lam ζ a).na^[k] φ ∈ (LcAtEveryPrime Z lam ζ a).W0 := fun k => by
    induction k with
    | zero => exact ⟨hφ, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h2 := (h0.2.1 a _).2 ih.1
      refine ⟨h2.1, ?_⟩
      have := Submodule.add_mem _ h2.2 (leafWithCorrection_na_mem_W0_atEveryPrime hd a _ ih.2)
      rwa [nabla_row_sub, sub_add_sub_cancel] at this
  rw [LeafModuleData.pol, LeafModule₂.pol, Polynomial.sum, Polynomial.sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun k _ => by rw [← smul_sub]; exact Submodule.smul_mem _ _ (h1 k).2

end
variable {n : ℕ} {a : Fin m → ℕ∞}

theorem exists_bounded_coords_div_boundary_atEveryPrime (hC : ComparisonStatementAtEveryPrime p) (hN : CoordinateNormProperties p) (ok : FiniteEntriesLe n a) : ∃ c, ∀ z K, 0 ≤ K →
    (∃ f g : PS m Z.G.CC, sp a f = f ∧ sp a g = g ∧ g ≠ 0 ∧ z * ik g = ik f) →
    NLe (zb a Z.β) (rd p Z.R Z.δ n a) z K → ∃ y : Fin Z.Nx → LeafSeriesFractionField m Z.G.CC, (∀ k, higherLevelBoundedFractionAtEveryPrime Z n a (y k) (c * K)) ∧
      ∑ k, ik (br (zb a Z.β) (Z.ξ k)) * y k = z / (LcAtEveryPrime Z lam ζ a).dK Z.r0 := by
  obtain ⟨C, hC0, h⟩ := higherLevelNorm_component_le_atEveryPrime Z hC ok
  obtain ⟨S, hS, eS⟩ := exists_leaf_boundary_mul_eq_atEveryPrime hd a n
  have V := ultrametricNorm_levelZeroRing_atEveryPrime Z n a
  have V1 := ultrametricNorm_higherLevelRing_atEveryPrime Z n a
  refine ⟨C * levelZeroNormAtEveryPrime Z n a S / higherLevelNormAtEveryPrime Z n a (levelCharSubOneAtEveryPrime Z a), fun z K hK ⟨f, g, hf, hg, g0, e1⟩ ⟨b, u, e, hu⟩ => ?_⟩
  have hH := HLe_tr (leafRadius_nonneg_atEveryPrime Z n a) (exists_zb_eq_form (m1_add_atEveryPrime Z) a) hu
  have hu0 : u ∈ levelZeroRingAtEveryPrime Z n a := mem_specializedHolomorphicRing.2 ⟨⟨_, hH⟩, specialize_eq_self_of_fraction_atEveryPrime Z hf hg g0 e1 e⟩
  have hν := coordinateNorm_le_of_holomorphicBound Z.Q0 (m1_gen_atEveryPrime Z n a) (mul_nonneg hK (pow_nonneg (leafRadius_nonneg_atEveryPrime Z n a 0) b)) hH
  obtain ⟨v, hv, ev⟩ := exists_higherLevelRing_decomposition_atEveryPrime Z hC ok (Subring.mul_mem _ hu0 hS)
  have hX : (MvPowerSeries.X 0 : PS m Z.G.CC) ∈ higherLevelRingAtEveryPrime Z n a := X_zero_mem_specializedHolomorphicRing
  have hD := V1.pos _ (levelCharSubOne_mem_higherLevelRing_atEveryPrime Z n a) (levelCharSubOne_ne_zero_atEveryPrime Z a)
  have g1 : MvPowerSeries.X 0 ^ b * levelCharSubOneAtEveryPrime Z a ≠ 0 := mul_ne_zero (pow_ne_zero _ (mvPowerSeries_X_ne_zero₂ 0)) (levelCharSubOne_ne_zero_atEveryPrime Z a)
  refine ⟨fun k => ik (v k) / ik (MvPowerSeries.X 0 ^ b * levelCharSubOneAtEveryPrime Z a), fun k => ⟨v k, _, hv k,
    Subring.mul_mem _ (Subring.pow_mem _ hX b) (levelCharSubOne_mem_higherLevelRing_atEveryPrime Z n a), g1, div_mul_cancel₀ _ (toFraction_ne_zero g1), ?_⟩, ?_⟩
  · have h1 := h v hv k
    rw [← ev, V.mul _ hu0 _ hS] at h1
    rw [V1.mul _ (Subring.pow_mem _ hX b) _ (levelCharSubOne_mem_higherLevelRing_atEveryPrime Z n a), ultrametricMulNorm_pow V1 hX, (level_norms_X_zero_atEveryPrime Z n a hN).2]
    calc _ ≤ C * (K * rd p Z.R Z.δ n a 0 ^ b * levelZeroNormAtEveryPrime Z n a S) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν (V.nn _)) hC0)
      _ = _ := by field_simp
  · have h1 := congrArg (ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) ev
    have h2 := toFraction_ne_zero (leafWithCorrection_d_r0_ne_zero_atEveryPrime hd a)
    simp only [map_sum, map_mul] at h1
    simp only [← mul_div_assoc, ← Finset.sum_div, ← h1]
    rw [LeafModule₂.dK, div_eq_div_iff (toFraction_ne_zero g1) h2, ← e, ← eS, map_mul, map_mul, map_pow, fractionCoord_eq_X_zero]
    ring

omit hd in
theorem returnToLevelZero_of_comparison_atEveryPrime (hC : ComparisonStatementAtEveryPrime p) (hN : CoordinateNormProperties p) : ReturnToLevelZeroAtEveryPrime p := fun m Z lam ζ W W' μ hd h0 h1 ⟨Γ, a0, n2, hS⟩ => by
  refine ⟨Γ, a0, n2, fun n a ok ha hn => ?_⟩
  obtain ⟨K0, hK0⟩ := hS n a ok ha hn
  obtain ⟨c, hin⟩ := exists_bounded_coords_div_boundary_atEveryPrime hd hC hN ok
  obtain ⟨ce, -, hce⟩ := exists_higherLevelBoundedFraction_matrix_atEveryPrime Z n a W' W'.e_mem
  obtain ⟨cs, -, hs⟩ := sm_bounded_atEveryPrime Z hC ok
  obtain ⟨co, hout⟩ := normBound_of_levelZeroBoundedFraction_atEveryPrime Z hN n a
  have V := ultrametricNorm_levelZeroRing_atEveryPrime Z n a
  obtain ⟨cd, -, hdd⟩ := exists_uniform_boundedFraction V (LcAtEveryPrime Z lam ζ a).dK fun i => ⟨_, fraction_bound_toFraction V (leaf_boundary_mem_level_ring_atEveryPrime hd a n i) le_rfl⟩
  have d0 : (LcAtEveryPrime Z lam ζ a).dK Z.r0 ≠ 0 := toFraction_ne_zero (leafWithCorrection_d_r0_ne_zero_atEveryPrime hd a)
  have hW0 := leafWithCorrection_na_mem_W0_atEveryPrime hd a
  refine ⟨co * cs * K0 * ce * c * cd, fun P B ψ K hP hψ hfr hB => ?_⟩
  rcases lt_or_ge K 0 with hK | hK
  · exact Bd_of_mem_W0 _ (connectionPolynomial_mem_of_stable _ _ hW0 P (mem_W0_of_cross _ (fun e => d0 (congrFun e _)) fun i j =>
      eq_zero_of_NLe (fun i => (m1_gen_atEveryPrime Z n a i).1) hK.le (hB i j))) _
  have hfz : ∀ l, ∃ f g : PS m Z.G.CC, sp a f = f ∧ sp a g = g ∧ g ≠ 0 ∧
      (ψ l * (LcAtEveryPrime Z lam ζ a).dK Z.r0 - ψ Z.r0 * (LcAtEveryPrime Z lam ζ a).dK l) * ik g = ik f := fun l => by
    obtain ⟨f, g, hf, hg, g0, e⟩ := hfr l
    obtain ⟨f', g', hf', hg', g0', e'⟩ := hfr Z.r0
    refine ⟨f * g' * (LcAtEveryPrime Z lam ζ a).d Z.r0 - f' * g * (LcAtEveryPrime Z lam ζ a).d l, g * g', ?_, by rw [specialize_mul, hg, hg'],
      mul_ne_zero g0 g0', ?_⟩
    · rw [← specializeRingHom_apply, map_sub, specializeRingHom_apply, specializeRingHom_apply]
      simp only [specialize_mul, hf, hg, hf', hg', (mem_specializedHolomorphicRing.1 (leaf_boundary_mem_level_ring_atEveryPrime hd a n _)).2]
    · simp only [map_sub, map_mul, ← e, ← e', LeafModule₂.dK]; ring
  choose y hy ey using fun l => hin _ K hK (hfz l) (hB l Z.r0)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ - (ψ Z.r0 / (LcAtEveryPrime Z lam ζ a).dK Z.r0) • (LcAtEveryPrime Z lam ζ a).dK := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC,
      x = fun i => y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := ⟨_, rfl⟩
  have ex : Z.sm a x = φ := funext fun l => by
    simp only [LeafData₂AtEveryPrime.sm, hx, Equiv.symm_apply_apply, ey, hφ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hIn : W.In a φ := (h0.2.1 a φ).1.2 ⟨hφ ▸ Submodule.sub_mem _ hψ (Submodule.smul_mem _ _ (leafWithCorrection_W0_le_W1_atEveryPrime hd a (dK_mem_W0 _))), by
    simp only [hφ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ d0, sub_self]⟩
  have b1 := hK0 P B _ _ hP (directImage_mem_projector_mulVec_atEveryPrime Z W' x) fun i => (coordinateBound_iff_boundedFraction Z.Q1 (hr := leafRadius_nonneg_atEveryPrime Z n a) (hβ := levelExponent_add_atEveryPrime Z)).2
    (boundedFraction_mulVec (ultrametricNorm_higherLevelRing_atEveryPrime Z n a) hce (fun i => by rw [hx]; exact hy _ _) i)
  have b2 := hs _ _ fun i => (coordinateBound_iff_boundedFraction Z.Q1 (hr := leafRadius_nonneg_atEveryPrime Z n a) (hβ := levelExponent_add_atEveryPrime Z)).1 (b1 i)
  rw [sm_pol_comm_atEveryPrime Z W W' h1, (h1.2 a x).1, ex, hIn] at b2
  have w0 : W.pol Z.B.wt a P φ - (LcAtEveryPrime Z lam ζ a).pol P ψ ∈ (LcAtEveryPrime Z lam ζ a).W0 := by
    have h3 := connectionPolynomial_mem_of_stable _ _ hW0 P (Submodule.smul_mem _ (ψ Z.r0 / (LcAtEveryPrime Z lam ζ a).dK Z.r0) (dK_mem_W0 (LcAtEveryPrime Z lam ζ a)))
    have h4 := Submodule.sub_mem _ (polynomial_connections_sub_mem_W0_atEveryPrime hd a W h0 P hIn) h3
    rwa [sub_sub, ← pol_add_right, hφ, sub_add_cancel, ← hφ] at h4
  obtain ⟨t, ht⟩ := (mem_leafCoboundaries_iff _ _).1 w0
  obtain ⟨K', hK'⟩ := exists_spectralNormBound_polynomial_atEveryPrime hd a n P ⟨K, hB⟩
  intro i j
  have b3 := isBoundedFraction_sub V (isBoundedFraction_mul V (b2 i) (hdd j)) (isBoundedFraction_mul V (b2 j) (hdd i))
  have e3 : W.pol Z.B.wt a P φ = t • (LcAtEveryPrime Z lam ζ a).dK + (LcAtEveryPrime Z lam ζ a).pol P ψ := by rw [ht, sub_add_cancel]
  rw [show W.pol Z.B.wt a P φ i * (LcAtEveryPrime Z lam ζ a).dK j - W.pol Z.B.wt a P φ j * (LcAtEveryPrime Z lam ζ a).dK i =
    (LcAtEveryPrime Z lam ζ a).pol P ψ i * (LcAtEveryPrime Z lam ζ a).dK j - (LcAtEveryPrime Z lam ζ a).pol P ψ j * (LcAtEveryPrime Z lam ζ a).dK i by
      simp only [e3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring] at b3
  have b4 := hout _ _ ⟨K', hK' i j⟩ b3
  rwa [show co * (cs * (K0 * B * (ce * (c * K))) * cd) = co * cs * K0 * ce * c * cd * B * K by ring] at b4

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.S
