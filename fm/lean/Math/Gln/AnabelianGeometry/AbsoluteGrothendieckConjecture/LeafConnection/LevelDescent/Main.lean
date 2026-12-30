import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.BoundedGrowth
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.LeafCoboundaries

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m) {n : ℕ} {a : Fin m → ℕ∞}

theorem specialize_eq_self_of_fraction {z : LeafSeriesFractionField m Z.G.CC} {f g u : PS m Z.G.CC} {b : ℕ} (hf : sp a f = f) (hg : sp a g = g) (g0 : g ≠ 0)
    (e : z * ik g = ik f) (e' : z * sK m Z.G.CC ^ b = ik u) : sp a u = u := by
  have h1 : u * g = f * MvPowerSeries.X 0 ^ b :=
    toFraction_injective₂ (by rw [map_mul, map_mul, map_pow, ← e, ← e', fractionCoord_eq_X_zero]; ring)
  have h2 := congrArg (specializeRingHom a) h1
  rw [map_mul, map_mul, map_pow, specializeRingHom_apply, specializeRingHom_apply, specializeRingHom_apply, specializeRingHom_apply, hf, hg, specialisation_X_zero, ← h1] at h2
  exact mul_right_cancel₀ g0 h2

theorem normBound_of_levelZeroBoundedFraction (hN : CoordinateNormProperties p) (n : ℕ) (a : Fin m → ℕ∞) : ∃ C, ∀ z K, (∃ K', NLe (zb a Z.β) (rd p Z.R Z.δ n a) z K') →
    levelZeroBoundedFraction Z n a z K → NLe (zb a Z.β) (rd p Z.R Z.δ n a) z (C * K) := by
  obtain ⟨C, hC, h⟩ := exists_holomorphicBound_mul_coordinateNorm Z.Q0 (m1_gen Z n a)
  refine ⟨C, fun z K ⟨K', b, u, e, hu⟩ hz => ⟨b, u, e, ?_⟩⟩
  have V := ultrametricNorm_levelZeroRing Z n a
  have hs : sp a u = u := by
    obtain ⟨f, g, hf, hg, g0, e1, -⟩ := hz
    exact specialize_eq_self_of_fraction Z (mem_specializedHolomorphicRing.1 hf).2 (mem_specializedHolomorphicRing.1 hg).2 g0 e1 e
  have hH : u ∈ HolomorphicFunctions Z.β (rd p Z.R Z.δ n a) := ⟨_, HLe_tr (leafRadius_nonneg Z n a) (exists_zb_eq_form (m1_add Z) a) hu⟩
  have hb := Fr_indep V hz (mem_specializedHolomorphicRing.2 ⟨hH, hs⟩) (Subring.pow_mem _ X_zero_mem_specializedHolomorphicRing b) (by rw [map_pow]; exact e)
  rw [ultrametricMulNorm_pow V X_zero_mem_specializedHolomorphicRing, (level_norms_X_zero Z n a hN).1] at hb
  have := hle_specialisation (leafRadius_nonneg Z n a) a (h u hH)
  rw [hs] at this
  rw [mul_assoc]
  exact HLe_mono this (mul_le_mul_of_nonneg_left hb hC)

theorem exists_levelBoundedFraction_decomposition (hC : ComparisonStatement p) (hN : CoordinateNormProperties p) (ok : FiniteEntriesLe n a) : ∃ c, ∀ z K, 0 ≤ K →
    (∃ f g : PS m Z.G.CC, sp a f = f ∧ sp a g = g ∧ g ≠ 0 ∧ z * ik g = ik f) →
    NLe (zb a Z.β) (rd p Z.R Z.δ n a) z K → ∃ y : Fin Z.Nx → LeafSeriesFractionField m Z.G.CC, (∀ k, higherLevelBoundedFraction Z n a (y k) (c * K)) ∧
      ∑ k, ik (br (zb a Z.β) (Z.ξ k)) * y k = z / (Z.L a).dK Z.r0 := by
  obtain ⟨C, hC0, h⟩ := higherLevelNorm_component_le Z hC ok
  obtain ⟨S, hS, eS⟩ := exists_leaf_d_mul_eq_levelCharSubOne Z a n
  have V := ultrametricNorm_levelZeroRing Z n a
  have V1 := ultrametricNorm_higherLevelRing Z n a
  refine ⟨C * levelZeroNorm Z n a S / higherLevelNorm Z n a (levelCharSubOne Z a), fun z K hK ⟨f, g, hf, hg, g0, e1⟩ ⟨b, u, e, hu⟩ => ?_⟩
  have hH := HLe_tr (leafRadius_nonneg Z n a) (exists_zb_eq_form (m1_add Z) a) hu
  have hu0 : u ∈ levelZeroRing Z n a := mem_specializedHolomorphicRing.2 ⟨⟨_, hH⟩, specialize_eq_self_of_fraction Z hf hg g0 e1 e⟩
  have hν := coordinateNorm_le_of_holomorphicBound Z.Q0 (m1_gen Z n a) (mul_nonneg hK (pow_nonneg (leafRadius_nonneg Z n a 0) b)) hH
  obtain ⟨v, hv, ev⟩ := exists_higherLevelRing_decomposition Z hC ok (Subring.mul_mem _ hu0 hS)
  have hX : (MvPowerSeries.X 0 : PS m Z.G.CC) ∈ higherLevelRing Z n a := X_zero_mem_specializedHolomorphicRing
  have hD := V1.pos _ (levelCharSubOne_mem_higherLevelRing Z n a) (levelCharSubOne_ne_zero Z a)
  have g1 : MvPowerSeries.X 0 ^ b * levelCharSubOne Z a ≠ 0 := mul_ne_zero (pow_ne_zero _ (mvPowerSeries_X_ne_zero₂ 0)) (levelCharSubOne_ne_zero Z a)
  refine ⟨fun k => ik (v k) / ik (MvPowerSeries.X 0 ^ b * levelCharSubOne Z a), fun k => ⟨v k, _, hv k,
    Subring.mul_mem _ (Subring.pow_mem _ hX b) (levelCharSubOne_mem_higherLevelRing Z n a), g1, div_mul_cancel₀ _ (toFraction_ne_zero g1), ?_⟩, ?_⟩
  · have h1 := h v hv k
    rw [← ev, V.mul _ hu0 _ hS] at h1
    rw [V1.mul _ (Subring.pow_mem _ hX b) _ (levelCharSubOne_mem_higherLevelRing Z n a), ultrametricMulNorm_pow V1 hX, (level_norms_X_zero Z n a hN).2]
    calc _ ≤ C * (K * rd p Z.R Z.δ n a 0 ^ b * levelZeroNorm Z n a S) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν (V.nn _)) hC0)
      _ = _ := by field_simp
  · have h1 := congrArg (ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) ev
    have h2 := toFraction_ne_zero (leaf_d_ne_zero Z a)
    simp only [map_sum, map_mul] at h1
    simp only [← mul_div_assoc, ← Finset.sum_div, ← h1]
    rw [LeafModule₂.dK, div_eq_div_iff (toFraction_ne_zero g1) h2, ← e, ← eS, map_mul, map_mul, map_pow, fractionCoord_eq_X_zero]
    ring

theorem sm_pol_comm (W : Z.M0) (W' : Z.M1) (h1 : Z.IsDirectImageModule W W') (P : Polynomial Z.G.CC) (x : _) :
    Z.sm a (W'.pol Z.B.wt a P x) = W.pol Z.B.wt a P (Z.sm a x) := by
  funext l
  simp only [LeafModuleData.pol, Polynomial.sum, ← sm_nabla_iterate Z W W' h1, LeafData₂.sm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem directImage_mem_projector_mulVec (W' : Z.M1) (x : _) : W'.In a ((W'.mK a W'.e).mulVec x) := by
  have hq := pow_ne_zero W'.N (toFraction_ne_zero (specialize_q_ne_zero Z a))
  rw [LeafModuleData.In, Matrix.mulVec_mulVec]
  congr 1
  ext i j
  have h1 := congrArg ((ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC).comp (specializeRingHom a)) (congrFun (congrFun W'.e_idem i) j)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, RingHom.comp_apply,
    specializeRingHom_apply] at h1
  simp only [Matrix.mul_apply, LeafModuleData.mK, Matrix.map_apply, div_mul_div_comm, ← Finset.sum_div, h1]
  exact mul_div_mul_left _ _ hq

theorem graphGivesLevelTrees_of_comparison (hC : ComparisonStatement p) (hN : CoordinateNormProperties p) : SpecialCaseStatement p := fun m Z W W' μ h0 h1 ⟨Γ, a0, n2, hS⟩ => by
  refine ⟨Γ, a0, n2, fun n a ok ha hn => ?_⟩
  obtain ⟨K0, hK0⟩ := hS n a ok ha hn
  obtain ⟨c, hin⟩ := exists_levelBoundedFraction_decomposition Z hC hN ok
  obtain ⟨ce, -, hce⟩ := exists_higherLevelBoundedFraction_matrix Z n a W' W'.e_mem
  obtain ⟨cs, -, hs⟩ := sm_bounded Z hC ok
  obtain ⟨co, hout⟩ := normBound_of_levelZeroBoundedFraction Z hN n a
  have V := ultrametricNorm_levelZeroRing Z n a
  obtain ⟨cd, -, hd⟩ := exists_uniform_boundedFraction V (Z.L a).dK fun i => ⟨_, fraction_bound_toFraction V (leaf_d_mem_levelZeroRing Z a n i) le_rfl⟩
  have d0 : (Z.L a).dK Z.r0 ≠ 0 := toFraction_ne_zero (leaf_d_ne_zero Z a)
  have hW0 := W0_nabla_stable _ (leaf_sum_T_mul_d_eq_euler Z a)
  refine ⟨co * cs * K0 * ce * c * cd, fun P B ψ K hP hψ hfr hB => ?_⟩
  rcases lt_or_ge K 0 with hK | hK
  · exact Bd_of_mem_W0 _ (connectionPolynomial_mem_of_stable _ _ hW0 P (mem_W0_of_cross _ (fun e => d0 (congrFun e _)) fun i j =>
      eq_zero_of_NLe (fun i => (m1_gen Z n a i).1) hK.le (hB i j))) _
  have hfz : ∀ l, ∃ f g : PS m Z.G.CC, sp a f = f ∧ sp a g = g ∧ g ≠ 0 ∧
      (ψ l * (Z.L a).dK Z.r0 - ψ Z.r0 * (Z.L a).dK l) * ik g = ik f := fun l => by
    obtain ⟨f, g, hf, hg, g0, e⟩ := hfr l
    obtain ⟨f', g', hf', hg', g0', e'⟩ := hfr Z.r0
    refine ⟨f * g' * (Z.L a).d Z.r0 - f' * g * (Z.L a).d l, g * g', ?_, by rw [specialize_mul, hg, hg'],
      mul_ne_zero g0 g0', ?_⟩
    · rw [← specializeRingHom_apply, map_sub, specializeRingHom_apply, specializeRingHom_apply]
      simp only [specialize_mul, hf, hg, hf', hg', (mem_specializedHolomorphicRing.1 (leaf_d_mem_levelZeroRing Z a n _)).2]
    · simp only [map_sub, map_mul, ← e, ← e', LeafModule₂.dK]; ring
  choose y hy ey using fun l => hin _ K hK (hfz l) (hB l Z.r0)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ - (ψ Z.r0 / (Z.L a).dK Z.r0) • (Z.L a).dK := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC,
      x = fun i => y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := ⟨_, rfl⟩
  have ex : Z.sm a x = φ := funext fun l => by
    simp only [LeafData₂.sm, hx, Equiv.symm_apply_apply, ey, hφ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hIn : W.In a φ := (h0.2.1 a φ).1.2 ⟨hφ ▸ Submodule.sub_mem _ hψ (Submodule.smul_mem _ _ (level_dK_mem_W1 Z a)), by
    simp only [hφ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ d0, sub_self]⟩
  have b1 := hK0 P B _ _ hP (directImage_mem_projector_mulVec Z W' x) fun i => (coordinateBound_iff_boundedFraction Z.Q1 (hr := leafRadius_nonneg Z n a) (hβ := levelExponent_add Z)).2
    (boundedFraction_mulVec (ultrametricNorm_higherLevelRing Z n a) hce (fun i => by rw [hx]; exact hy _ _) i)
  have b2 := hs _ _ fun i => (coordinateBound_iff_boundedFraction Z.Q1 (hr := leafRadius_nonneg Z n a) (hβ := levelExponent_add Z)).1 (b1 i)
  rw [sm_pol_comm Z W W' h1, (h1.2 a x).1, ex, hIn] at b2
  have w0 : W.pol Z.B.wt a P φ - (Z.L a).pol P ψ ∈ (Z.L a).W0 := by
    have h3 := connectionPolynomial_mem_of_stable _ _ hW0 P (Submodule.smul_mem _ (ψ Z.r0 / (Z.L a).dK Z.r0) (dK_mem_W0 (Z.L a)))
    have h4 := Submodule.sub_mem _ (pol_cmp Z a W h0 P hIn) h3
    rwa [sub_sub, ← pol_add_right, hφ, sub_add_cancel, ← hφ] at h4
  obtain ⟨t, ht⟩ := (mem_leafCoboundaries_iff _ _).1 w0
  obtain ⟨K', hK'⟩ := L_pol Z a n P ⟨K, hB⟩
  intro i j
  have b3 := isBoundedFraction_sub V (isBoundedFraction_mul V (b2 i) (hd j)) (isBoundedFraction_mul V (b2 j) (hd i))
  have e3 : W.pol Z.B.wt a P φ = t • (Z.L a).dK + (Z.L a).pol P ψ := by rw [ht, sub_add_cancel]
  rw [show W.pol Z.B.wt a P φ i * (Z.L a).dK j - W.pol Z.B.wt a P φ j * (Z.L a).dK i =
    (Z.L a).pol P ψ i * (Z.L a).dK j - (Z.L a).pol P ψ j * (Z.L a).dK i by
      simp only [e3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring] at b3
  have b4 := hout _ _ ⟨K', hK' i j⟩ b3
  rwa [show co * (cs * (K0 * B * (ce * (c * K))) * cd) = co * cs * K0 * ce * c * cd * B * K by ring] at b4

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
