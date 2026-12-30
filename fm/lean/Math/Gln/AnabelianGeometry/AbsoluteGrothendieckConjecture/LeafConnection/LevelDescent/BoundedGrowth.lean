import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.LevelRings

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m)

theorem euler_mem_levelRing (n : ℕ) (a : Fin m → ℕ∞) : ∀ f ∈ higherLevelRing Z n a, WeightedEulerOperator Z.B.wt f ∈ higherLevelRing Z n a := fun _ hf =>
  mem_specializedHolomorphicRing.2 ⟨seriesEuler_mem_Hl Z.tan.1 (levelExponent_eq_sum_single Z) (leafRadius_nonneg Z n a) _ (mem_specializedHolomorphicRing.1 hf).1, by rw [specialize_euler, (mem_specializedHolomorphicRing.1 hf).2]⟩

theorem euler_mem_levelZeroRing (n : ℕ) (a : Fin m → ℕ∞) : ∀ f ∈ levelZeroRing Z n a, WeightedEulerOperator Z.B.wt f ∈ levelZeroRing Z n a := fun _ hf =>
  mem_specializedHolomorphicRing.2 ⟨seriesEuler_mem_Hl Z.tan.1 (leafExponent_eq_sum_single Z) (leafRadius_nonneg Z n a) _ (mem_specializedHolomorphicRing.1 hf).1, by rw [specialize_euler, (mem_specializedHolomorphicRing.1 hf).2]⟩

theorem fraction_bound_sK_inv {O : Subring (PS m Z.G.CC)} {ν : PS m Z.G.CC → ℝ} (V : isUltrametricMulNormOn O ν) (hX : MvPowerSeries.X 0 ∈ O) :
    isBoundedFraction O ν (sK m Z.G.CC)⁻¹ (1 / ν (MvPowerSeries.X 0)) := by
  have := isBoundedFraction_div V O.one_mem hX (mvPowerSeries_X_ne_zero₂ 0)
  rwa [map_one, one_div, ultrametricMulNorm_one V] at this

theorem connection_preserves_level_fractions (n : ℕ) (a : Fin m → ℕ∞) (W' : Z.M1) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC)
    (hx : ∀ i, ∃ K, higherLevelBoundedFraction Z n a (x i) K) (i : Fin (Z.M.R * Z.Nx)) : ∃ K, higherLevelBoundedFraction Z n a (W'.na Z.B.wt a x i) K := by
  have V := ultrametricNorm_higherLevelRing Z n a
  obtain ⟨K, -, hK⟩ := exists_uniform_boundedFraction V x hx
  obtain ⟨c, -, hc⟩ := exists_higherLevelBoundedFraction_matrix Z n a W' W'.A_mem
  obtain ⟨L, hL⟩ := Fr_EK' V Z.B.wt (euler_mem_levelRing Z n a) (hK i)
  exact Fr_add' V ⟨_, isBoundedFraction_mul V (fraction_bound_sK_inv Z V X_zero_mem_specializedHolomorphicRing) hL⟩ ⟨_, boundedFraction_mulVec V hc hK i⟩

theorem euler_norm_bound_level_zero : ∃ c, 0 ≤ c ∧ ∀ n, ∀ f ∈ levelZeroRing Z n 0,
    levelZeroNorm Z n 0 (WeightedEulerOperator Z.B.wt f) ≤ c * rd p Z.R Z.δ n 0 0 * levelZeroNorm Z n 0 f := by
  let c : Fin (m + 1) → ℝ := fun i => ‖PowerSeries.coeff 1 (Z.Q0.l i)‖⁻¹ / Z.Q0.ρ i (rd p Z.R Z.δ 0 0 i)
  have hc : ∀ i, 0 ≤ c i := fun i => div_nonneg (inv_nonneg.2 (norm_nonneg _)) (coordinate_radius_pos Z.Q0 (m1_gen Z 0 0) i).le
  have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => hc i
  refine ⟨∑ i, c i, hs, fun n f hf => coordinateNorm_seriesEuler_le Z.Q0 (m1_gen Z n 0) (m1_add Z) _
    (mul_nonneg hs (leafRadius_nonneg Z n 0 0)) (fun i => ?_) (mem_specializedHolomorphicRing.1 hf).1⟩
  have hp : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have e : ∀ i, rd p Z.R Z.δ n 0 i = (p : ℝ) ^ n * rd p Z.R Z.δ 0 0 i := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [rd]
    ring
  have h1 : rd p Z.R Z.δ n 0 i ≤ rd p Z.R Z.δ n 0 0 := by
    refine Fin.cases le_rfl (fun i => ?_) i
    have := leafRadius_nonneg Z n 0 0
    simp only [rd, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, ENat.toNat_zero, Nat.sub_zero] at this ⊢
    exact mul_le_of_le_one_left this (Z.δ_le i)
  have h2 : Z.Q0.ρ i (rd p Z.R Z.δ 0 0 i) ≤ Z.Q0.ρ i (rd p Z.R Z.δ n 0 i) :=
    Z.Q0.ρ_mono i _ _ (m1_gen Z 0 0 i) (m1_gen Z n 0 i) (by rw [e]; exact le_mul_of_one_le_left (leafRadius_nonneg Z 0 0 i) hp)
  rw [mul_div_assoc, mul_comm (∑ i, c i)]
  refine mul_le_mul h1 (le_trans ?_ (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ i)))
    (div_nonneg (inv_nonneg.2 (norm_nonneg _)) (coordinate_radius_pos Z.Q0 (m1_gen Z n 0) i).le) (leafRadius_nonneg Z n 0 0)
  exact div_le_div_of_nonneg_left (inv_nonneg.2 (norm_nonneg _)) (coordinate_radius_pos Z.Q0 (m1_gen Z 0 0) i) h2

theorem connection_growth_level_zero (hN : CoordinateNormProperties p) (W : Z.M0) (h0 : Z.IsLevelZeroQuotientModule₂ W) : ∃ la, 0 < la ∧ ∀ n (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) K,
    (∀ i, levelZeroBoundedFraction Z n 0 (x i) K) → ∀ i, levelZeroBoundedFraction Z n 0 (W.na Z.B.wt 0 x i) (la * K) := by
  obtain ⟨c, hc, hE⟩ := euler_norm_bound_level_zero Z
  obtain ⟨la, hA⟩ := h0.2.2
  refine ⟨max 1 (max c la), lt_max_of_lt_left one_pos, fun n x K hx i => ?_⟩
  have V := ultrametricNorm_levelZeroRing Z n 0
  have hK := nonneg_of_isBoundedFraction V (hx i)
  have hr := (m1_gen Z n 0 0).1
  have h1 := isBoundedFraction_mul V (fraction_bound_sK_inv Z V X_zero_mem_specializedHolomorphicRing) (fraction_bound_fractionEuler V Z.B.wt (mul_nonneg hc hr.le)
    (fun f hf => ⟨euler_mem_levelZeroRing Z n 0 f hf, hE n f hf⟩) (hx i))
  rw [(level_norms_X_zero Z n 0 hN).1] at h1
  have hq := mem_levelZeroRing_of_mem_higherLevelRing Z n 0 (specialize_q_mem_higherLevelRing Z n 0)
  have h2 : ∀ i j, levelZeroBoundedFraction Z n 0 (W.mK 0 W.A i j) la := fun i j =>
    ⟨_, _, specialize_mem_levelZeroRing Z n 0 (W.A_mem i j), Subring.pow_mem _ hq W.N, pow_ne_zero _ (specialize_q_ne_zero Z 0), by
      rw [map_pow, LeafModuleData.mK, Matrix.map_apply]; exact div_mul_cancel₀ _ (pow_ne_zero _ (toFraction_ne_zero (specialize_q_ne_zero Z 0))), by
      rw [ultrametricMulNorm_pow V hq, specialisation_zero, specialisation_zero]; exact hA n i j⟩
  refine isBoundedFraction_add V (isBoundedFraction_mono V h1 ?_) (isBoundedFraction_mono V (boundedFraction_mulVec V h2 hx i) ?_)
  · rw [show 1 / rd p Z.R Z.δ n 0 0 * (c * rd p Z.R Z.δ n 0 0 * K) = c * K by field_simp]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hK
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hK

theorem sm_nabla_iterate (W : Z.M0) (W' : Z.M1) (h1 : Z.IsDirectImageModule W W') (a : Fin m → ℕ∞) (t : ℕ) (x : _) :
    Z.sm a ((W'.na Z.B.wt a)^[t] x) = (W.na Z.B.wt a)^[t] (Z.sm a x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (h1.2 a _).2, ih]

theorem sm_bounded (hC : ComparisonStatement p) {n : ℕ} {a : Fin m → ℕ∞} (ok : FiniteEntriesLe n a) : ∃ C, 0 ≤ C ∧ ∀ x K,
    (∀ i, higherLevelBoundedFraction Z n a (x i) K) → ∀ l, levelZeroBoundedFraction Z n a (Z.sm a x l) (C * K) := by
  have V := ultrametricNorm_levelZeroRing Z n a
  obtain ⟨C, hC0, h⟩ := levelZeroBoundedFraction_of_higherLevel Z hC ok
  obtain ⟨c, hc, hξ⟩ := exists_uniform_boundedFraction V (fun i => ik (br (zb a Z.β) (Z.ξ i))) fun i =>
    ⟨_, fraction_bound_toFraction V (character_mem_levelZeroRing Z n a _) le_rfl⟩
  obtain ⟨i0, -⟩ := Z.reps 0
  refine ⟨c * C, mul_nonneg hc hC0, fun x K hx l => ?_⟩
  have hK := nonneg_of_isBoundedFraction (ultrametricNorm_higherLevelRing Z n a) (hx (finProdFinEquiv (l, i0)))
  rw [mul_assoc]
  exact isBoundedFraction_sum V _ _ (by positivity) fun i _ => isBoundedFraction_mul V (hξ i) (h _ _ (hx _))

theorem directImageBound_of_comparison_norm (hC : ComparisonStatement p) (hN : CoordinateNormProperties p) : DirectImageBound₂ p := fun m Z W W' h0 h1 => by
  obtain ⟨la, hla, hna⟩ := connection_growth_level_zero Z hN W h0
  refine ⟨la, hla, fun n => ?_⟩
  have ok : FiniteEntriesLe n (0 : Fin m → ℕ∞) := fun i => Or.inr (by simp)
  obtain ⟨c, -, hc⟩ := exists_higherLevelBoundedFraction_matrix Z n 0 W' W'.e_mem
  obtain ⟨C, -, hs⟩ := sm_bounded Z hC ok
  obtain ⟨D, -, hD⟩ := higherLevelBoundedFraction_component Z hC ok
  refine ⟨D * (C * c), fun t j i => (coordinateBound_iff_boundedFraction Z.Q1 (hr := leafRadius_nonneg Z n 0) (hβ := levelExponent_add Z)).2 ?_⟩
  have q1 : ∀ t i, ∃ K, higherLevelBoundedFraction Z n 0 ((W'.na Z.B.wt 0)^[t] (fun l => W'.mK 0 W'.e l j) i) K := fun t => by
    induction t with
    | zero => exact fun i => ⟨c, hc i j⟩
    | succ t ih => rw [Function.iterate_succ_apply']; exact connection_preserves_level_fractions Z n 0 W' _ ih
  have q0 : ∀ t l, levelZeroBoundedFraction Z n 0 ((W.na Z.B.wt 0)^[t] (Z.sm 0 fun l => W'.mK 0 W'.e l j) l) (la ^ t * (C * c)) :=
    fun t => by
    induction t with
    | zero => simpa using hs _ c fun i => hc i j
    | succ t ih => rw [Function.iterate_succ_apply', pow_succ', mul_assoc]; exact hna n _ _ ih
  obtain ⟨⟨l, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  have q2 := q0 t l
  rw [← sm_nabla_iterate Z W W' h1] at q2
  have := hD _ (fun k => q1 t (finProdFinEquiv (l, k))) _ q2 k
  rwa [show D * (la ^ t * (C * c)) = D * (C * c) * la ^ t by ring] at this

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
