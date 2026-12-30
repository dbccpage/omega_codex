import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.BoundedGrowth
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.LevelRings

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

theorem euler_mem_levelRing_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) : ∀ f ∈ higherLevelRingAtEveryPrime Z n a, WeightedEulerOperator Z.B.wt f ∈ higherLevelRingAtEveryPrime Z n a := fun _ hf =>
  mem_specializedHolomorphicRing.2 ⟨seriesEuler_mem_Hl Z.tan.1 (levelExponent_eq_sum_single_atEveryPrime Z) (leafRadius_nonneg_atEveryPrime Z n a) _ (mem_specializedHolomorphicRing.1 hf).1, by rw [specialize_euler, (mem_specializedHolomorphicRing.1 hf).2]⟩

theorem euler_mem_levelZeroRing_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) : ∀ f ∈ levelZeroRingAtEveryPrime Z n a, WeightedEulerOperator Z.B.wt f ∈ levelZeroRingAtEveryPrime Z n a := fun _ hf =>
  mem_specializedHolomorphicRing.2 ⟨seriesEuler_mem_Hl Z.tan.1 (leafExponent_eq_sum_single_atEveryPrime Z) (leafRadius_nonneg_atEveryPrime Z n a) _ (mem_specializedHolomorphicRing.1 hf).1, by rw [specialize_euler, (mem_specializedHolomorphicRing.1 hf).2]⟩

theorem fraction_bound_sK_inv_atEveryPrime {O : Subring (PS m Z.G.CC)} {ν : PS m Z.G.CC → ℝ} (V : isUltrametricMulNormOn O ν) (hX : MvPowerSeries.X 0 ∈ O) :
    isBoundedFraction O ν (sK m Z.G.CC)⁻¹ (1 / ν (MvPowerSeries.X 0)) := by
  have := isBoundedFraction_div V O.one_mem hX (mvPowerSeries_X_ne_zero₂ 0)
  rwa [map_one, one_div, ultrametricMulNorm_one V] at this

theorem connection_preserves_level_fractions_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) (W' : Z.M1) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC)
    (hx : ∀ i, ∃ K, higherLevelBoundedFractionAtEveryPrime Z n a (x i) K) (i : Fin (Z.M.R * Z.Nx)) : ∃ K, higherLevelBoundedFractionAtEveryPrime Z n a (W'.na Z.B.wt a x i) K := by
  have V := ultrametricNorm_higherLevelRing_atEveryPrime Z n a
  obtain ⟨K, -, hK⟩ := exists_uniform_boundedFraction V x hx
  obtain ⟨c, -, hc⟩ := exists_higherLevelBoundedFraction_matrix_atEveryPrime Z n a W' W'.A_mem
  obtain ⟨L, hL⟩ := Fr_EK' V Z.B.wt (euler_mem_levelRing_atEveryPrime Z n a) (hK i)
  exact Fr_add' V ⟨_, isBoundedFraction_mul V (fraction_bound_sK_inv_atEveryPrime Z V X_zero_mem_specializedHolomorphicRing) hL⟩ ⟨_, boundedFraction_mulVec V hc hK i⟩

theorem euler_norm_bound_level_zero_atEveryPrime : ∃ c, 0 ≤ c ∧ ∀ n, ∀ f ∈ levelZeroRingAtEveryPrime Z n 0,
    levelZeroNormAtEveryPrime Z n 0 (WeightedEulerOperator Z.B.wt f) ≤ c * rd p Z.R Z.δ n 0 0 * levelZeroNormAtEveryPrime Z n 0 f := by
  let c : Fin (m + 1) → ℝ := fun i => ‖PowerSeries.coeff 1 (Z.Q0.l i)‖⁻¹ / Z.Q0.ρ i (rd p Z.R Z.δ 0 0 i)
  have hc : ∀ i, 0 ≤ c i := fun i => div_nonneg (inv_nonneg.2 (norm_nonneg _)) (coordinate_radius_pos Z.Q0 (m1_gen_atEveryPrime Z 0 0) i).le
  have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => hc i
  refine ⟨∑ i, c i, hs, fun n f hf => coordinateNorm_seriesEuler_le Z.Q0 (m1_gen_atEveryPrime Z n 0) (m1_add_atEveryPrime Z) _
    (mul_nonneg hs (leafRadius_nonneg_atEveryPrime Z n 0 0)) (fun i => ?_) (mem_specializedHolomorphicRing.1 hf).1⟩
  have hp : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have e : ∀ i, rd p Z.R Z.δ n 0 i = (p : ℝ) ^ n * rd p Z.R Z.δ 0 0 i := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [rd]
    ring
  have h1 : rd p Z.R Z.δ n 0 i ≤ rd p Z.R Z.δ n 0 0 := by
    refine Fin.cases le_rfl (fun i => ?_) i
    have := leafRadius_nonneg_atEveryPrime Z n 0 0
    simp only [rd, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, ENat.toNat_zero, Nat.sub_zero] at this ⊢
    exact mul_le_of_le_one_left this (Z.δ_le i)
  have h2 : Z.Q0.ρ i (rd p Z.R Z.δ 0 0 i) ≤ Z.Q0.ρ i (rd p Z.R Z.δ n 0 i) :=
    Z.Q0.ρ_mono i _ _ (m1_gen_atEveryPrime Z 0 0 i) (m1_gen_atEveryPrime Z n 0 i) (by rw [e]; exact le_mul_of_one_le_left (leafRadius_nonneg_atEveryPrime Z 0 0 i) hp)
  rw [mul_div_assoc, mul_comm (∑ i, c i)]
  refine mul_le_mul h1 (le_trans ?_ (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ i)))
    (div_nonneg (inv_nonneg.2 (norm_nonneg _)) (coordinate_radius_pos Z.Q0 (m1_gen_atEveryPrime Z n 0) i).le) (leafRadius_nonneg_atEveryPrime Z n 0 0)
  exact div_le_div_of_nonneg_left (inv_nonneg.2 (norm_nonneg _)) (coordinate_radius_pos Z.Q0 (m1_gen_atEveryPrime Z 0 0) i) h2

theorem sm_nabla_iterate_atEveryPrime (W : Z.M0) (W' : Z.M1) (h1 : Z.IsDirectImageModule W W') (a : Fin m → ℕ∞) (t : ℕ) (x : _) :
    Z.sm a ((W'.na Z.B.wt a)^[t] x) = (W.na Z.B.wt a)^[t] (Z.sm a x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (h1.2 a _).2, ih]

theorem sm_bounded_atEveryPrime (hC : ComparisonStatementAtEveryPrime p) {n : ℕ} {a : Fin m → ℕ∞} (ok : FiniteEntriesLe n a) : ∃ C, 0 ≤ C ∧ ∀ x K,
    (∀ i, higherLevelBoundedFractionAtEveryPrime Z n a (x i) K) → ∀ l, levelZeroBoundedFractionAtEveryPrime Z n a (Z.sm a x l) (C * K) := by
  have V := ultrametricNorm_levelZeroRing_atEveryPrime Z n a
  obtain ⟨C, hC0, h⟩ := levelZeroBoundedFraction_of_higherLevel_atEveryPrime Z hC ok
  obtain ⟨c, hc, hξ⟩ := exists_uniform_boundedFraction V (fun i => ik (br (zb a Z.β) (Z.ξ i))) fun i =>
    ⟨_, fraction_bound_toFraction V (character_mem_levelZeroRing_atEveryPrime Z n a _) le_rfl⟩
  obtain ⟨i0, -⟩ := Z.reps 0
  refine ⟨c * C, mul_nonneg hc hC0, fun x K hx l => ?_⟩
  have hK := nonneg_of_isBoundedFraction (ultrametricNorm_higherLevelRing_atEveryPrime Z n a) (hx (finProdFinEquiv (l, i0)))
  rw [mul_assoc]
  exact isBoundedFraction_sum V _ _ (by positivity) fun i _ => isBoundedFraction_mul V (hξ i) (h _ _ (hx _))

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
