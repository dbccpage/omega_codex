import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoboundaryNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Twists

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem expSeries_mul_expSeries [CharZero CC] (y z : Fin (m + 1) → CC) : ex y * ex z = (ex (y + z) : PS m CC) :=
  (GaussPointLeaf.expSeries_add y z).symm

theorem HLe_mul [IsUltrametricDist CC] [CharZero CC] (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) {f g : PS m CC} {K L : ℝ}
    (hf : HLe β r f K) (hg : HLe β r g L) : HLe β r (f * g) (K * L) := HLe_mul_of hr expSeries_mul_expSeries hβ hf hg

abbrev thickLeafHolomorphicSubring [IsUltrametricDist CC] [CharZero CC] (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (r : Fin (m + 1) → ℝ) (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) :
    Subring (PS m CC) := holomorphicSubringOfExpAdd β r hr expSeries_mul_expSeries hβ

theorem NLe_mul [IsUltrametricDist CC] [CharZero CC] (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) {x y : LeafSeriesFractionField m CC} {K L : ℝ}
    (hx : NLe β r x K) (hy : NLe β r y L) : NLe β r (x * y) (K * L) := NLe_mul_of hr expSeries_mul_expSeries hβ hx hy

theorem coeff_X_mul_ex [CharZero CC] (y : Fin (m + 1) → CC) (I : Fin (m + 1) →₀ ℕ) (i : Fin (m + 1)) :
    y i * MvPowerSeries.coeff I (MvPowerSeries.X i * ex y : PS m CC) =
      (I i : CC) * MvPowerSeries.coeff I (ex y : PS m CC) := by
  classical
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul, GaussPointLeaf.coeff_expSeries, GaussPointLeaf.coeff_expSeries]
    have hI : 1 ≤ I i := Finsupp.single_le_iff.mp hle
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∏ k ∈ Finset.univ.erase i, y k ^ (I - Finsupp.single i 1 : Fin (m + 1) →₀ ℕ) k /
        (((I - Finsupp.single i 1 : Fin (m + 1) →₀ ℕ) k).factorial : CC) =
        ∏ k ∈ Finset.univ.erase i, y k ^ I k / ((I k).factorial : CC) :=
      Finset.prod_congr rfl fun k hk => by
        simp [Ne.symm (Finset.ne_of_mem_erase hk)]
    rw [hrest, ← mul_assoc, ← mul_assoc]
    congr 1
    obtain ⟨n, hn⟩ : ∃ n, I i = n + 1 := ⟨I i - 1, by omega⟩
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    rw [hn, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
    have h1 : (n.factorial : CC) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have h2 : ((n : CC) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
  · have hI : I i = 0 := by
      by_contra hne
      exact hle (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hne))
    simp [hI]

theorem seriesEuler_exp_eq_mul [CharZero CC] (w : Fin (m + 1) → ℤ) (y : Fin (m + 1) → CC) :
    WeightedEulerOperator w (ex y : PS m CC) =
      (∑ i, MvPowerSeries.C ((w i : CC) * y i) * MvPowerSeries.X i) * ex y := by
  ext I
  rw [GaussPointLeaf.coeff_seriesEuler, Finset.sum_mul, map_sum]
  simp only [mul_assoc, MvPowerSeries.coeff_C_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, coeff_X_mul_ex]

theorem le_seriesEuler_of_le [IsUltrametricDist CC] (w : Fin (m + 1) → ℤ) (hr : ∀ i, 0 ≤ r i) {g : PS m CC}
    {K : ℝ} (hg : HasGaussNormLe r g K) : HasGaussNormLe r (WeightedEulerOperator w g) K := by
  have hc : ∀ I, ‖MvPowerSeries.coeff I (WeightedEulerOperator w g)‖ ≤ ‖MvPowerSeries.coeff I g‖ := fun I => by
    rw [GaussPointLeaf.coeff_seriesEuler, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one CC _)
  refine ⟨?_, fun I => (mul_le_mul_of_nonneg_right (hc I) (prod_pow_multiIndex_nonneg hr I)).trans (hg.2 I)⟩
  have h1 := hg.1
  unfold MvPowerSeries.IsRestricted at h1 ⊢
  simp only [finsupp_prod_pow_eq_prod] at h1 ⊢
  exact squeeze_zero (fun I => mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr I))
    (fun I => mul_le_mul_of_nonneg_right (hc I) (prod_pow_multiIndex_nonneg hr I)) h1

theorem hle_seriesEuler_max_mul [IsUltrametricDist CC] [CharZero CC] (hr : ∀ i, 0 ≤ r i) (w : Fin (m + 1) → ℤ)
    {B : ℝ} (hB : ∀ i a, ‖(w i : CC) * β i a‖ * r i ≤ B) {f : PS m CC} {K : ℝ}
    (hf : HLe β r f K) : HLe β r (WeightedEulerOperator w f) (max B 1 * K) := by
  classical
  obtain ⟨T, g, rfl, hg⟩ := hf
  refine ⟨T, fun a => (∑ i, MvPowerSeries.C ((w i : CC) * β i (a i)) * MvPowerSeries.X i) * g a +
    WeightedEulerOperator w (g a), ?_, fun a ha => ?_⟩
  · rw [GaussPointLeaf.seriesEuler_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [GaussPointLeaf.seriesEuler_mul, seriesEuler_exp_eq_mul]; ring
  · have hK := Le_nonneg hr (hg a ha)
    have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) (hr 0)).trans (hB 0 (a 0))
    have h1 : HasGaussNormLe r (∑ i, MvPowerSeries.C ((w i : CC) * β i (a i)) * MvPowerSeries.X i) B :=
      gaussLe_sum hr _ _ hB0 fun i _ => gaussLe_mono (gaussLe_mul hr (gaussLe_C _) (gaussLe_X hr i)) (hB i (a i))
    have := gaussLe_add hr (gaussLe_mul hr h1 (hg a ha)) (le_seriesEuler_of_le w hr (hg a ha))
    rwa [show max (B * K) K = max B 1 * K by rw [max_mul_of_nonneg _ _ hK, one_mul]] at this
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
