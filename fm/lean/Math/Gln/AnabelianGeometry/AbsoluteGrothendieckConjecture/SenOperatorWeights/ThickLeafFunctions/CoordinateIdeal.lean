import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Monomials

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem exists_inv_one_sub_gaussLe_one (hr : ∀ i, 0 < r i) {z : PS m CC} (h0 : MvPowerSeries.constantCoeff z = 0)
    (hz : HasGaussNormLe (fun i => 2 * r i) z 1) : ∃ v, (1 - z) * v = 1 ∧ HasGaussNormLe r v 1 := by
  have hR : ∀ i, 0 ≤ 2 * r i := fun i => by have := hr i; positivity
  have hv : (1 - z) * (1 - z)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by simp [h0])
  have hp : ∀ k : ℕ, HasGaussNormLe (fun i => 2 * r i) (z ^ k) 1 := fun k => by
    induction k with
    | zero => simpa using gaussLe_one₂ (CC := CC) _
    | succ k ih => rw [pow_succ]; simpa using gaussLe_mul hR ih hz
  have key : ∀ I : Fin (m + 1) →₀ ℕ, ‖MvPowerSeries.coeff I (1 - z)⁻¹‖ * ∏ i, r i ^ I i ≤ 1 * (1 / 2) ^ I.degree :=
    fun I => by
    have e : ∑ k ∈ Finset.range (I.degree + 1), z ^ k = (1 - z)⁻¹ * (1 - z ^ (I.degree + 1)) := by
      rw [← mul_neg_geom_sum, ← mul_assoc, mul_comm (1 - z)⁻¹, hv, one_mul]
    have h1 := (gaussLe_sum hR (Finset.range (I.degree + 1)) _ zero_le_one fun k _ => hp k).2 I
    rw [e, MvPowerSeries.coeff_mul_left_one_sub_of_lt_order I (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _)
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ h0))] at h1
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] at h1
    rw [one_mul, one_div, inv_pow, inv_eq_one_div, le_div_iff₀ (by positivity)]
    linarith [mul_comm (2 ^ I.degree : ℝ) (∏ i, r i ^ I i), mul_assoc ‖MvPowerSeries.coeff I (1 - z)⁻¹‖
      (∏ i, r i ^ I i) (2 ^ I.degree), congrArg (‖MvPowerSeries.coeff I (1 - z)⁻¹‖ * ·)
      (mul_comm (2 ^ I.degree : ℝ) (∏ i, r i ^ I i))]
  exact ⟨_, hv, restr_of_geo (fun i => (hr i).le) (by norm_num) (by norm_num) key, fun I =>
    (key I).trans (by rw [one_mul]; exact pow_le_one₀ (by norm_num) (by norm_num))⟩

def expSubOneDivLinear (y : Fin (m + 1) → CC) : PS m CC := fun I => MvPowerSeries.coeff I (ex y) / ((I.degree + 1 : ℕ) : CC)

theorem coeff_w (y : Fin (m + 1) → CC) (I : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff I (expSubOneDivLinear y) = MvPowerSeries.coeff I (ex y) / ((I.degree + 1 : ℕ) : CC) := rfl

theorem lin_mul_w (y : Fin (m + 1) → CC) :
    (∑ i, MvPowerSeries.C (y i) * MvPowerSeries.X i) * expSubOneDivLinear y = ex y - 1 := by
  classical
  ext I
  have h1 : ∀ i, MvPowerSeries.coeff I (MvPowerSeries.X i * expSubOneDivLinear y) =
      MvPowerSeries.coeff I (MvPowerSeries.X i * ex y : PS m CC) / (I.degree : CC) := fun i => by
    by_cases hle : Finsupp.single i 1 ≤ I
    · obtain ⟨J, rfl⟩ := exists_add_of_le hle
      rw [coeff_single_add_X_mul, coeff_single_add_X_mul, coeff_w, map_add, Finsupp.degree_single, add_comm 1]
    · simp only [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_neg hle, zero_div]
  simp only [Finset.sum_mul, map_sum, mul_assoc, MvPowerSeries.coeff_C_mul, h1, ← mul_div_assoc, coeff_X_mul_ex]
  rw [← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum, ← Finsupp.degree_eq_sum, map_sub, MvPowerSeries.coeff_one]
  split_ifs with hI
  · subst hI; simp [GaussPointLeaf.coeff_expSeries]
  · have : (I.degree : CC) ≠ 0 := Nat.cast_ne_zero.mpr fun hd => hI ((Finsupp.degree_eq_zero_iff I).mp hd)
    field_simp
    ring

theorem gaussLe_one_sub_expSubOneDivLinear (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 ≤ r i) {y : Fin (m + 1) → CC}
    (hy : ∀ i, r i * ‖y i‖ ≤ expConvergenceRadius p / 2 * expConvergenceRadius p) : HasGaussNormLe r (1 - expSubOneDivLinear y) 1 := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have key : ∀ I : Fin (m + 1) →₀ ℕ, ‖MvPowerSeries.coeff I (expSubOneDivLinear y)‖ * ∏ i, r i ^ I i ≤ 1 * (1 / 2) ^ I.degree :=
    fun I => by
    have h1 : expConvergenceRadius p ^ I.degree ≤ ‖((I.degree + 1 : ℕ) : CC)‖ := by
      refine (norm_factorial hL (I.degree + 1)).trans ?_
      rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one_of_extendsPadicNorm hL _)
    have h2 := coeff_ex_le hL hr hy I
    rw [coeff_w, norm_div, div_mul_eq_mul_div, div_le_iff₀ ((pow_pos hom _).trans_le h1), one_mul]
    refine h2.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity)))
    rw [← mul_pow]; congr 1; ring
  simpa using gaussLe_sub hr (gaussLe_one₂ r) ⟨restr_of_geo hr (by norm_num) (by norm_num) key, fun I =>
    (key I).trans (by rw [one_mul]; exact pow_le_one₀ (by norm_num) (by norm_num))⟩ (L := 1)

theorem exists_linearForm_eq_mul_expSeries_sub_one (S : thickLeafComponentSetting io β r Ξ) (a : Fin h → ℤ_[p]) : ∃ u ∈ HolomorphicFunctions β r,
    ∑ i, MvPowerSeries.C (β i a) * MvPowerSeries.X i = u * ((ex fun i => β i a) - 1) := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hR : ∀ i, 0 ≤ 2 * r i := fun i => by have := S.pos i; positivity
  obtain ⟨k, hk⟩ := exists_norm_prime_pow_nsmul_le (extendsPadicNorm_of_thickLeaf S) hR (fun (_ : Unit) i => β i a)
    (c := expConvergenceRadius p / 2 * expConvergenceRadius p) (by positivity)
  obtain ⟨v, hv, hvb⟩ := exists_inv_one_sub_gaussLe_one S.pos (by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, coeff_w, GaussPointLeaf.coeff_expSeries]
    simp) (gaussLe_one_sub_expSubOneDivLinear (extendsPadicNorm_of_thickLeaf S) hR (hk ()))
  rw [sub_sub_cancel] at hv
  have e := lin_mul_w ((p ^ k : ℕ) • fun i => β i a)
  rw [GaussPointLeaf.expSeries_nsmul, ← geom_sum_mul] at e
  have hp : ((p ^ k : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos (Fact.out : p.Prime).pos k).ne'
  refine ⟨MvPowerSeries.C ((p ^ k : ℕ) : CC)⁻¹ * (v * ∑ j ∈ Finset.range (p ^ k), (ex fun i => β i a) ^ j),
    ⟨_, HLe_C_mul (Set_nn S) _ (HLe_Le_mul (Set_nn S) hvb (HLe_sum_le (K := 1) (Set_nn S) _ _
      fun j _ => by simpa using HLe_pow S (HLe_ex_one (β := β) fun _ => a) j))⟩, ?_⟩
  rw [mul_assoc, mul_assoc, ← e, mul_left_comm v, mul_comm v, hv, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← map_mul, Pi.smul_apply, nsmul_eq_mul, inv_mul_cancel_left₀ hp]

theorem X_mem_span (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 < r i)
    (hli : LinearIndependent CC β) {R : ℕ} (δ : Fin R → Fin h → ℤ_[p])
    (hδ : ∀ a : Fin h → ℤ_[p], ∃ c : Fin R → ℤ_[p], a = ∑ k, c k • δ k) (j : Fin (m + 1)) :
    ∃ u : Fin R → PS m CC, (∀ k, u k ∈ HolomorphicFunctions β r) ∧
      MvPowerSeries.X j = ∑ k, u k * ((ex fun i => β i (δ k)) - 1) := by
  classical
  obtain ⟨Ξ, S⟩ := Set_exists hio lin hr
  let Φ : (Fin (m + 1) → CC) →ₗ[CC] Fin R → CC := Matrix.vecMulLinear (Matrix.of fun i k => β i (δ k))
  have hΦ : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun c hc => funext (Fintype.linearIndependent_iff.mp hli c (funext fun a => ?_))
    obtain ⟨t, rfl⟩ := hδ a
    have h1 : ∀ i, β i (∑ k, t k • δ k) = ∑ k, io (GaussFieldAbelConverse.zc p (t k)) * β i (δ k) := fun i => by
      rw [lin i]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [lin i (δ k), Finset.mul_sum]; simp only [mul_assoc]
    have h2 : ∀ k, ∑ i, c i * β i (δ k) = 0 := fun k => congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => by
      simp only [mul_left_comm (c _)]; rw [← Finset.mul_sum, h2, mul_zero]
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hΦ
  have hc : ∀ i, ∑ k, β i (δ k) * Ψ (fun l => if k = l then 1 else 0) j = if j = i then 1 else 0 := fun i => by
    have := congrFun (LinearMap.congr_fun hΨ (Pi.single i 1)) j
    rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ] at this
    simpa [Φ, Pi.single_apply] using this
  choose v hv hve using fun k => exists_linearForm_eq_mul_expSeries_sub_one S (δ k)
  refine ⟨fun k => MvPowerSeries.C (Ψ (fun l => if k = l then 1 else 0) j) * v k,
    fun k => (hv k).elim fun K hK => ⟨_, HLe_C_mul (Set_nn S) _ hK⟩, ?_⟩
  simp only [mul_assoc, ← hve, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, mul_comm (Ψ _ j), hc]
  simp [apply_ite]
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
