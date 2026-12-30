import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.LaurentPowerSeriesProduct
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace LaurentSeriesCauchyProduct
variable {S K : Type} [NormedField S] [IsUltrametricDist S] [NormedCommRing K] (L : Lr 0 S K)
theorem hs_le {ι : Type} {f : ι → S} {a : S} {ρ : ℝ} (hf : HasSum f a) (hρ : 0 ≤ ρ) (h : ∀ i, ‖f i‖ ≤ ρ) : ‖a‖ ≤ ρ := by
  have h1 : a ∈ Metric.closedBall (0 : S) ρ := IsClosed.mem_of_tendsto Metric.isClosed_closedBall hf
    (Eventually.of_forall fun s => by
      rw [mem_closedBall_zero_iff]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ (fun i _ => h i))
  simpa using h1
theorem tri {x y w : S} : ‖x - w‖ ≤ max ‖x - y‖ ‖y - w‖ := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) (y - w)
  rwa [sub_add_sub_cancel] at h
def lin (z : S) : ℕ → S := fun n => if n = 0 then -z else if n = 1 then 1 else 0
def gz (z : S) : LaurentCoefficientFamily 0 S := fun _ n => if n < 0 then z ^ (-n - 1).toNat else 0
theorem co_of_gz {z : S} (hz : ‖z‖ < 1) : L.co (L.of (gz z)) = gz z := by
  refine co_of L _ ⟨1, fun j i => ?_⟩ (fun j => ?_)
  · unfold gz
    split_ifs
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz.le
    · simp
  · have h1 : Tendsto (fun n : ℤ => (-n - 1).toNat) atBot atTop := by
      rw [tendsto_atTop]
      intro N
      filter_upwards [eventually_le_atBot (-(N : ℤ) - 1)] with n hn
      omega
    have h2 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).comp h1
    apply h2.congr'
    filter_upwards [eventually_lt_atBot 0] with n hn
    simp [gz, hn]
theorem lin_bd (z : S) : ∃ B : ℝ, ∀ n, ‖lin z n‖ ≤ B :=
  ⟨max ‖z‖ 1, fun n => by unfold lin; split_ifs <;> simp⟩
theorem lin_inv {z : S} (hz : ‖z‖ < 1) : L.of (ps (lin z)) * L.of (gz z) = 1 := by
  apply coinj L
  funext j n
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  have h := L.mu (L.of (ps (lin z))) (L.of (gz z)) 0 n
  rw [ps_co L _ (lin_bd z), co_of_gz L hz] at h
  have h1 : L.co 1 0 n = if n = 0 then 1 else 0 := by rw [← map_one L.c, L.cs]
  rw [h1]
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (s := {0, 1})
    (f := fun i : ℤ => ps (lin z) 0 i * gz z 0 (n - i)) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      unfold ps lin
      by_cases h0 : 0 ≤ i
      · have h2 : i.toNat ≠ 0 := by omega
        have h3 : i.toNat ≠ 1 := by omega
        simp [h0, h2, h3]
      · simp [h0])
  rw [Finset.sum_pair (by norm_num)] at hs
  refine h.unique ?_
  convert hs using 1
  simp only [ps, lin, gz]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    have e1 : (-(-(k : ℤ) - 1 - 0) - 1).toNat = k := by omega
    have e2 : (-(-(k : ℤ) - 1 - 1) - 1).toNat = k + 1 := by omega
    simp only [le_refl, if_true, Int.toNat_zero, zero_le_one, Int.toNat_one, one_ne_zero, if_false]
    rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), e1, e2, pow_succ]
    ring
  · simp
  · simp only [le_refl, if_true, Int.toNat_zero, zero_le_one, Int.toNat_one, one_ne_zero, if_false]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
theorem co_le {y : K} (hy : ‖y‖ ≤ 1) (j : Fin 1) (i : ℤ) : ‖L.co y j i‖ ≤ 1 := (L.nr y 1 zero_le_one).1 hy j i
theorem norm_invLinearFactor_le_one {z : S} (hz : ‖z‖ < 1) : ‖L.of (gz z)‖ ≤ 1 := by
  refine (L.nr _ 1 zero_le_one).2 (fun j i => ?_)
  rw [co_of_gz L hz]
  unfold gz
  split_ifs
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz.le
  · simp
theorem norm_coeff_mul_invLinearFactor_sub_le {z : S} (hz : ‖z‖ < 1) {y : K} (hy : ‖y‖ ≤ 1) (n : ℤ) :
    ‖L.co (y * L.of (gz z)) 0 n - L.co y 0 (n + 1)‖ ≤ ‖z‖ := by
  have h := L.mu y (L.of (gz z)) 0 n
  rw [co_of_gz L hz] at h
  have h2 := h.update (n + 1) 0
  have e1 : gz z 0 (n - (n + 1)) = 1 := by simp [gz]
  rw [e1, mul_one, zero_sub] at h2
  rw [sub_eq_neg_add]
  refine hs_le h2 (norm_nonneg _) (fun i => ?_)
  by_cases hi : i = n + 1
  · rw [hi, Function.update_self]
    simp
  · rw [Function.update_of_ne hi]
    unfold gz
    split_ifs with h3
    · rw [norm_mul, norm_pow]
      have h4 : 1 ≤ (-(n - i) - 1).toNat := by omega
      calc ‖L.co y 0 i‖ * ‖z‖ ^ (-(n - i) - 1).toNat ≤ 1 * ‖z‖ ^ 1 := by
            apply mul_le_mul (co_le L hy 0 i) (pow_le_pow_of_le_one (norm_nonneg _) hz.le h4) (by positivity) zero_le_one
        _ = ‖z‖ := by ring
    · simp
theorem mul_prod_gz_shift : ∀ (m : ℕ) (z : Fin m → S), (∀ s, ‖z s‖ < 1) → ∀ {y : K}, ‖y‖ ≤ 1 → ∀ n : ℤ,
    ‖L.co (y * ∏ s, L.of (gz (z s))) 0 n - L.co y 0 (n + m)‖ < 1
  | 0, z, _, y, hy, n => by simp
  | m + 1, z, hz, y, hy, n => by
    rw [Fin.prod_univ_succ, ← mul_assoc]
    have hy' : ‖y * L.of (gz (z 0))‖ ≤ 1 := (norm_mul_le _ _).trans (by
      have := norm_invLinearFactor_le_one L (hz 0)
      nlinarith [norm_nonneg y, norm_nonneg (L.of (gz (z 0)))])
    have h1 := mul_prod_gz_shift m (fun s => z s.succ) (fun s => hz s.succ) hy' n
    have h2 := norm_coeff_mul_invLinearFactor_sub_le L (hz 0) hy (n + m)
    have e : n + ((m + 1 : ℕ) : ℤ) = n + m + 1 := by push_cast; ring
    rw [e]
    exact lt_of_le_of_lt (tri) (max_lt h1 (lt_of_le_of_lt h2 (hz 0)))
end LaurentSeriesCauchyProduct
end PadicSections.G.LocalCurveModels
