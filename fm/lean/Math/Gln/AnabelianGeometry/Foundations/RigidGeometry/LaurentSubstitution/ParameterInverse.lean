import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.Coefficients
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6SbB
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

theorem laurentCoeff_of_of_nonneg_support (f : LaurentCoefficientFamily r S) (M : ℝ) (hb : ∀ j i, ‖f j i‖ ≤ M) (hn : ∀ j i, i < 0 → f j i = 0) :
    L.co (L.of f) = f := by
  refine laurentCoeff_of₂ L f ⟨M, hb⟩ (fun j => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℤ)] with i hi
  exact (hn j i hi).symm

theorem laurentCoeff_of_single (g : Fin (r + 1) → S) (d : ℤ) :
    L.co (L.of (fun j => Pi.single d (g j))) = fun j => Pi.single d (g j) := by
  refine laurentCoeff_of₂ L _ ⟨∑ j, ‖g j‖, fun j i => ?_⟩ (fun j => ?_)
  · by_cases h : i = d
    · subst h; simp only [Pi.single_eq_same]
      exact Finset.single_le_sum (f := fun j => ‖g j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    · simp only [Pi.single_eq_of_ne h, norm_zero]
      exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot d] with i hi
    simp [Pi.single_eq_of_ne (ne_of_lt hi)]

theorem co_mul_nn {x y : K} (j : Fin (r + 1)) (hx : ∀ i, i < 0 → L.co x j i = 0)
    (hy : ∀ i, i < 0 → L.co y j i = 0) (N : ℕ) :
    L.co (x * y) j N = ∑ k ∈ Finset.range (N + 1), L.co x j k * L.co y j ((N : ℤ) - k) := by
  have h1 := L.mu x y j N
  let s : Finset ℤ := (Finset.range (N + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have h2 : HasSum (fun i => L.co x j i * L.co y j (N - i)) (∑ i ∈ s, L.co x j i * L.co y j (N - i)) := by
    refine hasSum_sum_of_ne_finset_zero (fun i hi => ?_)
    by_cases hi0 : i < 0
    · rw [hx i hi0, zero_mul]
    · have hN : (N : ℤ) - i < 0 := by
        by_contra hc
        apply hi
        simp only [s, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        refine ⟨i.toNat, ?_, Int.toNat_of_nonneg (not_lt.1 hi0)⟩
        omega
      rw [hy _ hN, mul_zero]
  have := h1.unique h2
  rw [this, Finset.sum_map]
  rfl

theorem co_mul_fin_r (x : K) {y : K} (j : Fin (r + 1)) (s : Finset ℤ) (n : ℤ) (hs : ∀ i ∉ s, L.co y j i = 0) :
    L.co (x * y) j n = ∑ i ∈ s, L.co y j i * L.co x j (n - i) := by
  rw [mul_comm, co_mul_fin L x j s hs n]

def LaurentParameter : K := L.of (fun _ => Pi.single (1 : ℤ) (1 : S))
def LaurentParameterInv : K := L.of (fun _ => Pi.single (-1 : ℤ) (1 : S))

theorem coeff_laurentParameter : L.co (LaurentParameter L) = fun _ => Pi.single (1 : ℤ) (1 : S) :=
  laurentCoeff_of_single L (fun _ => 1) 1
theorem coeff_laurentParameterInv : L.co (LaurentParameterInv L) = fun _ => Pi.single (-1 : ℤ) (1 : S) :=
  laurentCoeff_of_single L (fun _ => 1) (-1)

theorem coeff_laurentParameter_mul (y : K) (j : Fin (r + 1)) (n : ℤ) : L.co (LaurentParameter L * y) j n = L.co y j (n - 1) := by
  rw [co_mul_fin L y j {1} (fun i hi => by rw [coeff_laurentParameter]; simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hi)]) n]
  simp [coeff_laurentParameter]

theorem coeff_laurentParameterInv_mul (y : K) (j : Fin (r + 1)) (n : ℤ) : L.co (LaurentParameterInv L * y) j n = L.co y j (n + 1) := by
  rw [co_mul_fin L y j {-1} (fun i hi => by rw [coeff_laurentParameterInv]; simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hi)]) n]
  simp [coeff_laurentParameterInv]

theorem laurentParameter_mul_inv : LaurentParameter L * LaurentParameterInv L = 1 := by
  apply laurentCoeff_injective₂ L
  funext j n
  rw [coeff_laurentParameter_mul, coeff_laurentParameterInv, laurentCoeff_one₂]
  by_cases h : n = 0
  · subst h; simp
  · show (Pi.single (-1 : ℤ) (1 : S) : ℤ → S) (n - 1) = _
    rw [Pi.single_eq_of_ne (by omega), if_neg h]

end O6SbB

section LaurentUnitInverse
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

def ShiftedCoeffFamily (t : LaurentCoefficientFamily r S) : LaurentCoefficientFamily r S := fun j i => if i < 0 then 0 else t j (i + 1)
def ShiftedPowerSeries (t : LaurentCoefficientFamily r S) (j : Fin (r + 1)) : PowerSeries S := PowerSeries.mk (fun k : ℕ => t j ((k : ℤ) + 1))
def ShiftedInverseCoeffFamily (t : LaurentCoefficientFamily r S) : LaurentCoefficientFamily r S := fun j i => if i < 0 then 0 else PowerSeries.coeff i.toNat (ShiftedPowerSeries t j)⁻¹

theorem constantCoeff_shiftedPowerSeries (t : LaurentCoefficientFamily r S) (j : Fin (r + 1)) : PowerSeries.constantCoeff (ShiftedPowerSeries t j) = t j 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [ShiftedPowerSeries]

theorem norm_coeff_shiftedPowerSeries_inv_le_one (t : LaurentCoefficientFamily r S) (j : Fin (r + 1)) (h1 : ‖t j 1‖ = 1) (hb : ∀ i, ‖t j i‖ ≤ 1) :
    ∀ n, ‖PowerSeries.coeff n (ShiftedPowerSeries t j)⁻¹‖ ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv, constantCoeff_shiftedPowerSeries]
    split_ifs with hn
    · rw [norm_inv, h1, inv_one]
    · rw [norm_mul, norm_neg, norm_inv, h1, inv_one, one_mul]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro x _
      split_ifs with h2
      · rw [norm_mul]
        have h4 := ih x.2 h2
        have h3 : ‖PowerSeries.coeff x.1 (ShiftedPowerSeries t j)‖ ≤ 1 := by
          simp only [ShiftedPowerSeries, PowerSeries.coeff_mk]; exact hb _
        exact mul_le_one₀ h3 (norm_nonneg _) h4
      · simp

theorem coeff_of_shiftedCoeffFamily (t : LaurentCoefficientFamily r S) (hb : ∀ j i, ‖t j i‖ ≤ 1) : L.co (L.of (ShiftedCoeffFamily t)) = ShiftedCoeffFamily t :=
  laurentCoeff_of_of_nonneg_support L _ 1 (fun j i => by unfold ShiftedCoeffFamily; split_ifs <;> simp [hb]) (fun j i hi => by simp [ShiftedCoeffFamily, hi])

theorem coeff_of_shiftedInverseCoeffFamily (t : LaurentCoefficientFamily r S) (h1 : ∀ j, ‖t j 1‖ = 1) (hb : ∀ j i, ‖t j i‖ ≤ 1) :
    L.co (L.of (ShiftedInverseCoeffFamily t)) = ShiftedInverseCoeffFamily t :=
  laurentCoeff_of_of_nonneg_support L _ 1 (fun j i => by
    unfold ShiftedInverseCoeffFamily; split_ifs
    · simp
    · exact norm_coeff_shiftedPowerSeries_inv_le_one t j (h1 j) (hb j) _) (fun j i hi => by simp [ShiftedInverseCoeffFamily, hi])

theorem co_mul_neg {x y : K} (j : Fin (r + 1)) (hx : ∀ i, i < 0 → L.co x j i = 0)
    (hy : ∀ i, i < 0 → L.co y j i = 0) (n : ℤ) (hn : n < 0) : L.co (x * y) j n = 0 := by
  have h1 := L.mu x y j n
  have h2 : (fun i => L.co x j i * L.co y j (n - i)) = fun _ => 0 := by
    funext i
    by_cases hi : i < 0
    · rw [hx i hi, zero_mul]
    · rw [hy (n - i) (by omega), mul_zero]
  rw [h2] at h1
  exact h1.unique hasSum_zero

theorem shiftedCoeffFamily_mul_inverse_eq_one (t : LaurentCoefficientFamily r S) (h1 : ∀ j, ‖t j 1‖ = 1) (hb : ∀ j i, ‖t j i‖ ≤ 1) :
    L.of (ShiftedCoeffFamily t) * L.of (ShiftedInverseCoeffFamily t) = 1 := by
  have hu := coeff_of_shiftedCoeffFamily L t hb
  have hv := coeff_of_shiftedInverseCoeffFamily L t h1 hb
  have hx : ∀ j i, i < 0 → L.co (L.of (ShiftedCoeffFamily t)) j i = 0 := fun j i hi => by rw [hu]; simp [ShiftedCoeffFamily, hi]
  have hy : ∀ j i, i < 0 → L.co (L.of (ShiftedInverseCoeffFamily t)) j i = 0 := fun j i hi => by rw [hv]; simp [ShiftedInverseCoeffFamily, hi]
  apply laurentCoeff_injective₂ L
  funext j n
  rw [laurentCoeff_one₂]
  rcases lt_or_ge n 0 with hn | hn
  · rw [if_neg (by omega)]
    exact co_mul_neg L j (hx j) (hy j) n hn
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [co_mul_nn L j (hx j) (hy j) N, hu, hv]
    have hne : PowerSeries.constantCoeff (ShiftedPowerSeries t j) ≠ 0 := by
      rw [constantCoeff_shiftedPowerSeries]; intro h; have := h1 j; rw [h, norm_zero] at this; exact zero_ne_one this
    have e : (∑ k ∈ Finset.range (N + 1), ShiftedCoeffFamily t j k * ShiftedInverseCoeffFamily t j ((N : ℤ) - k)) =
        PowerSeries.coeff N (ShiftedPowerSeries t j * (ShiftedPowerSeries t j)⁻¹) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have e1 : ((N : ℤ) - k) = ((N - k : ℕ) : ℤ) := by omega
      simp only [ShiftedCoeffFamily, ShiftedInverseCoeffFamily, ShiftedPowerSeries, PowerSeries.coeff_mk, e1, Int.toNat_natCast]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [e, PowerSeries.mul_inv_cancel _ hne, PowerSeries.coeff_one]
    by_cases hN : N = 0
    · subst hN; simp
    · rw [if_neg hN, if_neg (by exact_mod_cast hN)]
end LaurentUnitInverse
end PadicSections.G.LocalCurveModels
