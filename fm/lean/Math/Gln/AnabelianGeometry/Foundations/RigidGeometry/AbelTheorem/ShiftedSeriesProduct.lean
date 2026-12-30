import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem sum_smul_mem_and_map_sum_smul {B L : Type} [Field B] [Field L] [Algebra B L] (Ow : Submodule B L) (s : L → PowerSeries B)
    (hadd : ∀ h ∈ Ow, ∀ h' ∈ Ow, s (h + h') = s h + s h') (hsm : ∀ (c : B), ∀ h ∈ Ow, s (c • h) = c • s h)
    {q : ℕ} (cs : Fin q → B) (v : Fin q → L) (hv : ∀ e, v e ∈ Ow) :
    (∑ e, cs e • v e) ∈ Ow ∧ s (∑ e, cs e • v e) = ∑ e, cs e • s (v e) := by
  have h0 : s 0 = 0 := by
    have h := hadd 0 Ow.zero_mem 0 Ow.zero_mem
    rw [add_zero] at h
    exact (left_eq_add.1 h)
  have key : ∀ t : Finset (Fin q), (∑ e ∈ t, cs e • v e) ∈ Ow ∧ s (∑ e ∈ t, cs e • v e) = ∑ e ∈ t, cs e • s (v e) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [h0, Ow.zero_mem]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hm : cs a • v a ∈ Ow := Ow.smul_mem _ (hv a)
      refine ⟨Ow.add_mem hm ih.1, ?_⟩
      rw [hadd _ hm _ ih.1, hsm _ _ (hv a), ih.2]
  exact key Finset.univ

theorem boundedLaurentRing_ext₂ {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) {x x' : K}
    (h : ∀ j n, L.co x j n = L.co x' j n) : x = x' := by
  have h1 := (L.nr (x - x') 0 le_rfl).2 fun j n => by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, h, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

theorem coeff_X_pow_mul_shift {B : Type} [CommRing B] (φ : PowerSeries B) (N N' : ℕ) (n : ℤ) :
    (if n + ((N + N' : ℕ) : ℤ) < 0 then 0 else PowerSeries.coeff (n + ((N + N' : ℕ) : ℤ)).toNat (PowerSeries.X ^ N' * φ)) =
      (if n + (N : ℤ) < 0 then 0 else PowerSeries.coeff (n + (N : ℤ)).toNat φ) := by
  push_cast
  by_cases h1 : n + (N : ℤ) < 0
  · rw [if_pos h1]
    split_ifs with h2
    · rfl
    · rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [if_neg h1, if_neg (by omega), PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
    have e : (n + ((N : ℤ) + N')).toNat - N' = (n + N).toNat := by
      have := Int.toNat_of_nonneg (show 0 ≤ n + (N : ℤ) by omega)
      have := Int.toNat_of_nonneg (show 0 ≤ n + ((N : ℤ) + N') by omega)
      omega
    rw [e]

theorem toNat_eq_of_eq_natCast {z : ℤ} {m : ℕ} (h : z = (m : ℤ)) : z.toNat = m := by rw [h, Int.toNat_natCast]

theorem hasSum_shifted_coeff_mul {B : Type} [NormedCommRing B] (φ φ' : PowerSeries B) (N N' : ℕ) (n : ℤ) :
    HasSum (fun i : ℤ => (if i + (N : ℤ) < 0 then 0 else PowerSeries.coeff (i + N).toNat φ) *
      (if n - i + (N' : ℤ) < 0 then 0 else PowerSeries.coeff (n - i + N').toNat φ'))
      (if n + ((N + N' : ℕ) : ℤ) < 0 then 0 else PowerSeries.coeff (n + ((N + N' : ℕ) : ℤ)).toNat (φ * φ')) := by
  set f := fun i : ℤ => (if i + (N : ℤ) < 0 then 0 else PowerSeries.coeff (i + N).toNat φ) *
      (if n - i + (N' : ℤ) < 0 then 0 else PowerSeries.coeff (n - i + N').toNat φ') with hf
  by_cases hM : n + ((N + N' : ℕ) : ℤ) < 0
  · rw [if_pos hM]
    have h0 : ∀ i, f i = 0 := by
      intro i; simp only [hf]
      by_cases h1 : i + (N : ℤ) < 0
      · rw [if_pos h1, zero_mul]
      · have h2 : n - i + (N' : ℤ) < 0 := by push_cast at hM; omega
        rw [if_pos h2, mul_zero]
    have : f = fun _ => (0 : B) := funext h0
    rw [this]; exact hasSum_zero
  · rw [if_neg hM]
    set Mn := (n + ((N + N' : ℕ) : ℤ)).toNat with hMn
    have hMn' : (Mn : ℤ) = n + N + N' := by rw [hMn, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    set T := (Finset.range (Mn + 1)).image (fun u : ℕ => (u : ℤ) - N) with hT
    have hz : ∀ i ∉ T, f i = 0 := by
      intro i hi
      simp only [hf]
      by_cases h1 : i + (N : ℤ) < 0
      · rw [if_pos h1, zero_mul]
      · have h2 : n - i + (N' : ℤ) < 0 := by
          by_contra h2
          apply hi
          rw [hT, Finset.mem_image]
          have e1 := Int.toNat_of_nonneg (show 0 ≤ i + (N : ℤ) by omega)
          refine ⟨(i + N).toNat, Finset.mem_range.2 (by omega), by omega⟩
        rw [if_pos h2, mul_zero]
    convert hasSum_sum_of_ne_finset_zero hz using 1
    rw [hT, Finset.sum_image (fun u _ v _ h => by simpa using h), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := Finset.mem_range.1 hu
    simp only [hf]
    rw [if_neg (by omega), if_neg (by omega), toNat_eq_of_eq_natCast (show (u : ℤ) - N + N = (u : ℤ) by ring),
      toNat_eq_of_eq_natCast (show n - ((u : ℤ) - N) + N' = ((Mn - u : ℕ) : ℤ) by rw [Nat.cast_sub (by omega)]; omega)]
    all_goals infer_instance
end PadicSections.G.LocalCurveModels
