import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.DominantCoefficient
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem sum_range_eq_of_hasSum_convolution {S : Type} [NormedCommRing S] (f g : ℤ → S) (hf : ∀ i < 0, f i = 0) (hg : ∀ i < 0, g i = 0)
    (n : ℕ) {c : S} (h : HasSum (fun i : ℤ => f i * g ((n : ℤ) - i)) c) :
    ∑ i ∈ Finset.range (n + 1), f i * g ((n - i : ℕ) : ℤ) = c := by
  have hz : ∀ i ∉ (Finset.range (n + 1)).image (fun u : ℕ => (u : ℤ)), f i * g ((n : ℤ) - i) = 0 := by
    intro i hi
    by_cases h1 : i < 0
    · rw [hf i h1, zero_mul]
    · have h2 : (n : ℤ) - i < 0 := by
        by_contra h2
        apply hi
        rw [Finset.mem_image]
        exact ⟨i.toNat, Finset.mem_range.2 (by omega), by omega⟩
      rw [hg _ h2, mul_zero]
  have h' : HasSum (fun i : ℤ => f i * g ((n : ℤ) - i))
      (∑ i ∈ (Finset.range (n + 1)).image (fun u : ℕ => (u : ℤ)), f i * g ((n : ℤ) - i)) :=
    hasSum_sum_of_ne_finset_zero hz
  rw [Finset.sum_image (fun u _ v _ huv => by exact_mod_cast huv)] at h'
  rw [h.unique h']
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Nat.cast_sub (by have := Finset.mem_range.1 hu; omega)]

theorem ck_co_c_mul {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) (s : S) (x : K) (j : Fin (r + 1)) (n : ℤ) : C.co (C.c s * x) j n = s * C.co x j n := by
  have h := C.mu (C.c s) x j n
  have e : (fun i => C.co (C.c s) j i * C.co x j (n - i)) = fun i => if i = 0 then s * C.co x j n else 0 := by
    funext i; rw [C.cs]; split_ifs with hi
    · rw [hi, sub_zero]
    · rw [zero_mul]
  rw [e] at h
  exact h.unique (hasSum_ite_eq 0 _)

theorem norm_eq_of_norm_sub_lt₃ {K : Type} [NormedCommRing K] [IsUltrametricDist K] {a b : K} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = b + (a - b) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem scalingNearUnitConstant_of_hypotheses (hL3 : L3) : ScalingNearUnitConstant := by
  intro r O S K _ _ _ D C x u be be' _ hxA hu hbeB hbe'B hbb hxu
  haveI : IsUltrametricDist S := C.ul.1
  haveI : IsUltrametricDist K := C.um.1
  have hL := hL3 r O S K D C
  have hco_le : ∀ (z : K) j i, ‖C.co z j i‖ ≤ ‖z‖ := fun z j i => (C.nr z ‖z‖ (norm_nonneg _)).1 le_rfl j i
  have hneg : ∀ z ∈ C.B, ∀ j, ∀ i < (0 : ℤ), C.co z j i = 0 := by
    intro z hz j i hi
    have hpo := congrFun ((C.ft z).2.1.1 hz) (j, (-i - 1).toNat)
    simp only [po, Pi.zero_apply] at hpo
    rwa [show -(((-i - 1).toNat : ℕ) + 1 : ℤ) = i by omega] at hpo
  have h1co : ∀ j (n : ℤ), C.co (be * be') j n = if n = 0 then 1 else 0 := by
    intro j n; rw [hbb, show (1 : K) = C.c 1 from (map_one _).symm, C.cs]
  have hunit : ∀ j (m : ℤ), ‖C.co be j m‖ ≤ ‖C.co be j 0‖ := by
    intro j m
    rcases lt_or_ge m 0 with hm | hm
    · rw [hneg be hbeB j m hm, norm_zero]; exact norm_nonneg _
    · have hfin : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), C.co be j i * C.co be' j ((n - i : ℕ) : ℤ) = if (n : ℤ) = 0 then 1 else 0 :=
        fun n => by
          rw [← h1co j n]
          exact sum_range_eq_of_hasSum_convolution _ _ (hneg be hbeB j) (hneg be' hbe'B j) n (C.mu be be' j n)
      have h := norm_coeff_le_norm_zero_of_mul_eq_one (fun n : ℕ => C.co be j n) (fun n : ℕ => C.co be' j n) ‖be‖ ‖be'‖
        (fun n => hco_le _ _ _) (fun n => hco_le _ _ _) (by simpa using hfin 0)
        (fun n hn => by rw [hfin n, if_neg (by omega)]) m.toNat
      simpa [Int.toNat_of_nonneg hm] using h
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => ‖C.co be j 0‖) Finset.univ_nonempty
  set β := C.co be j0 0 with hβ
  have hβ0 : β ≠ 0 := by
    intro h0
    have := sum_range_eq_of_hasSum_convolution _ _ (hneg be hbeB j0) (hneg be' hbe'B j0) 0 (C.mu be be' j0 0)
    rw [h1co, if_pos rfl] at this
    simp [← hβ, h0] at this
  set y := C.c β⁻¹ * be with hy
  have hyco : ∀ j n, C.co y j n = β⁻¹ * C.co be j n := fun j n => ck_co_c_mul C _ _ j n
  have hy1 : ‖y‖ = 1 := by
    refine le_antisymm ((C.nr y 1 zero_le_one).2 fun j i => ?_) ?_
    · rw [hyco, norm_mul, norm_inv]
      calc ‖β‖⁻¹ * ‖C.co be j i‖ ≤ ‖β‖⁻¹ * ‖β‖ :=
            mul_le_mul_of_nonneg_left ((hunit j i).trans (hj0 j (Finset.mem_univ _))) (inv_nonneg.2 (norm_nonneg _))
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hβ0)
    · have := hco_le y j0 0
      rwa [hyco, ← hβ, inv_mul_cancel₀ hβ0, norm_one] at this
  have hyB : y ∈ C.B := C.B.mul_mem (hL.2.1 β⁻¹ 0).2.1 hbeB
  have hx' : C.c β⁻¹ * x = u * y := by rw [hxu, hy]; ring
  have hxy : ‖C.c β⁻¹ * x - y‖ < 1 := by
    rw [hx', show u * y - y = (u - 1) * y by ring]
    calc ‖(u - 1) * y‖ ≤ ‖u - 1‖ * ‖y‖ := norm_mul_le _ _
      _ < 1 := by rw [hy1, mul_one]; exact hu
  have hsy := C.sp y
  have hayB : C.a y ∈ C.B := (hsy.2.2.2.2.1.1 hyB).2
  have hayA : C.a y ∈ C.A := (C.sp (C.a y)).2.2.2.1.2 hsy.2.2.2.2.2.1
  obtain ⟨t, ht⟩ := hL.2.2.1 _ hayA hayB
  have hxA' : C.c β⁻¹ * x ∈ C.A := C.A.mul_mem (hL.2.1 β⁻¹ 0).1 hxA
  have hax : C.a (C.c β⁻¹ * x) = C.c β⁻¹ * x := ((C.sp _).2.2.2.1).1 hxA'
  have hlt : ‖C.c β⁻¹ * x - C.c t‖ < 1 := by
    rw [← ht, ← hax, ← map_sub]
    exact lt_of_le_of_lt (C.sp _).2.1 hxy
  have hn1 : ‖C.c β⁻¹ * x‖ = 1 := by rw [← hy1]; exact norm_eq_of_norm_sub_lt₃ (by rwa [hy1])
  have hct : ‖C.c t‖ = 1 := by
    rw [← hn1]; exact norm_eq_of_norm_sub_lt₃ (by rw [hn1, ← norm_neg, neg_sub]; exact hlt)
  exact ⟨β⁻¹, t, by rw [← norm_constant_eq C t]; exact hct, hlt⟩
end PadicSections.G.LocalCurveModels
