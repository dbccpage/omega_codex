import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.LowCoefficientBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}

theorem inverse_sub_const_mem_subring_series (C : PolarGapLaurentChart D S K) (T : Subring S) (hT : IsClosed (T : Set S)) (c : ℂ_[l] →+* S) (hc : ∀ s, ‖c s‖ ≤ ‖s‖)
    (hcT : ∀ s, c s ∈ T) (X : K) (a : LaurentCoefficientFamily r ℂ_[l]) (hX : ∀ j n, C.co X j n = c (a j n)) (ha1 : ∀ j n, ‖a j n‖ ≤ 1)
    (hat : ∀ j, Tendsto (a j) atBot (nhds 0)) (e : Fin (r + 1) → ℕ) (hlow : ∀ j n, n < -(2 * e j : ℤ) → ‖a j n‖ < 1)
    (hlead : ∀ j, 0 < e j → ‖a j (-(2 * e j : ℤ))‖ = 1) (x0 : S) (hx0 : x0 ∈ T) (hx01 : ‖x0‖ ≤ 1)
    (hun : ∀ j, e j = 0 → Un T (x0 - c (a j 0))) : Ring.inverse (X - C.c x0) ∈ CoeffSubringSeries C T hT := by
  have hU : IsUltrametricDist S := C.ul.1
  have h11 : ‖(1 : S)‖ ≤ 1 := C.ul.2.2
  set U : LaurentCoefficientFamily r S := C.co (X - C.c x0) with hUdef
  have hUe : ∀ j n, U j n = c (a j n) - if n = 0 then x0 else 0 := by
    intro j n; rw [hUdef, map_sub, Pi.sub_apply, Pi.sub_apply, hX, C.cs]
  have hU1 : ∀ j n, ‖U j n‖ ≤ 1 := by
    intro j n; rw [hUe]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hc _).trans (ha1 j n)) ?_)
    rw [norm_neg]
    split_ifs
    · exact hx01
    · simp
  have hUT : ∀ j n, U j n ∈ T := by
    intro j n; rw [hUe]; refine T.sub_mem (hcT _) ?_
    split_ifs
    · exact hx0
    · exact T.zero_mem
  set s : Fin (r + 1) → ℤ := fun j => (2 * e j : ℤ) with hsdef
  have hs0 : ∀ j, 0 ≤ s j := fun j => by simp [hsdef]
  set m : Fin (r + 1) → S := fun j => if e j = 0 then 1 else c (a j (-s j)) with hmdef
  set m' : Fin (r + 1) → S := fun j => if e j = 0 then 1 else c (a j (-s j))⁻¹ with hm'def
  have hm1 : ∀ j, ‖m j‖ ≤ 1 := fun j => by
    simp only [hmdef]; split_ifs
    · exact h11
    · exact (hc _).trans (ha1 _ _)
  have hm'1 : ∀ j, ‖m' j‖ ≤ 1 := fun j => by
    simp only [hm'def]; split_ifs with h
    · exact h11
    · refine (hc _).trans ?_
      rw [norm_inv, hlead j (Nat.pos_of_ne_zero h), inv_one]
  have hmm : ∀ j, m j * m' j = 1 := fun j => by
    simp only [hmdef, hm'def]; split_ifs with h
    · exact one_mul 1
    · have hne : a j (-s j) ≠ 0 := by
        intro h0; have := hlead j (Nat.pos_of_ne_zero h)
        rw [show (-(2 * (e j : ℤ))) = -s j from rfl, h0, norm_zero] at this
        exact zero_ne_one this
      rw [← map_mul, mul_inv_cancel₀ hne, map_one]
  have hm'T : ∀ j, m' j ∈ T := fun j => by
    simp only [hm'def]; split_ifs
    · exact T.one_mem
    · exact hcT _
  set R : LaurentCoefficientFamily r S := fun j n => m' j * U j (n - s j) with hRdef
  have hR1 : ∀ j n, ‖R j n‖ ≤ 1 := fun j n => (norm_mul_le _ _).trans (mul_le_one₀ (hm'1 j) (norm_nonneg _) (hU1 _ _))
  have hRT : ∀ j n, R j n ∈ T := fun j n => T.mul_mem (hm'T j) (hUT _ _)
  have hRlow : ∀ j n, n < 0 → ‖R j n‖ ≤ ‖a j (n - s j)‖ := by
    intro j n hn
    refine (norm_mul_le _ _).trans ?_
    rw [hUe, if_neg (by have := hs0 j; omega), sub_zero]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hm'1 j)).trans (hc _)
  have hUt : ∀ j, Tendsto (U j) atBot (nhds 0) := by
    intro j
    have h1 : Tendsto (fun n => c (a j n)) atBot (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := (hat j).norm; rw [norm_zero] at this
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hc _) this
    refine h1.congr' (Filter.eventually_atBot.mpr ⟨-1, fun n hn => ?_⟩)
    rw [hUe, if_neg (by omega), sub_zero]
  have hRt : ∀ j, Tendsto (R j) atBot (nhds 0) := by
    intro j
    have := ((hUt j).comp (tendsto_atBot_add_const_right atBot (-s j) tendsto_id)).const_mul (m' j)
    rw [mul_zero] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp [hRdef, sub_eq_add_neg]
  set Q : LaurentCoefficientFamily r S := fun j n => if 0 ≤ n then R j n else 0 with hQdef
  set N : LaurentCoefficientFamily r S := fun j n => if n < 0 then R j n else 0 with hNdef
  have hQ0 : ∀ j, Q j 0 = m' j * U j (-s j) := fun j => by simp [hQdef, hRdef]
  have hu : ∀ j, ∃ v ∈ T, Q j 0 * v = 1 ∧ ‖v‖ ≤ 1 := by
    intro j
    rw [hQ0]
    by_cases he : e j = 0
    · obtain ⟨y, hyT, hy1, hyn⟩ := hun j he
      refine ⟨-y, T.neg_mem hyT, ?_, by rwa [norm_neg]⟩
      have hs : s j = 0 := by simp [hsdef, he]
      simp only [hm'def, if_pos he, one_mul, hs, neg_zero]
      rw [hUe, if_pos rfl]
      linear_combination hy1
    · refine ⟨1, T.one_mem, ?_, h11⟩
      have hne : -s j ≠ 0 := by simp only [hsdef]; omega
      rw [hUe, if_neg hne, sub_zero, mul_one, mul_comm, ← hmm j]
      simp [hmdef, he]
  obtain ⟨yq, hqy, hyq1, hyqT⟩ := exists_inv_power_series_coeff_mem C.toLr T Q (fun j n hn => by simp [hQdef, not_le.mpr hn])
    (fun j n => by simp only [hQdef]; split_ifs
                   · exact hR1 j n
                   · simp)
    (fun j n => by simp only [hQdef]; split_ifs
                   · exact hRT j n
                   · exact T.zero_mem) hu
  obtain ⟨θ, hθ1, hθ0, hθ⟩ := exists_uniform_bound_low_coeff a hat s hs0 (fun j n hn => hlow j n hn)
  have hcoN : C.co (C.of N) = N := boundedLaurentRing_coeff_of C.toLr N ⟨1, fun j n => by
      simp only [hNdef]; split_ifs
      · exact hR1 j n
      · simp⟩ fun j => (hRt j).congr' (Filter.eventually_atBot.mpr ⟨-1, fun n hn => by simp [hNdef, show n < 0 by omega]⟩)
  have hcoQ : C.co (C.of Q) = Q := boundedLaurentRing_coeff_of C.toLr Q ⟨1, fun j n => by
      simp only [hQdef]; split_ifs
      · exact hR1 j n
      · simp⟩ fun j => tendsto_atBot_zero_of_neg_eq_zero _ fun n hn => by simp [hQdef, not_le.mpr hn]
  have hcoR : C.co (C.of R) = R := boundedLaurentRing_coeff_of C.toLr R ⟨1, hR1⟩ hRt
  have hNn : ‖C.of N‖ ≤ θ := (C.nr _ θ hθ0).mpr fun j n => by
    rw [hcoN]; simp only [hNdef]; split_ifs with hn
    · refine (hRlow j n hn).trans (hθ j _ (by omega))
    · simpa using hθ0
  have hNT : C.of N ∈ CoeffSubringSeries C T hT := fun j n => by
    rw [hcoN]; simp only [hNdef]; split_ifs
    · exact hRT j n
    · exact T.zero_mem
  set t := -(yq * C.of N) with htdef
  have ht1 : ‖t‖ < 1 := by
    rw [htdef, norm_neg]
    exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hyq1)).trans_lt (hNn.trans_lt hθ1)
  obtain ⟨z, hzT, hz⟩ := exists_inv_one_sub_mem_subring_series C T hT t ht1 (Subring.neg_mem _ (Subring.mul_mem _ hyqT hNT))
  have hRQN : C.of R = C.of Q + C.of N := by
    apply boundedLaurentRing_ext C.toLr
    rw [map_add, hcoR, hcoQ, hcoN]
    funext j n
    simp only [Pi.add_apply, hQdef, hNdef]
    split_ifs <;> first | omega | simp
  have hXR : X - C.c x0 = ScaledDiscMonomial C.toLr s m * C.of R := by
    apply boundedLaurentRing_ext C.toLr
    funext j n
    rw [coeff_scaledDiscMonomial_mul C.toLr s m hm1, hcoR]
    simp only [hRdef, add_sub_cancel_right, ← mul_assoc, hmm, one_mul]
    rw [hUdef]
  set Mi := ScaledDiscMonomial C.toLr (fun j => -s j) m' with hMidef
  have hMM : ScaledDiscMonomial C.toLr s m * Mi = 1 := scaledDiscMonomial_mul_inv C.toLr s m m' hm1 hm'1 hmm
  have hMiT : Mi ∈ CoeffSubringSeries C T hT := fun j n => by
    rw [hMidef, coeff_scaledDiscMonomial C.toLr _ m' hm'1]; simp only; split_ifs
    · exact hm'T j
    · exact T.zero_mem
  have hr : C.of R = C.of Q * (1 - t) := by
    rw [hRQN, htdef]; linear_combination (-(C.of N)) * hqy
  have hprod : (X - C.c x0) * (Mi * (z * yq)) = 1 := by
    rw [hXR, hr]
    linear_combination ((1 - t) * z * (C.of Q * yq)) * hMM + (C.of Q * yq) * hz + hqy
  have hUn : IsUnit (X - C.c x0) := IsUnit.of_mul_eq_one _ hprod
  have hinv : Ring.inverse (X - C.c x0) = Mi * (z * yq) := by
    calc Ring.inverse (X - C.c x0) = Ring.inverse (X - C.c x0) * ((X - C.c x0) * (Mi * (z * yq))) := by rw [hprod, mul_one]
      _ = Mi * (z * yq) := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hUn, one_mul]
  rw [hinv]
  exact Subring.mul_mem _ hMiT (Subring.mul_mem _ hzT hyqT)
end
end PadicSections.G.LocalCurveModels
