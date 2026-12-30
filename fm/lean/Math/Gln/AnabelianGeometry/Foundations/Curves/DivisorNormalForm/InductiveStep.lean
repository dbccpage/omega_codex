import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.Classes

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem deg_roundedDivisorSum_eq_zero (l : ℕ) (E : ℕ → HDiv k F) (m : HDiv k F) (j : ℕ) (hm : m.deg = 0)
    (hE : ∀ c, (E c).deg = 0) : (RoundedDivisorSum l E m j).deg = 0 := by
  unfold RoundedDivisorSum
  rw [V.CPMove_deg_add, deg_sum_smul_eq_zero _ _ _ hE]
  change (degHom k F) ((j : ℤ) • m) + 0 = 0
  rw [map_zsmul]
  change (j : ℤ) • m.deg + 0 = 0
  rw [hm]; simp

theorem M_update (l : ℕ) (E : ℕ → HDiv k F) (m : HDiv k F) (j n : ℕ) (R : HDiv k F)
    (hn : n < l) (hE : E n = 0) :
    RoundedDivisorSum l (Function.update E n R) m j = RoundedDivisorSum l E m j + Lrh l ((j : ℤ) * n) • R := by
  unfold RoundedDivisorSum
  rw [sum_smul_update_of_eq_zero _ (fun c => Lrh l ((j : ℤ) * c)) E n R (Finset.mem_range.2 hn) hE]
  abel

theorem reduced_classes_invariant_pred (hG : ExistsReducedDivisorThroughPlace) (hF : IsFunField k F) {BB : HDiv k F} (hBB : IsHalfCanonicalDivisor BB)
    {l : ℕ} {m Z : HDiv k F} (hm : m.deg = 0) {n : ℕ} (hn2 : 2 ≤ n) (hnH : n ≤ l / 2)
    (hP : ReducedClassesInvariant l BB m Z n) : ReducedClassesInvariant l BB m Z (n - 1) := by
  classical
  obtain ⟨E, hred, hdeg, hdisj, hrange, hoff, hM⟩ := hP
  have hnl : n < l := by omega
  have hEn : E n = 0 := hrange n (Or.inl le_rfl)
  let T : Finset (HDiv k F) := ((Finset.range l).filter
    (fun j => 2 ≤ j ∧ 2 * j < l ∧ CeilDivTwoMul l j = n)).image (RoundedDivisorSum l E m)
  obtain ⟨s, hs0, hs⟩ := exists_translate_not_hasNonzeroRiemannRochSpace hF hBB T (by
    intro v hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact deg_roundedDivisorSum_eq_zero l E m j hm hdeg)
  obtain ⟨R, hRred, -, hRoff, hRs⟩ := (hG k F hF).2 s (SumOfPlacesDivisor (SupportPlacesUnion l E Z)) hs0
  have hRdeg : R.deg = 0 := by
    have := K.deg_principal_eq_zero k F hF _ hRs
    rw [V.CPMove_deg_sub, hs0] at this
    omega
  have hRav : ∀ V, R V ≠ 0 → V ∉ SupportPlacesUnion l E Z := by
    intro V hV hmem
    exact hV (hRoff V ((sumOfPlacesDivisor_apply _ V).2 hmem))
  have norms_le_uniformBound : ∀ c, l ≤ c → E c = 0 := fun c hc => hrange c (Or.inr (by omega))
  have hRE : ∀ c V, R V ≠ 0 → E c V = 0 := by
    intro c V hV
    by_cases hc : c < l
    · by_contra h
      apply hRav V hV
      unfold SupportPlacesUnion
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨c, Finset.mem_range.2 hc, Finsupp.mem_support_iff.2 h⟩)
    · rw [norms_le_uniformBound c (by omega)]; rfl
  refine ⟨Function.update E n R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : c = n
    · subst hc; simpa using hRred
    · simpa [Function.update_of_ne hc] using hred c
  · intro c
    by_cases hc : c = n
    · subst hc; simpa using hRdeg
    · simpa [Function.update_of_ne hc] using hdeg c
  · intro c c' V hcc' hV
    by_cases hc : c = n
    · subst hc
      rw [Function.update_self] at hV
      rw [Function.update_of_ne (Ne.symm hcc')]
      exact hRE c' V hV
    · rw [Function.update_of_ne hc] at hV
      by_cases hc' : c' = n
      · subst hc'
        rw [Function.update_self]
        by_contra h
        exact hV (hRE c V h)
      · rw [Function.update_of_ne hc']
        exact hdisj c c' V hcc' hV
  · intro c hc
    have hcn : c ≠ n := by omega
    rw [Function.update_of_ne hcn]
    exact hrange c (by omega)
  · intro c V hZ
    by_cases hc : c = n
    · subst hc
      rw [Function.update_self]
      by_contra h
      apply hRav V h
      unfold SupportPlacesUnion
      exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hZ)
    · rw [Function.update_of_ne hc]; exact hoff c V hZ
  · intro j hj hjl hcj
    rw [M_update l E m j n R hnl hEn]
    by_cases hc : CeilDivTwoMul l j = n
    · have h1 : Lrh l ((j : ℤ) * n) = 1 := by
        have := Lrh_mul_ceilDivTwoMul_eq_one hj hjl
        rwa [hc] at this
      rw [h1, one_smul]
      have hmem : RoundedDivisorSum l E m j ∈ T :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj, hjl, hc⟩)
      have e : RoundedDivisorSum l E m j + R = (RoundedDivisorSum l E m j + s) + (R - s) := by abel
      rw [e, LW_add_iff_of_mem_prin BB _ _ hRs]
      exact hs _ hmem
    · have hlt : n < CeilDivTwoMul l j := by omega
      rw [rounding_mul_eq_zero_of_lt_ceilDivTwoMul hj hjl hlt, zero_smul, add_zero]
      exact hM j hj hjl hlt

end

end G
end PadicSections
