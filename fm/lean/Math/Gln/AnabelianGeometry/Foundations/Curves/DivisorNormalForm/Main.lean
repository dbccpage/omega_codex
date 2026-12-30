import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.InductiveStep
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.SmallCase

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem reducedClassesInvariant_div_two_sub (hG : ExistsReducedDivisorThroughPlace) (hF : IsFunField k F) {BB : HDiv k F} (hBB : IsHalfCanonicalDivisor BB)
    {l : ℕ} {m Z : HDiv k F} (hm : m.deg = 0) :
    ∀ i : ℕ, i + 1 ≤ l / 2 → ReducedClassesInvariant l BB m Z (l / 2 - i) := by
  intro i
  induction i with
  | zero => intro _; simpa using reducedClassesInvariant_div_two l BB m Z
  | succ i ih =>
    intro hi
    have h := reduced_classes_invariant_pred hG hF hBB hm (n := l / 2 - i) (by omega) (by omega) (ih (by omega))
    have e : l / 2 - i - 1 = l / 2 - (i + 1) := by omega
    rwa [e] at h

end

theorem existsNormalFormAvoiding_of (hG : ExistsReducedDivisorThroughPlace) : ExistsNormalFormAvoiding := by
  classical
  intro l hl hl2 k F _ _ _ _ hF BB hBB m Z hm hmW
  have hl3 : 3 ≤ l := by have := hl.two_le; omega
  have hlodd : l % 2 = 1 := Nat.odd_iff.mp (hl.odd_of_ne_two hl2)
  have h1 := reducedClassesInvariant_div_two_sub hG hF hBB hm (l := l) (Z := Z) (l / 2 - 1) (by omega)
  rw [show l / 2 - (l / 2 - 1) = 1 by omega] at h1
  obtain ⟨E, hred, hdeg, hdisj, hrange, hoff, hM⟩ := h1
  have hE1 : E 1 = 0 := hrange 1 (Or.inl le_rfl)
  have h1l : 1 < l := by omega
  set D : HDiv k F := -(∑ c ∈ Finset.range l, (c : ℤ) • E c + (l : ℤ) • m) with hDdef
  have hD0 : D.deg = 0 := by
    change (degHom k F) D = 0
    rw [hDdef, map_neg, map_add, map_zsmul]
    change -(HDiv.deg (∑ c ∈ Finset.range l, (c : ℤ) • E c) + (l : ℤ) • m.deg) = 0
    rw [deg_sum_smul_eq_zero _ _ _ hdeg, hm]; simp
  obtain ⟨R, hRred, hRne, hRoff, hRD⟩ := (hG k F hF).2 D (SumOfPlacesDivisor (SupportPlacesUnion l E Z)) hD0
  have hRdeg : R.deg = 0 := by
    have := K.deg_principal_eq_zero k F hF _ hRD
    rw [V.CPMove_deg_sub, hD0] at this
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
  let N : DisjointReducedDivisorNormalForm l k F :=
    { E := Function.update E 1 R
      red := by
        intro c
        by_cases hc : c = 1
        · subst hc; simpa using hRred
        · simpa [Function.update_of_ne hc] using hred c
      deg0 := by
        intro c
        by_cases hc : c = 1
        · subst hc; simpa using hRdeg
        · simpa [Function.update_of_ne hc] using hdeg c
      disj := by
        intro c c' V hcc' hV
        by_cases hc : c = 1
        · subst hc
          rw [Function.update_self] at hV
          rw [Function.update_of_ne (Ne.symm hcc')]
          exact hRE c' V hV
        · rw [Function.update_of_ne hc] at hV
          by_cases hc' : c' = 1
          · subst hc'
            rw [Function.update_self]
            by_contra h
            exact hV (hRE c V h)
          · rw [Function.update_of_ne hc']
            exact hdisj c c' V hcc' hV
      range := by
        intro c hc
        have hc1 : c ≠ 1 := by omega
        rw [Function.update_of_ne hc1]
        exact hrange c (by omega) }
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · show Function.update E 1 R 1 ≠ 0
    rw [Function.update_self]; exact hRne
  · intro c V hZ
    show Function.update E 1 R c V = 0
    by_cases hc : c = 1
    · subst hc
      rw [Function.update_self]
      by_contra h
      apply hRav V h
      unfold SupportPlacesUnion
      exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hZ)
    · rw [Function.update_of_ne hc]; exact hoff c V hZ
  · have e : N.sum + (l : ℤ) • m = R - D := by
      show ∑ c ∈ Finset.range l, (c : ℤ) • Function.update E 1 R c + (l : ℤ) • m = R - D
      rw [sum_smul_update_of_eq_zero _ (fun c => (c : ℤ)) E 1 R (Finset.mem_range.2 h1l) hE1, hDdef]
      simp only [Nat.cast_one, one_smul, sub_neg_eq_add]
      abel
    obtain ⟨f, hf0, hf⟩ := hRD
    exact ⟨f, hf0, by rw [e]; exact hf⟩
  · intro j hj1 hjl
    by_cases hj : j = 1
    · subst hj
      rw [normalFormFirstRoundedSum_holds l k F hl3 hlodd N m]
      exact hmW
    · have hj2 : 2 ≤ j := by omega
      show ¬ HasNonzeroRiemannRochSpace BB (RoundedDivisorSum l (Function.update E 1 R) m j)
      rw [M_update l E m j 1 R h1l hE1,
        show ((1 : ℕ) : ℤ) = 1 by rfl, mul_one,
        show Lrh l (j : ℤ) = 0 by
          have := Lrh_mul_eq_zero_of_lt (l := l) (j := j) (c := 1) (by omega) (by omega) (by omega)
          simpa using this,
        zero_smul, add_zero]
      exact hM j hj2 hjl (by have := two_le_ceilDivTwoMul hj2 hjl; omega)

end G
end PadicSections
