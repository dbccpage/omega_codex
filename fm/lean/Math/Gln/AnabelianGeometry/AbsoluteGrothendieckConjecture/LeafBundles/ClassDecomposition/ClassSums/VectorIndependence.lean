import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.Uniqueness

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open Polynomial AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {V : Type*} [AddCommGroup V] [Module K V] {ν : V → ℝ}

theorem slowGrowth_independent_of_separated (hν : isUltrametricNormFun (K := K) ν) (T : Module.End K V) {ι : Type*}
    (s : Finset ι) (c : ι → K) {μ : ℝ} (hμ : 0 ≤ μ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ < ‖c i - c j‖)
    (w : ι → V) (hw : ∀ i ∈ s, vectorGrowthLe ν T (c i) μ (w i))
    (hsum : ∑ i ∈ s, w i = 0) : ∀ i ∈ s, w i = 0 := by
  classical
  obtain ⟨t, hμt, ht⟩ := exists_lt_and_forall_lt_finset
    ((s.offDiag).image fun ij => ‖c ij.1 - c ij.2‖) (μ := μ) (by
      intro d hd
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.1 hij
      exact hsep i hi j hj hne)
  have ht0 : 0 < t := lt_of_le_of_lt hμ hμt
  have hsep' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → t < ‖c i - c j‖ := fun i hi j hj hne =>
    ht _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_offDiag.2 ⟨hi, hj, hne⟩, rfl⟩)
  have hM : ∀ i, ∃ M : ℝ, i ∈ s → ∀ k : ℕ,
      ν (((T - algebraMap K (Module.End K V) (c i)) ^ k) (w i)) ≤ M * t ^ k := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨M, hM⟩ := hw i hi t hμt
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose M hM using hM
  have hM0 : ∀ i ∈ s, 0 ≤ M i := fun i hi => by
    have h0 := hM i hi 0
    rw [pow_zero, pow_zero, mul_one, Module.End.one_apply] at h0
    exact (hν.1 _).trans h0
  set B : ℝ := ∑ i ∈ s, M i with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg hM0
  have hMB : ∀ i ∈ s, M i ≤ B := fun i hi => Finset.single_le_sum hM0 hi
  intro i0 hi0
  let γ : s → K := fun j => c j
  have hdisj : ∀ a b : s, a ≠ b → t < ‖γ a - γ b‖ := fun a b hab =>
    hsep' a a.2 b b.2 (fun h => hab (Subtype.ext h))
  obtain ⟨E, hE⟩ := exists_polynomial_approx_disc_idempotent γ ht0 hdisj ⟨i0, hi0⟩
  have key : ∀ ε : ℝ, 0 < ε → ν (w i0) ≤ B * ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hE ε hε
    have hE' := hN N le_rfl
    set P := E N with hP
    set A := aeval T P with hA
    have h1 : A (w i0) + ∑ j ∈ s.erase i0, A (w j) = 0 := by
      rw [Finset.add_sum_erase s (fun j => A (w j)) hi0, ← map_sum, hsum, map_zero]
    have h2 : aeval T (1 - P) (w i0) = w i0 - A (w i0) := by
      simp [hA, map_sub, LinearMap.sub_apply]
    have h3 : -(∑ j ∈ s.erase i0, A (w j)) = A (w i0) := by
      rw [neg_eq_iff_add_eq_zero, add_comm]; exact h1
    have hdec : w i0 = aeval T (1 - P) (w i0) + -(∑ j ∈ s.erase i0, A (w j)) := by
      rw [h2, h3, sub_add_cancel]
    have hb1 : ν (aeval T (1 - P) (w i0)) ≤ B * ε := by
      refine (isUltrametricNormFun_aeval_le hν T (c i0) ht0.le (w i0) (hM i0 hi0) (1 - P)).trans ?_
      have hg := hE' ⟨i0, hi0⟩
      simp only [if_true] at hg
      have hg' : discGaussNorm (c i0) t (1 - P) ≤ ε := by
        rw [show (1 : K[X]) - P = -(P - 1) by ring, discGaussNorm_neg₂ ht0]; exact hg
      calc M i0 * discGaussNorm (c i0) t (1 - P) ≤ M i0 * ε :=
            mul_le_mul_of_nonneg_left hg' (hM0 i0 hi0)
        _ ≤ B * ε := mul_le_mul_of_nonneg_right (hMB i0 hi0) hε.le
    have hb2 : ν (-(∑ j ∈ s.erase i0, A (w j))) ≤ B * ε := by
      refine (isUltrametricNormFun_map_neg hν _).trans (isUltrametricNormFun_sum_le hν _ _ (mul_nonneg hB0 hε.le) ?_)
      intro j hj
      obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
      refine (isUltrametricNormFun_aeval_le hν T (c j) ht0.le (w j) (hM j hjs) P).trans ?_
      have hg := hE' ⟨j, hjs⟩
      have hne : (⟨i0, hi0⟩ : s) ≠ ⟨j, hjs⟩ := fun h => hji (congrArg Subtype.val h).symm
      simp only [hne, if_false, sub_zero] at hg
      calc M j * discGaussNorm (c j) t P ≤ M j * ε := mul_le_mul_of_nonneg_left hg (hM0 j hjs)
        _ ≤ B * ε := mul_le_mul_of_nonneg_right (hMB j hjs) hε.le
    rw [hdec]
    exact (hν.2.1 _ _).trans (max_le hb1 hb2)
  have hle : ν (w i0) ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have h1 := key (ν (w i0) / (B + 1)) (by positivity)
    have h2 : B * (ν (w i0) / (B + 1)) < ν (w i0) := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  exact hν.2.2.2 _ (le_antisymm hle (hν.1 _))

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
