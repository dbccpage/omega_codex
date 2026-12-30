import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.ClusterBound.Weights
namespace AbsoluteGrothendieck.ConfigurationProductFibres.ClusterBound
open AbsoluteGrothendieck.ConfigurationProductFibres Finset
noncomputable section

variable {e : ℕ} {Y ι : Type} [Fintype Y] [Fintype ι]

theorem colourPointWeight_le_of_laminar [DecidableEq Y] (hC : ChainTestVectorExists) (hY : 4 ≤ Fintype.card Y) {col : ι → Fin e}
    {I : ι → Finset Y} {a : ι → ℝ} {lam : Y → ℝ} (hcl : IsLaminarWeightedFamily col I a lam) {L : ℝ}
    (hL : ∀ y, lam y ≤ L) (s : Fin e) (y : Y) :
    colourPointWeight col I a s y ≤ L * hh (Fintype.card Y) := by
  obtain ⟨ha, hlam, -, hsz, hlin, hq⟩ := hcl
  set S := Finset.univ.filter (fun k => col k = s ∧ y ∈ I k) with hS
  obtain ⟨z, hz0, hz2, hzI⟩ := hC Y (S.image I) hY
    (by
      intro J hJ
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hJ
      exact hsz k)
    (by
      intro J hJ J' hJ'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hJ
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hJ'
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
      rcases hlin k k' (hk.1.trans hk'.1.symm) with h | h | h
      · exact (Finset.disjoint_left.1 h hk.2 hk'.2).elim
      · exact Or.inl h
      · exact Or.inr h)
  have h1 : colourPointWeight col I a s y ≤ ∑ k, a k * ((∑ x ∈ I k, z x) * ∑ x ∈ I k, z x) := by
    unfold colourPointWeight
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hk
    · have hm : I k ∈ S.image I := Finset.mem_image.2 ⟨k, by simp [hS, hk], rfl⟩
      refine le_of_eq ?_
      rw [clusterWeight, ← pow_two, hzI _ hm]
      ring
    · exact mul_nonneg (ha k) (mul_self_nonneg _)
  rw [hq z z hz0 hz0] at h1
  have hL0 : 0 ≤ L := (hlam y).trans (hL y)
  calc colourPointWeight col I a s y ≤ _ := h1
    _ ≤ ∑ x, L * (z x * z x) := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (hL x) (mul_self_nonneg _)
    _ = L * ∑ x, z x ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ L * hh (Fintype.card Y) := mul_le_mul_of_nonneg_left hz2 hL0

end
end AbsoluteGrothendieck.ConfigurationProductFibres.ClusterBound
