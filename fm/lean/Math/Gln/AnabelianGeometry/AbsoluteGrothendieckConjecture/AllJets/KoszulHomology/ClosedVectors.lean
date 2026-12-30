import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.KoszulHomology.LowDegreeHomology

namespace AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] {D ρ : ι → R} {A B C : Submodule R M}

theorem exists_odd_section_of_koszul_exact_zero {t : R} (ht : 2 * t = 1) (h : koszulExactDegreeZero ρ A B) : ∃ g : M → ι → M, (∀ m i, g (-m) i = -g m i) ∧
    ∀ m ∈ A, (∀ i, g m i ∈ B) ∧ m = ∑ i, ρ i • g m i := by
  choose! g hg e using h
  refine ⟨fun m i => t • (g m i - g (-m) i), fun m i => by beta_reduce; rw [neg_neg, ← smul_neg, neg_sub], fun m hm =>
    ⟨fun i => B.smul_mem _ (B.sub_mem (hg m hm i) (hg _ (A.neg_mem hm) i)), ?_⟩⟩
  simp only [smul_comm (ρ _) t, ← Finset.smul_sum, smul_sub (ρ _), Finset.sum_sub_distrib, ← e m hm,
    ← e _ (A.neg_mem hm)]
  rw [sub_neg_eq_add, ← two_smul R, smul_smul, mul_comm, ht, one_smul]

theorem sum_smul_sum_smul_comm (n : ι → ι → M) : ∑ i, ρ i • ∑ s, D s • n s i = ∑ s, D s • ∑ i, ρ i • n s i := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_comm (ρ _) (D _)]

theorem closed_vectors_koszul_exact_zero {t : R} (ht : 2 * t = 1) (hρ : ∀ r, ∀ m ∈ B, ρ r • m ∈ A) (hD : ∀ r, ∀ m ∈ C, D r • m ∈ B)
    (h0 : koszulExactDegreeZero D A B) (h1 : koszulExactDegreeOne D A B) (h0' : koszulExactDegreeZero ρ B C) (m : ι → M) (hm : ∀ i, m i ∈ A)
    (hc : ∑ i, ρ i • m i = 0) :
    ∃ E : ι → ι → M, (∀ r i, E r i ∈ B) ∧ (∀ r, ∑ i, ρ i • E r i = 0) ∧ ∀ i, m i = ∑ r, D r • E r i := by
  choose n hn e using fun i => h0 (m i) (hm i)
  obtain ⟨φ, hφ, e1⟩ := h1 (fun r => ∑ i, ρ i • n i r) (fun r => A.sum_mem fun i _ => hρ i _ (hn i r)) (by
    rw [← sum_smul_sum_smul_comm (fun s i => n i s)]
    simp only [← e, hc])
  obtain ⟨g, hg, hgB⟩ := exists_odd_section_of_koszul_exact_zero ht h0'
  refine ⟨fun r i => n i r - ∑ s, D s • g (φ r s) i, fun r i => B.sub_mem (hn i r) (B.sum_mem fun s _ =>
    hD s _ ((hgB _ (hφ r s).1).1 i)), fun r => ?_, fun i => ?_⟩
  · simp only [smul_sub, Finset.sum_sub_distrib]
    rw [sum_smul_sum_smul_comm fun s i => g (φ r s) i, e1 r, sub_eq_zero]
    exact Finset.sum_congr rfl fun s _ => by rw [← (hgB _ (hφ r s).1).2]
  · simp only [smul_sub, Finset.sum_sub_distrib]
    rw [sum_smul_sum_smul_eq_zero_of_antisymm ht (n := fun r s => g (φ r s) i) fun r s => by rw [(hφ r s).2, hg], sub_zero, ← e]

theorem closed_vectors_koszul_exact_one {t : R} (ht : 2 * t = 1) (hρ : ∀ r, ∀ m ∈ B, ρ r • m ∈ A) (hD : ∀ r, ∀ m ∈ C, D r • m ∈ B)
    (h1 : koszulExactDegreeOne D A B) (h2 : koszulExactDegreeTwo D A B) (h0' : koszulExactDegreeZero ρ B C) (E : ι → ι → M) (hE : ∀ r i, E r i ∈ A)
    (hc : ∀ r, ∑ i, ρ i • E r i = 0) (hz : ∀ i, ∑ r, D r • E r i = 0) :
    ∃ U : ι → ι → ι → M, (∀ r s i, U r s i ∈ B ∧ U s r i = -U r s i) ∧ (∀ r s, ∑ i, ρ i • U r s i = 0) ∧
      ∀ r i, E r i = ∑ s, D s • U r s i := by
  choose φ hφ e using fun i => h1 (fun r => E r i) (fun r => hE r i) (hz i)
  obtain ⟨ψ, hψ, e1⟩ := h2 (fun r s => ∑ i, ρ i • φ i r s) (fun r s => ⟨A.sum_mem fun i _ => hρ i _ (hφ i r s).1, by
    simp only [(hφ _ r s).2, smul_neg, Finset.sum_neg_distrib]⟩) fun r => by
      rw [← sum_smul_sum_smul_comm (fun s i => φ i r s)]
      simp only [← e, hc]
  obtain ⟨g, hg, hgB⟩ := exists_odd_section_of_koszul_exact_zero ht h0'
  refine ⟨fun r s i => φ i r s - ∑ u, D u • g (ψ r s u) i, fun r s i => ⟨B.sub_mem (hφ i r s).1 (B.sum_mem fun u _ =>
    hD u _ ((hgB _ (hψ r s u).1).1 i)), ?_⟩, fun r s => ?_, fun r i => ?_⟩
  · simp only [(hφ i r s).2, (hψ r s _).2.1, hg, smul_neg, Finset.sum_neg_distrib]
    abel
  · simp only [smul_sub, Finset.sum_sub_distrib]
    rw [sum_smul_sum_smul_comm fun u i => g (ψ r s u) i, e1 r s, sub_eq_zero]
    exact Finset.sum_congr rfl fun u _ => by rw [← (hgB _ (hψ r s u).1).2]
  · simp only [smul_sub, Finset.sum_sub_distrib]
    rw [sum_smul_sum_smul_eq_zero_of_antisymm ht (n := fun s u => g (ψ r s u) i) fun s u => by rw [(hψ r s u).2.2, hg], sub_zero, ← e]

end AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
