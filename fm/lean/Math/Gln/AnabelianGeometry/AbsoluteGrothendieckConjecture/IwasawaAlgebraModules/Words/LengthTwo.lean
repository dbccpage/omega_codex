import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Words.ExtensionByZero
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.CuspWordEigenvectors
open AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_eigen_decomposition_words_length_two {R : ℕ} (Θ2 Θ0 : W0 R 2 → W0 R 2 → ℂ_[p])
    (hL : ∀ x y, infiniteMatrixMulVec p Θ2 (truncMul x y) =
      truncMul (infiniteMatrixMulVec p Θ2 x) y + truncMul x (infiniteMatrixMulVec p Θ0 y))
    (hnil : ∀ y, infiniteMatrixMulVec p Θ0 y emptyWord = 0) (hone : infiniteMatrixMulVec p Θ0 truncOne = 0)
    (hlin : ∀ (m : W0 R 2 → ℂ_[p]) (k : ℤ), m emptyWord = 0 → infiniteMatrixMulVec p Θ0 m = (k : ℂ_[p]) • m →
      seriesLinearPart m ≠ 0 → k = 0 ∨ k = 1)
    (hK : KK p Θ0 = ⊤) (u0 : W0 R 2 → ℂ_[p]) (hu0 : u0 emptyWord = 1) (hu : infiniteMatrixMulVec p Θ2 u0 = 0) :
    ∃ (k : ℕ) (t : Fin k → ℂ_[p]) (u : Fin k → W0 R 2 → ℂ_[p]) (w : Fin k → ℕ),
      (∀ l, w l ≤ 1 ∧ infiniteMatrixMulVec p Θ2 (u l) = (w l : ℂ_[p]) • u l) ∧
      ∀ s : W0 R 2, s.1.length ≤ 1 → ∑ l, t l * u l s = truncOne s := by
  classical
  set S := {y : Fin R → ℂ_[p] | ∃ (m : W0 R 2 → ℂ_[p]) (w : ℕ), w ≤ 1 ∧ m emptyWord = 0 ∧
    infiniteMatrixMulVec p Θ0 m = (w : ℂ_[p]) • m ∧ y = seriesLinearPart m} with hS
  have hsub : {y | ∃ (u : W0 R 2 → ℂ_[p]) (k : ℤ), infiniteMatrixMulVec p Θ0 u = (k : ℂ_[p]) • u ∧
      y = seriesLinearPart u} ⊆ S := by
    rintro y ⟨m, k, hm, rfl⟩
    by_cases hk : k = 0
    · refine ⟨m - m emptyWord • truncOne, 0, Nat.zero_le 1, ?_, ?_, ?_⟩
      · simp [truncOne]
      · rw [app_sub, app_smul, hone, hm, hk]; simp
      · funext i; simp [seriesLinearPart, truncOne]
    · have h0 : m emptyWord = 0 := by
        have h1 := congrFun hm emptyWord
        rw [hnil m, Pi.smul_apply, smul_eq_mul] at h1
        rcases mul_eq_zero.1 h1.symm with h2 | h2
        · exact absurd (by exact_mod_cast h2) hk
        · exact h2
      by_cases hl : seriesLinearPart m = 0
      · refine ⟨0, 0, Nat.zero_le 1, rfl, by simp [app_zero], ?_⟩
        rw [hl]; rfl
      · rcases hlin m k h0 hm hl with h1 | h1
        · exact absurd h1 hk
        · exact ⟨m, 1, le_refl 1, h0, by rw [hm, h1]; simp, rfl⟩
  have hspan : Submodule.span ℂ_[p] S = ⊤ := by
    rw [eq_top_iff, ← hK]; unfold KK; exact Submodule.span_mono hsub
  have hy : seriesLinearPart u0 ∈ Submodule.span ℂ_[p] S := by rw [hspan]; trivial
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hy
  have hg : ∀ i, ∃ (m : W0 R 2 → ℂ_[p]) (w : ℕ), w ≤ 1 ∧ m emptyWord = 0 ∧
      infiniteMatrixMulVec p Θ0 m = (w : ℂ_[p]) • m ∧ (g i : Fin R → ℂ_[p]) = seriesLinearPart m := fun i => (g i).2
  choose m w hw hm0 hm hmy using hg
  refine ⟨n + 1, (Fin.cons 1 fun i => - f i : Fin (n + 1) → ℂ_[p]),
    (Fin.cons u0 fun i => truncMul u0 (m i) : Fin (n + 1) → W0 R 2 → ℂ_[p]),
    (Fin.cons 0 w : Fin (n + 1) → ℕ), ?_, ?_⟩
  · intro l
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩
    · simp only [Fin.cons_zero]
      exact ⟨Nat.zero_le 1, by rw [hu]; simp⟩
    · simp only [Fin.cons_succ]
      refine ⟨hw i, ?_⟩
      rw [hL, hu, zero_truncMul, zero_add, hm i, truncMul_smul]
  · intro s hs
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul]
    rcases s with ⟨_ | ⟨a, _ | ⟨b, t⟩⟩, hs2⟩
    · show u0 emptyWord + ∑ i, -(f i * truncMul u0 (m i) emptyWord) = truncOne emptyWord
      simp [truncMul_emptyWord, hm0, hu0, truncOne]
    · have e1 : ∀ i, truncMul u0 (m i) ⟨[a], hs2⟩ = seriesLinearPart (m i) a := fun i => by
        change seriesLinearPart (truncMul u0 (m i)) a = seriesLinearPart (m i) a
        rw [seriesLinearPart_truncMul, hu0, hm0 i]; simp
      have e2 : u0 ⟨[a], hs2⟩ = ∑ i, f i * seriesLinearPart (m i) a := by
        change seriesLinearPart u0 a = _
        rw [← hfg]; simp [Finset.sum_apply, hmy]
      rw [e2]
      simp only [e1, Finset.sum_neg_distrib, add_neg_cancel]
      simp [truncOne]
    · simp at hs

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.CuspWordEigenvectors
