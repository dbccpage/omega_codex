import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityEquation.LinearSubstitution
namespace AbsoluteGrothendieck.DeterminantFactorization.AssociativityEquation
open MvPolynomial Matrix
noncomputable section

theorem as_lin {K L L' : Type} [Field K] [Field L] [Field L'] (κ : K →+* L) (κ' : K →+* L') (th : Fin 2 → L)
    (th' : Fin 3 → L') (e : L →+* L') (A : Matrix (Fin 2) (Fin 3) K) (M' : Matrix (Fin 2) (Fin 2) K)
    (M : Matrix (Fin 3) (Fin 3) K) (s : Fin 3 → Fin 2) (h1 : ∀ c, e (κ c) = κ' c)
    (h2 : ∀ a, e (th a) = ∑ l, κ' (A a l) * th' l)
    (h3 : ∀ a l, M' a 0 * A 0 l + M' a 1 * A 1 l = ∑ j ∈ Finset.univ.filter (fun j => s j = a), M j l) (a : Fin 2) :
    e (∑ b, κ (M' a b) * th b) = ∑ j ∈ Finset.univ.filter (fun j => s j = a), ∑ l, κ' (M j l) * th' l := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, ← h3]
  simp only [Fin.sum_univ_two, map_add, map_mul, h1, h2, Fin.sum_univ_three]
  ring

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
theorem as_emb_of (M' : Matrix (Fin 2) (Fin 2) K) (hM : M'.det ≠ 0) (μ u0 u1 b0 b1 : K)
    (h0 : M' 0 0 + M' 1 0 = μ * u0) (h1 : M' 0 1 + M' 1 1 = μ * u1) (hu0 : ‖u0‖ ≤ 1) (hu1 : ‖u1‖ ≤ 1)
    (hb0 : ‖b0‖ ≤ 1) (hb1 : ‖b1‖ ≤ 1) (hb : u0 * b0 + u1 * b1 = 1) (hμ : μ ≠ 0) :
    ∃ (M : Matrix (Fin 3) (Fin 3) K) (M'' : Matrix (Fin 2) (Fin 2) K) (e e'' : GaussCompletion K 1 →+* GaussCompletion K 2),
      M.det ≠ 0 ∧ M''.det ≠ 0 ∧ Emb K M' M ![0, 0, 1] e ∧ Emb K M'' M ![0, 1, 1] e'' := by
  obtain ⟨e, e1, e2, e3⟩ := as_emb (K := K) (d := 1) (d' := 2) !![1, 0, 0; 0, 1, 0] !![1, 0; 0, 1; 0, 0]
    (fun a l => by fin_cases a <;> fin_cases l <;> simp) (fun a l => by fin_cases a <;> fin_cases l <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
  obtain ⟨f, f1, f2, f3⟩ := as_emb (K := K) (d := 1) (d' := 2) !![0, 0, 1; u0, u1, 0] !![0, b0; 0, b1; 1, 0]
    (fun a l => by fin_cases a <;> fin_cases l <;> simp [hu0, hu1])
    (fun a l => by fin_cases a <;> fin_cases l <;> simp [hb0, hb1])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hb])
  refine ⟨!![0, 0, 1; M' 0 0, M' 0 1, -1; M' 1 0, M' 1 1, 0],
    !![1, 0; -1, μ], e, f, ?_, ?_, ⟨e1, e2, as_lin _ _ _ _ e _ _ _ _ e2 e3 fun a l => ?_⟩, ⟨f1, f2, as_lin _ _ _ _ f _ _ _ _ f2 f3 fun a l => ?_⟩⟩
  · rw [Matrix.det_fin_two] at hM
    rw [Matrix.det_fin_three]
    simpa using hM
  · simpa [Matrix.det_fin_two] using hμ
  · rw [Finset.sum_filter, Fin.sum_univ_three]
    fin_cases a <;> fin_cases l <;> simp
  · rw [Finset.sum_filter, Fin.sum_univ_three]
    fin_cases a <;> fin_cases l <;> simp [h0, h1]

theorem as_Emb : EmbeddingStatement := by
  intro K _ _ M' hM
  have hs : M' 0 0 + M' 1 0 ≠ 0 ∨ M' 0 1 + M' 1 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hM
    rw [Matrix.det_fin_two]
    linear_combination M' 1 1 * hc.1 - M' 1 0 * hc.2
  rcases le_total ‖M' 0 1 + M' 1 1‖ ‖M' 0 0 + M' 1 0‖ with h | h
  · have hn : M' 0 0 + M' 1 0 ≠ 0 := fun h0 => by
      rw [h0, norm_zero, norm_le_zero_iff] at h
      exact hs.elim (fun a => a h0) fun a => a h
    exact as_emb_of M' hM _ 1 ((M' 0 1 + M' 1 1) / (M' 0 0 + M' 1 0)) 1 0 (mul_one _).symm (by field_simp)
      (by simp) (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)) (by simp) (by simp) (by simp) hn
  · have hn : M' 0 1 + M' 1 1 ≠ 0 := fun h0 => by
      rw [h0, norm_zero, norm_le_zero_iff] at h
      exact hs.elim (fun a => a h) fun a => a h0
    exact as_emb_of M' hM _ ((M' 0 0 + M' 1 0) / (M' 0 1 + M' 1 1)) 1 0 1 (by field_simp) (mul_one _).symm
      (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)) (by simp) (by simp) (by simp) (by simp) hn
end
end AbsoluteGrothendieck.DeterminantFactorization.AssociativityEquation
