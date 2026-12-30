import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
namespace PadicSections.G.FunctionFieldLanglands
theorem rec_holds : Rec := by
  intro T ε d n₀ hε hd hT
  have hc : IsCompact (Metric.closedBall (0 : T → ℂ) 1) := isCompact_closedBall _ _
  obtain ⟨a, -, φ, hφ, ht⟩ := hc.tendsto_subseq (x := fun n (x : T) => (x : ℂ) ^ (d * n)) (fun n => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x; rw [norm_pow, hT x x.2, one_pow])
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ht.cauchySeq ε hε
  have h1 := hN (N + n₀) (by omega)
  have h2 : φ N + n₀ ≤ φ (N + n₀) := by
    clear h1
    induction n₀ with
    | zero => simp
    | succ m ih => have := hφ (show N + m < N + (m + 1) by omega); omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show φ N ≤ φ (N + n₀) by omega)
  refine ⟨d * m, ?_, dvd_mul_right _ _, fun x hx => ?_⟩
  · have : 1 * m ≤ d * m := Nat.mul_le_mul_right m hd
    omega
  · have h3 := (dist_le_pi_dist _ _ (⟨x, hx⟩ : T)).trans h1.le
    simp only [Function.comp, dist_eq_norm, hm] at h3
    rwa [mul_add, pow_add, ← mul_sub_one, norm_mul, norm_pow, hT x hx, one_pow, one_mul] at h3
end PadicSections.G.FunctionFieldLanglands
