import Mathlib

namespace PadicSections
namespace G

theorem exists_ker_basis_extending {k : Type} [Field k] (l : Module.Dual k (Fin 3 → k)) (hl : l ≠ 0)
    (p0 : Fin 3 → k) (hp0 : p0 ≠ 0) (hlp : l p0 = 0) :
    ∃ q : Fin 3 → k, l q = 0 ∧ (∀ s t : k, s • p0 + t • q = 0 → s = 0 ∧ t = 0) ∧
      ∀ v, l v = 0 → ∃ x y : k, v = x • p0 + y • q := by
  have hsum := LinearMap.finrank_range_add_finrank_ker l
  have hr1 : Module.finrank k (LinearMap.range l) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range l)
    simpa using this
  have hr0 : Module.finrank k (LinearMap.range l) ≠ 0 := by
    intro h
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    exact hl h
  have hker : Module.finrank k (LinearMap.ker l) = 2 := by
    simp only [Module.finrank_fin_fun] at hsum
    omega
  have hsp : (k ∙ p0) ≤ LinearMap.ker l := by
    rw [Submodule.span_singleton_le_iff_mem]; exact hlp
  have hlt : (k ∙ p0) < LinearMap.ker l := by
    refine lt_of_le_of_ne hsp (fun h => ?_)
    have := finrank_span_singleton (K := k) hp0
    rw [h, hker] at this
    omega
  obtain ⟨q, hqk, hqn⟩ := SetLike.exists_of_lt hlt
  refine ⟨q, hqk, ?_, ?_⟩
  · intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.mp hst).resolve_right hp0, rfl⟩
    · exfalso
      apply hqn
      rw [Submodule.mem_span_singleton]
      refine ⟨-(s / t), ?_⟩
      have : t • q = -(s • p0) := eq_neg_of_add_eq_zero_right hst
      calc (-(s / t)) • p0 = t⁻¹ • (-(s • p0)) := by
            rw [smul_neg, neg_smul, smul_smul, div_eq_inv_mul]
        _ = t⁻¹ • (t • q) := by rw [this]
        _ = q := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
  · have hle : Submodule.span k {p0, q} ≤ LinearMap.ker l := by
      rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact hlp
      · exact hqk
    have hlt2 : (k ∙ p0) < Submodule.span k {p0, q} := by
      refine lt_of_le_of_ne (Submodule.span_mono (by simp)) (fun h => hqn ?_)
      rw [h]; exact Submodule.subset_span (by simp)
    have h1 := finrank_span_singleton (K := k) hp0
    have h2 := Submodule.finrank_lt_finrank_of_lt hlt2
    have heq : Submodule.span k {p0, q} = LinearMap.ker l :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    intro v hv
    have hv' : v ∈ Submodule.span k {p0, q} := by rw [heq]; exact hv
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp hv'
    exact ⟨x, y, hxy.symm⟩

end G
end PadicSections
