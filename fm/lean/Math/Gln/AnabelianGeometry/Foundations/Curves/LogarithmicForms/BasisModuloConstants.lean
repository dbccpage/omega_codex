import Mathlib

noncomputable section
namespace PadicSections
namespace G

theorem exists_basis_modulo_constants {k F : Type} [Field k] [Field F] [Algebra k F] {W : Submodule k F}
    [FiniteDimensional k W] (h1 : (1 : F) ∈ W) {m n : ℕ}
    (hdim : Module.finrank k W = m * n + 1) :
    ∃ gb : Fin m × Fin n → F, (∀ r, gb r ∈ W) ∧
      (∀ f ∈ W, ∃ c0 : k, ∃ μ : Fin m × Fin n → k, f = algebraMap k F c0 + ∑ r, μ r • gb r) ∧
      (∀ (μ : Fin m × Fin n → k) (c0 : k), ∑ r, μ r • gb r = algebraMap k F c0 → μ = 0) := by
  classical
  let one : W := ⟨1, h1⟩
  let N : Submodule k W := k ∙ one
  have hone : one ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  have hN : Module.finrank k N = 1 := finrank_span_singleton hone
  have hQ : Module.finrank k (W ⧸ N) = m * n := by
    have := Submodule.finrank_quotient_add_finrank N
    omega
  let bQ : Module.Basis (Fin m × Fin n) k (W ⧸ N) :=
    (Module.finBasisOfFinrankEq k _ hQ).reindex finProdFinEquiv.symm
  have hs : ∀ r, ∃ w : W, N.mkQ w = bQ r := fun r => N.mkQ_surjective (bQ r)
  choose lift hlift using hs
  have hone0 : N.mkQ one = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact Submodule.mem_span_singleton_self one
  refine ⟨fun r => (lift r : F), fun r => (lift r).2, ?_, ?_⟩
  · intro f hf
    let μ := bQ.repr (N.mkQ ⟨f, hf⟩)
    have hz : N.mkQ ((⟨f, hf⟩ : W) - ∑ r, μ r • lift r) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hlift]
      rw [bQ.sum_repr, sub_self]
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hz
    obtain ⟨c0, hc⟩ := Submodule.mem_span_singleton.1 hz
    refine ⟨c0, μ, ?_⟩
    have hv := congrArg Subtype.val hc
    simp only [Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_sum] at hv
    rw [Algebra.algebraMap_eq_smul_one, hv]
    simp
  · intro μ c0 h
    have hW : ∑ r, μ r • lift r = c0 • one := by
      apply Subtype.ext
      simp only [Submodule.coe_smul, Submodule.coe_sum]
      rw [h, Algebra.algebraMap_eq_smul_one]
    have hz := congrArg N.mkQ hW
    rw [map_sum, map_smul, hone0, smul_zero] at hz
    simp only [map_smul, hlift] at hz
    funext r
    exact Fintype.linearIndependent_iff.1 bQ.linearIndependent μ hz r

end G
end PadicSections
