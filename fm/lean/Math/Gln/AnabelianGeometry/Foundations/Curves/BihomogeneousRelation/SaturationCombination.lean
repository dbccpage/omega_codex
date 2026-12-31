import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.ConstantValuations

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]

theorem exists_combination_of_mem_denominatorSaturationIdeal (D : E2Data k K₁) {x : MvPolynomial (Fin 3 ⊕ Fin 3) K₁} (hx : x ∈ DenominatorSaturationIdeal D) :
    ∃ (N n : ℕ) (a h : Fin n → MvPolynomial (Fin 3 ⊕ Fin 3) K₁),
      (∀ i, h i ∈ D.HH) ∧ ∑ i, a i * h i = x * NetDenominatorProduct D ^ N := by
  unfold DenominatorSaturationIdeal at hx
  rw [Submodule.mem_iSup_of_directed _ ?dir] at hx
  · obtain ⟨N, hN⟩ := hx
    rw [Submodule.mem_colon] at hN
    have h1 := hN _ (Ideal.subset_span (Set.mem_singleton _))
    rw [smul_eq_mul] at h1
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 h1
    exact ⟨N, n, f, fun i => g i, fun i => (g i).2, by simpa [smul_eq_mul] using hfg⟩
  · apply Monotone.directed_le
    intro m n hmn
    apply Submodule.colon_mono le_rfl
    exact SetLike.coe_subset_coe.2
      (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hmn))

theorem saturation_combination_eval_identity (D : E2Data k K₁) (s s' : Fin 3 → k) :
    MvPolynomial.eval (fun i => algebraMap k K₁ (Sum.elim s s' i)) (NetDenominatorProduct D) =
      algebraMap k K₁ (MvPolynomial.eval s D.De) * algebraMap k K₁ (MvPolynomial.eval s' D.De) *
        MvPolynomial.eval (fun j => algebraMap k K₁ (s j)) D.ev := by
  unfold NetDenominatorProduct
  rw [map_mul, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename,
    MvPolynomial.eval_rename, ← eval_algebraMap_map_eq_algebraMap_eval s D.De, ← eval_algebraMap_map_eq_algebraMap_eval s' D.De]
  rfl

end G
end PadicSections

end
