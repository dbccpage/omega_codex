import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem VAbsLin_main {m : ℕ} (ph : Fin m → F) (L : Submodule k F) (c : Fin m → K₁) :
    ∃ (m' : ℕ) (ph' : Fin m' → F) (c' : Fin m' → K₁), LinearIndependent k ph' ∧
      (∀ s, ph' s ∈ L) ∧
      ∀ (P : HPlace k K₁) (a : Fin m → k), (∀ r, VValAt P (c r) (a r)) →
        (∑ r, a r • ph r) ∈ L →
        ∃ a' : Fin m' → k, (∀ s, VValAt P (c' s) (a' s)) ∧
          ∑ s, a' s • ph' s = ∑ r, a r • ph r := by
  classical
  set W : Submodule k F := Submodule.span k (Set.range ph) ⊓ L with hW
  have : FiniteDimensional k (Submodule.span k (Set.range ph)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range ph)
  have : FiniteDimensional k W := Submodule.finiteDimensional_inf_left _ _
  let b := Module.finBasis k W
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (by simp)
  let cf : Fin m → Fin (Module.finrank k W) → k := fun r s => b.repr (ρ (ph r)) s
  refine ⟨Module.finrank k W, fun s => (b s : F), fun s => ∑ r, cf r s • c r, ?_, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (by simp)
  · intro s; exact (b s).2.2
  · intro P a hva hfL
    set f : F := ∑ r, a r • ph r with hf
    have hfS : f ∈ Submodule.span k (Set.range ph) :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hfW : f ∈ W := ⟨hfS, hfL⟩
    have hρf : ρ f = ⟨f, hfW⟩ := by
      have := LinearMap.congr_fun hρ ⟨f, hfW⟩
      simpa using this
    refine ⟨fun s => b.repr (ρ f) s, fun s => ?_, ?_⟩
    · have ha' : b.repr (ρ f) s = ∑ r, a r * cf r s := by
        simp only [hf, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.smul_apply, smul_eq_mul, cf]
      have he : (∑ r, cf r s • c r) - algebraMap k K₁ (b.repr (ρ f) s) =
          ∑ r, cf r s • (c r - algebraMap k K₁ (a r)) := by
        rw [ha', map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Algebra.smul_def, map_mul]
        ring
      show _ ∈ P.max
      rw [he]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hva r)
    · have h := congrArg (fun x : W => (x : F)) (b.sum_repr (ρ f))
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      rw [h, hρf]

end G
end PadicSections

end
