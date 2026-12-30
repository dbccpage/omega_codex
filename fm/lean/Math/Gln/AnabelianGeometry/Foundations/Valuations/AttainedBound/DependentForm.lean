import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.GeneralForms
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormRelation
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormPoint

namespace PadicSections
namespace G

open MvPolynomial

theorem GrdNineADrop_holds : DependentFormsReduce := by
  intro k₁ _ _ O r s e Q he hQh hnd
  obtain ⟨d, P, hP0, hPh, hPrel⟩ := GrdNineADropRel_homog Q he hQh hnd
  obtain ⟨a, _, P₀, hP₀, hne⟩ := GrdNineADropRel_prim O P hP0
  have hP₀h : P₀.IsHomogeneous d :=
    IsHomogeneous.of_map (f := O.subtype) Subtype.val_injective (by rw [hP₀]; exact hPh.C_mul a)
  obtain ⟨c, hc⟩ := exists_residue_eval_snoc_one_ne_zero O P₀ hP₀h hne
  have hrel : ∀ t : Fin r → k₁, eval (fun j => eval t (Q j)) (map O.subtype P₀) = 0 := by
    intro t
    rw [hP₀, ← GrdNineADropBasic_eval_aeval, map_mul, hPrel, mul_zero, map_zero]
  refine ⟨fun i => Q i.castSucc - C (c i : k₁) * Q (Fin.last s), ?_, ?_, ?_⟩
  · intro i
    exact (hQh _).sub ((hQh _).C_mul _)
  · intro t ht j
    have hl := GrdNineADropPt_zero O P₀ hP₀h c hc (fun j => eval t (Q j)) (hrel t)
      (fun i => by have := ht i; rwa [map_sub, map_mul, eval_C] at this)
    refine Fin.lastCases hl (fun i => ?_) j
    have := ht i
    rw [map_sub, map_mul, eval_C] at this
    rw [hl, mul_zero, sub_zero] at this
    exact this
  · intro t
    constructor
    · intro h i
      rw [map_sub, map_mul, eval_C]
      exact O.sub_mem (h _) (O.mul_mem _ _ (c i).2 (h _))
    · intro h
      have hl := GrdNineADropPt_mem O P₀ hP₀h c hc (fun j => eval t (Q j)) (hrel t)
        (fun i => by have := h i; rwa [map_sub, map_mul, eval_C] at this)
      intro j
      refine Fin.lastCases hl (fun i => ?_) j
      have h2 := h i
      rw [map_sub, map_mul, eval_C] at h2
      have h3 := O.add_mem _ _ h2 (O.mul_mem _ _ (c i).2 hl)
      simpa using h3

end G
end PadicSections
