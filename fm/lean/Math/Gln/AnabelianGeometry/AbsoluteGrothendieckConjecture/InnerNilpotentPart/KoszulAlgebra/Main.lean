import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.KoszulAlgebra.AugmentationIdeal

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.SenOperatorDepthTwo.E
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hz_koszulAlgebra_holds : ProportionalGridVectorIsMultiple p := by
  intro h s π hs hh
  refine ⟨∑ j, ‖(s j)⁻¹‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun k q b B hb h1 hr => ?_⟩
  have R := fun m => rep_unit (rep_ev (hb (π.symm m))) s (π.symm m) (q (π.symm m))
  obtain ⟨β, ⟨c, hc, ec⟩, e⟩ := exists_rep_eq_sub_one_mul_on_finset (rep_nonneg (R ⟨0, hh⟩)) _ R
    (fun m => by simp only [groupRingEvalAtRoots_one, h1, mul_zero]) (fun ζ hζ l m => by
      have := hr ζ hζ (π.symm l) (π.symm m)
      rw [contractionCoeffAtRoots_eq, contractionCoeffAtRoots_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      obtain ⟨a1, a2⟩ := gridMonomial_neg hζ (q (π.symm l))
      obtain ⟨a3, a4⟩ := gridMonomial_neg hζ (q (π.symm m))
      have a5 := hs (π.symm l)
      have a6 := hs (π.symm m)
      simp only [a1, a3]
      field_simp
      linear_combination this) Finset.univ
  refine ⟨c, hc, fun ζ hζ i => ?_⟩
  have := e ζ hζ (π i) (Finset.mem_univ _)
  obtain ⟨a1, a2⟩ := gridMonomial_neg hζ (q i)
  have a5 := hs i
  simp only [Equiv.symm_apply_apply, a1] at this
  rw [contractionCoeffAtRoots_eq, ← ec ζ hζ]
  field_simp at this
  linear_combination this

theorem augmentationIdealGenerators_holds₂ : AugmentationIdealGenerators p := by
  intro h s π hs
  refine ⟨∑ j, ‖(s j)⁻¹‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun k q μ B hμ => ?_⟩
  obtain ⟨e, he, ee⟩ := aug_set Finset.univ _ (rep_ev hμ)
  choose c hc ec using fun i => rep_unit (he (π i)) s i (q i)
  refine ⟨c, hc, fun ζ hζ => ?_⟩
  have := ee ζ hζ
  rw [Finset.piecewise_univ, groupRingEvalAtRoots_one] at this
  rw [this, ← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨a1, a2⟩ := gridMonomial_neg hζ (q i)
  have a5 := hs i
  rw [← ec i ζ hζ, contractionCoeffAtRoots_eq]
  simp only [a1]
  field_simp

end
end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
