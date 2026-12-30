import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseNiceness.GammaShifts
set_option autoImplicit false
open Complex NumberField
noncomputable section
namespace ArtinGaloisProofs.ConversePolynomialBound

theorem map_neg1 (P : Multiset (ℂ × ℝ)) :
    ((P.map fun p => (-p.1, p.2)).map fun p => p.1 + (p.2 : ℂ)) = P.map fun p => -p.1 + (p.2 : ℂ) := by
  simp [Multiset.map_map]
theorem map_neg2 (P : Multiset (ℂ × ℝ)) :
    ((P.map fun p => (-p.1, p.2)).map fun p => -p.1 + (p.2 : ℂ)) = P.map fun p => p.1 + (p.2 : ℂ) := by
  simp [Multiset.map_map]

end ArtinGaloisProofs.ConversePolynomialBound

open ArtinGaloisProofs.ConversePolynomialBound in
theorem ArtinGaloisProofs.ConverseTheoremNiceness.phragmenLindelofGrowth_holds : ArtinGaloisProofs.ConverseTheoremNiceness.PhragmenLindelofGrowth₂ := by
  unfold ArtinGaloisProofs.ConverseTheoremNiceness.PhragmenLindelofGrowth₂
  intro k _ η₀ E Ed Λ Λ' a B hexp ha hB dΛ dΛ' bΛ bΛ' hE hEd fe bd
  have hP := infiniteShifts_bound hexp
  have L1 : ∀ s, CompletedLFunctionTheory.LI η₀ s = CompletedLFunctionTheory.gam ((pI η₀).map fun p => p.1 + (p.2 : ℂ)) s := fun s => by
    rw [CompletedLFunctionTheory.RealGammaFactors.LI_eq_gam_xI, xI_eq]
  have L2 : ∀ s, CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η₀) s = CompletedLFunctionTheory.gam ((pI η₀).map fun p => -p.1 + (p.2 : ℂ)) s := fun s => by
    rw [CompletedLFunctionTheory.RealGammaFactors.LI_eq_gam_xI, xI_dual]
  refine ⟨polyGen (pI η₀) hP E Ed Λ a B hB dΛ (fun x y => bΛ x y) (fun s => by rw [hE, L1])
    (fun s => by rw [← L1, ← L2, fe]) bd, ?_⟩
  have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  refine polyGen ((pI η₀).map fun p => (-p.1, p.2)) ?_ Ed E Λ' (a * B)⁻¹ B hB dΛ' (fun x y => bΛ' x y) ?_ ?_ ?_
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    simpa using hP q hq
  · intro s
    rw [map_neg1, hEd, L2]
  · intro s
    rw [map_neg1, map_neg2, ← L1, ← L2]
    have e := fe (1 - s)
    rw [sub_sub_cancel, cpow_sub _ _ hB0, cpow_one] at e
    have hs : (B : ℂ) ^ s ≠ 0 := by
      rw [cpow_def_of_ne_zero hB0]
      exact exp_ne_zero _
    have e' : E (1 - s) * CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η₀) s * (B : ℂ) ^ s = a * B * CompletedLFunctionTheory.LI η₀ (1 - s) * Ed s := by
      rw [e]
      field_simp
    field_simp
    linear_combination (-1 : ℂ) * e'
  · obtain ⟨C, hC⟩ := bd
    exact ⟨C, fun s hs => (hC s hs).symm⟩
