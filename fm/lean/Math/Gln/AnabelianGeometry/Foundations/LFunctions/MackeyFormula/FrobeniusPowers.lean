import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.DoubleCosetStatement
import Gln.AnabelianGeometry.Foundations.LFunctions.MackeyFormula.PowersOfElement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem mackeyFormulaAtFrobeniusPowers_of (hDC : PlacesOverAsDoubleCosets) : MackeyFormulaAtFrobeniusPowers := by
  intro l p _ hp hlp ka K _ _ _ _ _ hFF N _ hNo hIn _ hPG C hC η ka' _ hFF' r hr hdeg j x
  obtain ⟨hfin, hdiv, ρ, hρ, hcov, hdis⟩ := hDC l p hp hlp ka K hFF N hNo hIn hPG C hC ka' hFF' r hr hdeg j x
  refine ⟨hfin, hdiv, fun k _ => ?_⟩
  have hM := indFun_pow_eq_sum_mackey (E := PadicAlgCl l) C η (QuotientGroup.mk (frX x)) hfin.toFinset ρ
    (fun y => r * y.deg / x.deg)
    (fun y hy => (hρ y ((Set.Finite.mem_toFinset hfin).1 hy)).1)
    (fun y hy => by
      have h := hρ y ((Set.Finite.mem_toFinset hfin).1 hy)
      rw [← h.2.2.1]
      exact h.2.1)
    (fun y hy => (hρ y ((Set.Finite.mem_toFinset hfin).1 hy)).2.2.2)
    (fun q => by
      obtain ⟨y, hy, rest⟩ := hcov q
      exact ⟨y, (Set.Finite.mem_toFinset hfin).2 hy, rest⟩)
    (fun y hy y' hy' c hc c' hc' a a' he =>
      hdis y y' ((Set.Finite.mem_toFinset hfin).1 hy) ((Set.Finite.mem_toFinset hfin).1 hy') c hc c' hc'
        a a' he) k
  rw [QuotientGroup.mk_pow, hM]
  have hfk : {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) | placeLiesOver₃ x y ∧ r * y.deg / x.deg ∣ k}.Finite :=
    hfin.subset fun y hy => hy.1
  have e1 : ∑ᶠ (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) (_ : placeLiesOver₃ x y ∧ r * y.deg / x.deg ∣ k),
      ((r * y.deg / x.deg : ℕ) : PadicAlgCl l) * extendCharByOneGalois N C η (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y)) ^ (k / (r * y.deg / x.deg)) =
      ∑ᶠ y ∈ {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) | placeLiesOver₃ x y ∧ r * y.deg / x.deg ∣ k},
        ((r * y.deg / x.deg : ℕ) : PadicAlgCl l) * extendCharByOneGalois N C η (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y)) ^ (k / (r * y.deg / x.deg)) :=
    rfl
  rw [e1, finsum_mem_eq_finite_toFinset_sum _ hfk]
  apply Finset.sum_congr
  · ext y
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    have h := hρ y hy.1
    have hev : extendCharByOneGalois N C η (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y)) =
        extendCharByOne C η (ρ y * (QuotientGroup.mk (frX x) : HE.GK K ⧸ N) ^ (r * y.deg / x.deg) * (ρ y)⁻¹) := by
      rw [← h.2.2.1]
      unfold extendCharByOneGalois extendCharByOne
      split_ifs <;> rfl
    rw [hev]

end FunctionFieldLFunctionRoots
end G
end PadicSections
