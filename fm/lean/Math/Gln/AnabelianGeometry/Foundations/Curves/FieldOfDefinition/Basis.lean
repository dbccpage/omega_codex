import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.Coordinates
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.RationalCoordinates

noncomputable section

namespace PadicSections
namespace G
namespace RationalBasisExistence

open PadicSections.G.ThetaVarieties PadicSections.G.CoordinateSeparation

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem basis_exists (hM : C.IsCurveModel) : ∃ s : Set C.F,
    s ⊆ (B.LSp (C.nInf (3 * C.g)) : Set C.F) ∩ C.F₀ ∧
    ∃ hb : LinearIndependent Ω ((↑) : s → C.F),
      Submodule.span Ω (Set.range ((↑) : s → C.F)) = B.LSp (C.nInf (3 * C.g)) := by
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent Ω ((B.LSp (C.nInf (3 * C.g)) : Set C.F) ∩ C.F₀)
  refine ⟨s, hs, hli, ?_⟩
  rw [Subtype.range_coe, hsp]
  have h := hM.2.2.2.2.2.2.2.2.2.2 (3 * C.g)
  push_cast at h
  exact h.symm

theorem Fb_eq_FbG (hM : C.IsCurveModel) {s : Set C.F} (hs : s ⊆ (B.LSp (C.nInf (3 * C.g)) : Set C.F) ∩ C.F₀)
    (hb : LinearIndependent Ω ((↑) : s → C.F))
    (hsp : Submodule.span Ω (Set.range ((↑) : s → C.F)) = B.LSp (C.nInf (3 * C.g)))
    (L : IntermediateField K Ω) : C.RationalRiemannRochSpan L = FbG hb L := by
  classical
  ext x
  constructor
  · rintro ⟨n, a, bb, ha, hbb, rfl⟩
    refine Finset.sum_induction _ (· ∈ FbG hb L) (fun _ _ => add_mem_FbG hb) (zero_mem_FbG hb L)
      fun i _ => smul_mem_FbG hb _ (ha i) ?_
    have hy : bb i ∈ Submodule.span Ω (Set.range ((↑) : s → C.F)) := by rw [hsp]; exact (hbb i).2
    refine ⟨hy, fun j => ?_⟩
    obtain ⟨k, hk⟩ := BaseFieldCoordinates.coordK C.F₀ hM.2.2.2.2.2.1 (fun z hz => (hs hz).2) hb (hbb i).1 hy j
    rw [← hk]
    exact L.algebraMap_mem k
  · rintro ⟨h, hc⟩
    set l := hb.repr ⟨x, h⟩ with hl
    let e := l.support.equivFin.symm
    refine ⟨l.support.card, fun j => l (e j), fun j => ((e j : s) : C.F), fun j => hc _,
      fun j => ⟨(hs (↑(e j) : s).2).2, (hs (↑(e j) : s).2).1⟩, ?_⟩
    have h1 : (∑ i ∈ l.support, l i • (i : C.F)) = x := by
      have := hb.linearCombination_repr ⟨x, h⟩
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at this
    rw [← Finset.sum_coe_sort] at h1
    rw [← h1]
    exact (Equiv.sum_comp e (fun i => l ↑i • ((↑i : s) : C.F))).symm

theorem UX_le_riemannRochSpace (X : C.Dv) : C.RiemannRochProductSpace X ≤ B.LSp (C.nInf (3 * C.g)) := by
  unfold Cv.RiemannRochProductSpace
  rw [Submodule.mul_le]
  intro f hf f' hf'
  have hm := RiemannRochSpaceMul.riemannRochSpace_mul_mem hf hf'
  have hD : (X + C.nInf (C.rX X)) + (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) = C.nInf (3 * C.g) := by
    have key : ∀ (a b : ℤ), (X + a • Finsupp.single C.inf (1 : ℤ)) + (b • Finsupp.single C.inf 1 - X)
        = (a + b) • Finsupp.single C.inf 1 := fun a b => by rw [add_smul]; abel
    unfold Cv.nInf
    rw [key]
    congr 1
    ring
  rw [hD] at hm
  exact hm

end RationalBasisExistence
end G
end PadicSections
