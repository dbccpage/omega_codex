import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.FieldOfDefinition
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.LinearCombination

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem FL_mono_of_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (h : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem mem_functionsOver_of_mem_baseForm {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) {b : C.F} (hb : b ∈ C.F₀) : b ∈ C.FunctionSubfieldOver L :=
  Subfield.subset_closure (Or.inl hb)

theorem laurentCoeff_inf_mem_of_isBaseCombination (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC0 : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (L : IntermediateField K Ω) {t : C.F}
    (ht : t ∈ C.FunctionSubfieldOver ⊥) (hu : B.IsUnif C.inf t) {x : C.F} (hx : C.IsBaseCombination L x) (m : ℤ) :
    C.cf C.inf t m x ∈ L := by
  obtain ⟨n, a, b, ha, hb, rfl⟩ := hx
  have hpt : C.IsRationalPointOver ⊥ C.inf := hC0.2.2.2.2.2.2.2.1
  have e : ∑ i, algebraMap Ω C.F (a i) * b i = ∑ i ∈ Finset.univ, a i • b i := by
    simp [Algebra.smul_def]
  rw [e, Cv.laurentCoeff_sum_smul₂ hc hu]
  refine L.sum_mem fun i _ => L.mul_mem (ha i) ?_
  have h1 := expansionCoefficientsRational_holds p K k Ω hp hU C hC0 ⊥ C.inf t (b i) m hpt ht hu
    (mem_functionsOver_of_mem_baseForm C ⊥ (hb i))
  exact (bot_le : (⊥ : IntermediateField K Ω) ≤ L) h1

end PadicSections.G.ThetaVarieties
