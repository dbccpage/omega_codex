import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.KernelSpan
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Retraction
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def IsSpannedByFunctionsOver {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (U : Submodule Ω C.F) : Prop :=
  U = Submodule.span Ω ((U : Set C.F) ∩ C.FunctionSubfieldOver L)

theorem isSpannedByFunctionsOver_riemannRochSpace_nInf (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC0 : C.IsCurveModel) (L : IntermediateField K Ω) (N : ℕ) :
    IsSpannedByFunctionsOver C L (B.LSp (C.nInf N)) := by
  have hs := hC0.2.2.2.2.2.2.2.2.2.2 N
  apply le_antisymm
  · conv_lhs => rw [hs]
    exact Submodule.span_mono (Set.inter_subset_inter_right _ fun x hx => mem_functionsOver_of_mem_baseForm C L hx)
  · exact Submodule.span_le.2 Set.inter_subset_left

theorem isSpannedByFunctionsOver_riemannRochSpace_of_le (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC0 : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (L : IntermediateField K Ω) (D D' : C.Dv)
    (hle : D ≤ D') (hpts : ∀ V ∈ (D' - D).support, C.IsRationalPointOver L V)
    (hD' : IsSpannedByFunctionsOver C L (B.LSp D')) : IsSpannedByFunctionsOver C L (B.LSp D) := by
  set S := (D' - D).support
  let T : C.CurvePlace₂ → C.F := fun V => if h : C.IsRationalPointOver L V then Classical.choose h.1 else 0
  have hT : ∀ V ∈ S, T V ∈ C.FunctionSubfieldOver L ∧ B.IsUnif V (T V) := by
    intro V hV
    have h := hpts V hV
    simp only [T, dif_pos h]
    exact Classical.choose_spec h.1
  let ι := {x : C.CurvePlace₂ × ℤ // x.1 ∈ S ∧ D x.1 < x.2}
  let l : ι → C.F → Ω := fun x f => C.cf x.1.1 (T x.1.1) x.1.2 f
  have hl : ∀ i (b : Ω) (x y : C.F), l i (b • x + y) = b * l i x + l i y := fun i b x y =>
    (hc i.1.1 (T i.1.1) (hT _ i.2.1).2).2.1 i.1.2 b x y
  have hlL : ∀ i, ∀ x ∈ B.LSp D', x ∈ C.FunctionSubfieldOver L → l i x ∈ L := fun i x _ hx =>
    expansionCoefficientsRational_holds p K k Ω hp hU C hC0 L i.1.1 (T i.1.1) x i.1.2 (hpts _ i.2.1) (hT _ i.2.1).1
      (hT _ i.2.1).2 hx
  have hmem : ∀ g : C.F, g ∈ B.LSp D' → (∀ i, l i g = 0) → g ∈ B.LSp D := by
    intro g hg hz
    refine PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 fun V t ht => ?_
    by_cases hV : V ∈ S
    · have hu := (hT V hV).2
      have h1 : V.1.valuation g ≤ V.1.valuation (T V) ^ (-(D V)) :=
        ((hc V (T V) hu).2.2.1 g (D V)).2 fun j hj => hz ⟨(V, j), hV, hj⟩
      rwa [Cv.valuation_eq_of_isUnif_of_isUnif₃ hu ht] at h1
    · have hDV : D V = D' V := by
        have : (D' - D) V = 0 := Finsupp.notMem_support_iff.1 hV
        rw [Finsupp.sub_apply] at this; omega
      rw [hDV]; exact Cv.curveDivisor_inL_of_mem_riemannRochSpace hg V t ht
  apply le_antisymm
  · intro f hf
    have hfD' : f ∈ B.LSp D' := Cv.riemannRochSpace_LSp_mono hle hf
    have hz : ∀ i, l i f = 0 := by
      intro i
      have hu := (hT _ i.2.1).2
      have h1 := Cv.curveDivisor_inL_of_mem_riemannRochSpace hf i.1.1 (T i.1.1) hu
      exact ((hc _ _ hu).2.2.1 f (D i.1.1)).1 h1 i.1.2 i.2.2
    have := C.ker_le_span_inter_functionSubfieldOver L (B.LSp D') hD' l hl hlL f hfD' hz
    exact Submodule.span_mono (fun g (hg : g ∈ (B.LSp D' : Set C.F) ∩ C.FunctionSubfieldOver L ∩ {x | ∀ i, l i x = 0}) =>
      (⟨hmem g hg.1.1 hg.2, hg.1.2⟩ : g ∈ (B.LSp D : Set C.F) ∩ C.FunctionSubfieldOver L)) this
  · exact Submodule.span_le.2 Set.inter_subset_left

end PadicSections.G.ThetaVarieties
