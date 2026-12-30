import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Statement
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums

noncomputable section

open Classical
open scoped Pointwise

namespace PadicSections.G.ThetaVarieties

def InfinityRationalBaseChange : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ L : IntermediateField K Ω, C.IsRationalPointOver L C.inf

def FunctionsAreBaseCombinations : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (h : C.F), h ∈ B.LSp (C.nInf (3 * C.g)) → h ∈ C.FunctionSubfieldOver L → h ∈ C.RationalRiemannRochSpan L

theorem fieldOfDefinitionClause_of_span (hA : RiemannRochSpaceSpannedOver) (hI : InfinityRationalBaseChange) (hF : FunctionsAreBaseCombinations) :
    FieldOfDefinitionClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC0 L D hD _
  have hinf := hI p K k Ω hp hU C hC0 L
  have hsI : ∀ N : ℤ, ∀ V ∈ (C.nInf N).support, V = C.inf := by
    intro N V hV
    have := Finsupp.support_smul hV
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset this)
  have h1 : ∀ V ∈ (D + C.nInf (C.rX D)).support, C.IsRationalPointOver L V := by
    intro V hV
    rcases Finset.mem_union.1 (Finsupp.support_add hV) with h | h
    · exact hD V h
    · rw [hsI _ V h]; exact hinf
  have h2 : ∀ V ∈ (C.nInf (3 * (C.g : ℤ) - C.rX D) - D).support, C.IsRationalPointOver L V := by
    intro V hV
    rcases Finset.mem_union.1 (Finsupp.support_sub hV) with h | h
    · rw [hsI _ V h]; exact hinf
    · exact hD V h
  have eA := hA p K k Ω hp hU C hC0 L _ h1
  have eB := hA p K k Ω hp hU C hC0 L _ h2
  have hUX : C.RiemannRochProductSpace D = Submodule.span Ω
      (((B.LSp (D + C.nInf (C.rX D)) : Set C.F) ∩ C.FunctionSubfieldOver L) *
        ((B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX D) - D) : Set C.F) ∩ C.FunctionSubfieldOver L)) := by
    rw [← Submodule.span_mul_span, ← eA, ← eB]; rfl
  have hdiv : (D + C.nInf (C.rX D)) + (C.nInf (3 * (C.g : ℤ) - C.rX D) - D) =
      C.nInf (3 * C.g) := by
    unfold Cv.nInf; rw [sub_smul]; abel
  unfold Cv.fl
  apply sInf_le
  show C.RiemannRochProductSpace D = Submodule.span Ω ((C.RiemannRochProductSpace D : Set C.F) ∩ C.RationalRiemannRochSpan L)
  apply le_antisymm
  · rw [hUX, Submodule.span_le]
    rintro x ⟨a, ⟨ha, haL⟩, b, ⟨hb, hbL⟩, rfl⟩
    refine Submodule.subset_span ⟨?_, ?_⟩
    · exact Submodule.subset_span ⟨a, ⟨ha, haL⟩, b, ⟨hb, hbL⟩, rfl⟩
    · refine hF p K k Ω hp hU C hC0 L _ ?_ (Subfield.mul_mem _ haL hbL)
      rw [← hdiv]; exact PadicSections.G.RiemannRochSpaceMul.riemannRochSpace_mul_mem ha hb
  · exact Submodule.span_le.2 Set.inter_subset_left

end PadicSections.G.ThetaVarieties
