import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.FieldOfDefinition

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open RiemannRochSpaceMembership₂ DivisorDegreeRank

def ExistsMemberWithSimpleZeros : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (D : C.Dv), IsSepClosed L → 2 * (C.g : ℤ) ≤ D.deg →
    B.LSp D = Submodule.span Ω ((B.LSp D : Set C.F) ∩ C.FunctionSubfieldOver L) →
    ∃ (h : C.F) (E₂ : C.Dv), h ≠ 0 ∧ h ∈ C.FunctionSubfieldOver L ∧ 0 ≤ E₂ ∧ B.IsDivOf Ω C.F h (E₂ - D) ∧
      ∀ V ∈ E₂.support, B.IsUnif V h

def RationalPointOfUniformizer : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (h : C.F) (V : C.CurvePlace₂), IsSepClosed L → h ∈ C.FunctionSubfieldOver L →
    B.IsUnif V h → C.IsRationalPointOver L V

theorem Fb_subset_FL {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) : C.RationalRiemannRochSpan L ⊆ (C.FunctionSubfieldOver L : Set C.F) := by
  rintro x ⟨n, a, b, ha, hb, rfl⟩
  refine Subfield.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  refine Subfield.mul_mem _ ?_ ?_
  · exact Subfield.subset_closure (Or.inr ⟨a i, ha i, rfl⟩)
  · exact Subfield.subset_closure (Or.inl (hb i).1)

theorem existsMemberWithRationalZeros_of_simpleZeros (hS : ExistsMemberWithSimpleZeros) (hP : RationalPointOfUniformizer) : ExistsMemberWithRationalZeros := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC L E r hL hE hEd hr hsp
  have : IsAlgClosed Ω := hUm.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hn : ∀ N : ℤ, (C.nInf N).deg = N := by
    intro N
    unfold Cv.nInf
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, divisor_deg_single_eq_coeff hF]
  have hdeg : 2 * (C.g : ℤ) ≤ (C.nInf (3 * (C.g : ℤ)) - E).deg := by
    rw [divisor_deg_sub₁₀, hn, hEd]; omega
  have hsp' : B.LSp (C.nInf (3 * (C.g : ℤ)) - E) = Submodule.span Ω
      ((B.LSp (C.nInf (3 * (C.g : ℤ)) - E) : Set C.F) ∩ C.FunctionSubfieldOver L) := by
    apply le_antisymm
    · conv_lhs => rw [hsp]
      exact Submodule.span_mono (Set.inter_subset_inter_right _ (Fb_subset_FL C L))
    · rw [Submodule.span_le]; exact Set.inter_subset_left
  obtain ⟨h, E₂, hh, hhL, hE₂, hdiv, hu⟩ := hS p K k Ω hp hUm C hC L _ hL hdeg hsp'
  refine ⟨h, E₂, hh, hE₂, ?_, fun V hV => hP p K k Ω hp hUm C hC L h V hL hhL (hu V hV)⟩
  have e : E₂ - (C.nInf (3 * (C.g : ℤ)) - E) = E + E₂ - C.nInf (3 * (C.g : ℤ)) := by abel
  rwa [e] at hdiv

theorem infinityIsRationalPoint_of_infinityRationalBaseChange (h : InfinityRationalBaseChange) : InfinityIsRationalPoint := h

end PadicSections.G.ThetaVarieties
